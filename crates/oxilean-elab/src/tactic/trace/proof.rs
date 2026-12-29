//! Experimental proof reconstruction for the traced evaluator.
//!
//! The log follows the tactic state, so restoring a branch restores its proof.
//! Each successful leaf records how to fill the old goal from the new ones.
//! Goal IDs identify obligations; elaborator metavariables identify holes in
//! an expression. They are separate namespaces. Never use displayed names,
//! goal text, or recorder keys to identify either of them.
//!
//! Failure here only loses the candidate. The caller must still check the
//! result against the original target and run normal declaration checking.

use super::render::hyp_fvar;
use super::term::ElabTerm;
use crate::tactic::{Goal, TacticState};
use oxilean_kernel::{
    abstract_expr, subst::substitute_fvars, BinderInfo, Expr, FVarId, Name, Node,
};
use std::collections::HashMap;
use std::rc::Rc;

// Bound the extra work in this prototype. The tactic evaluation itself is unchanged.
const MAX_LINKS: usize = 256;

#[derive(Clone, Debug, Default)]
pub(crate) struct Plan {
    links: Rc<Vec<Rc<(u64, Recipe)>>>,
    // Recording the info tree may renumber a goal after the leaf has run.
    // Keep these aliases separate from proof steps and their resource budget.
    aliases: Rc<HashMap<u64, u64>>,
}

#[derive(Debug)]
pub(super) struct Binder {
    id: FVarId,
    name: Name,
    ty: Expr,
}

impl Binder {
    pub(super) fn last(goal: &Goal) -> Option<Self> {
        let (name, ty) = goal.hypotheses.last()?;
        Some(Self {
            id: hyp_fvar(goal, goal.hypotheses.len() - 1)?,
            name: name.clone(),
            ty: ty.clone(),
        })
    }
}

#[derive(Debug)]
pub(super) enum Recipe {
    Term(Expr),
    Eliminate {
        recursor: Expr,
        branches: Vec<(u64, Vec<Binder>)>,
        major: Expr,
    },
    Transport {
        function: Expr,
        child: u64,
    },
    Fill {
        template: Expr,
        holes: Vec<(FVarId, u64)>,
    },
    Bind {
        child: u64,
        vars: Vec<Binder>,
        value: Option<Expr>,
    },
}

impl Plan {
    pub(super) fn rekey(&mut self, old: u64, new: u64) {
        if old != new {
            let original = self.aliases.get(&old).copied().unwrap_or(old);
            Rc::make_mut(&mut self.aliases).insert(new, original);
        }
    }

    /// Check the entire proof in the original goal. The declaration still
    /// goes through the frontend's normal kernel and dependency checks.
    pub(crate) fn checked(
        &self,
        env: &oxilean_kernel::Environment,
        original: &Goal,
    ) -> Option<Expr> {
        let proof = self.finish(original.mvar_id)?;
        if !proof.is_closed()
            || proof
                .free_vars()
                .iter()
                .any(|id| original.name_of_fvar(*id).is_none())
            || proof
                .constants()
                .iter()
                .any(|n| matches!(n.to_string().as_str(), "sorry" | "sorryAx"))
            || !crate::admit::reasons_of(&proof).0.is_empty()
        {
            return None;
        }
        // A checker built with new() + push_local() can issue local IDs
        // already present in the goal while opening lambdas. Reserve the
        // entire input range. Treat initial let variables as opaque here.
        let mut types = HashMap::new();
        for (i, (_, ty)) in original.hypotheses.iter().enumerate() {
            let id = hyp_fvar(original, i)?;
            if types.insert(id.0, ty.clone()).is_some() {
                return None;
            }
        }
        let mut tc = oxilean_kernel::TypeChecker::with_fvar_types(env, &types);
        let inferred = tc.infer_type(&proof).ok()?;
        tc.is_def_eq(&inferred, &original.target).then_some(proof)
    }

    /// Resolve children before parents. Every obligation must be consumed once.
    pub(crate) fn finish(&self, root: u64) -> Option<Expr> {
        let mut terms = HashMap::<u64, Expr>::new();
        for link in self.links.iter().rev() {
            let (parent, step) = link.as_ref();
            let proof = match step {
                Recipe::Term(e) => e.clone(),
                Recipe::Eliminate {
                    recursor,
                    branches,
                    major,
                } => {
                    let mut args = Vec::with_capacity(branches.len() + 1);
                    for (child, vars) in branches {
                        args.push(close(terms.remove(child)?, vars, None));
                    }
                    args.push(major.clone());
                    recursor.clone().mk_app_many(&args)
                }
                Recipe::Transport { function, child } => {
                    function.clone().mk_app_many(&[terms.remove(child)?])
                }
                Recipe::Fill { template, holes } => {
                    let mut ids = Vec::new();
                    let mut args = Vec::new();
                    for (id, child) in holes {
                        ids.push(*id);
                        args.push(terms.remove(child)?);
                    }
                    substitute_fvars(template, &ids, &args)
                }
                Recipe::Bind { child, vars, value } => {
                    close(terms.remove(child)?, vars, value.as_ref())
                }
            };
            if terms
                .insert(self.aliases.get(parent).copied().unwrap_or(*parent), proof)
                .is_some()
            {
                return None;
            }
        }
        if terms.len() != 1 {
            return None;
        }
        terms.remove(&root)
    }
}

fn close(mut body: Expr, vars: &[Binder], value: Option<&Expr>) -> Expr {
    for v in vars.iter().rev() {
        let closed = Node::new(abstract_expr(&body, v.id));
        let ty = Node::new(v.ty.clone());
        body = match value {
            Some(e) => Expr::Let(v.name.clone(), ty, Node::new(e.clone()), closed),
            None => Expr::Lam(BinderInfo::Default, v.name.clone(), ty, closed),
        };
    }
    body
}

/// Small, explicit set of Prelude recursors into Prop. Do not guess the
/// order of extra minors, generalized hypotheses, indices or universes.
/// The branches are supplied in constructor order, independent of the
/// order in which the user wrote (and solved) the alternatives.
pub(super) fn eliminate<'a>(
    original: &Goal,
    index: usize,
    cases: impl Iterator<Item = &'a Goal>,
    induction: bool,
) -> Option<Recipe> {
    use oxilean_kernel::Level;
    let major = hyp_fvar(original, index)?;
    let (name, ty) = original.hypotheses.get(index)?;
    if original
        .hypotheses
        .iter()
        .skip(index + 1)
        .any(|(_, t)| t.free_vars().contains(&major))
    {
        return None;
    }
    let (head, args) = ty.app_head_args();
    let Expr::Const(ind, levels) = head else {
        return None;
    };
    let zero = vec![Level::zero()];
    let (univs, arity): (_, &[usize]) = match ind.to_string().as_str() {
        "Or" => (vec![], &[1, 1]),
        "And" | "Iff" => (zero, &[2]),
        "True" => (zero, &[0]),
        "False" => (zero, &[]),
        "Bool" => (zero, &[0, 0]),
        "Nat" if induction => (zero, &[0, 2]),
        "Exists" => (levels.clone(), &[2]),
        _ => return None,
    };
    let motive = Expr::Lam(
        BinderInfo::Default,
        name.clone(),
        Node::new(ty.clone()),
        Node::new(abstract_expr(&original.target, major)),
    );
    let mut params = args.into_iter().cloned().collect::<Vec<_>>();
    params.push(motive);
    let recursor = Expr::Const(Name::str(format!("{ind}.rec")), univs).mk_app_many(&params);
    let mut branches = Vec::new();
    for (i, g) in cases.enumerate() {
        let expected = *arity.get(i)?;
        // remove_hyp_at retains the old fvar for rendering. Check only
        // the live hypothesis list when testing whether it was removed.
        let mut vars = Vec::new();
        for (j, (n, t)) in g.hypotheses.iter().enumerate() {
            let id = hyp_fvar(g, j)?;
            if id == major {
                return None;
            }
            if original.name_of_fvar(id).is_none() {
                vars.push(Binder {
                    id,
                    name: n.clone(),
                    ty: t.clone(),
                });
            }
        }
        if vars.len() != expected {
            return None;
        }
        branches.push((g.mvar_id, vars));
    }
    (branches.len() == arity.len()).then_some(Recipe::Eliminate {
        recursor,
        branches,
        major: Expr::FVar(major),
    })
}

impl TacticState {
    pub(super) fn record_proof(&mut self, goal: &Goal, make: impl FnOnce() -> Option<Recipe>) {
        let Some(plan) = &mut self.proof else { return };
        if plan.links.len() < MAX_LINKS {
            if let Some(rule) = make() {
                Rc::make_mut(&mut plan.links).push(Rc::new((goal.mvar_id, rule)));
                return;
            }
        }
        self.proof = None;
    }
}

pub(super) fn exact(term: &ElabTerm) -> Option<Recipe> {
    (term.placeholders.is_empty() && term.holes.is_empty() && term.natural_holes == 0)
        .then(|| Recipe::Term(term.expr.clone()))
}

pub(super) fn refine(term: &ElabTerm, goals: &[Goal]) -> Option<Recipe> {
    if !term.placeholders.is_empty() || term.natural_holes != 0 || goals.len() != term.holes.len() {
        return None;
    }
    let mut holes = Vec::new();
    for ((slot, _, _), g) in term.holes.iter().zip(goals) {
        let Expr::FVar(id) = slot else { return None };
        holes.push((*id, g.mvar_id));
    }
    Some(Recipe::Fill {
        template: term.expr.clone(),
        holes,
    })
}

pub(super) fn bind(before: &Goal, child: &Goal, value: Option<Expr>) -> Option<Recipe> {
    let start = before.hypotheses.len();
    if !child.hypotheses.starts_with(&before.hypotheses)
        || (value.is_some() && child.hypotheses.len() != start + 1)
        || child.hypotheses.len() - start > MAX_LINKS
    {
        return None;
    }
    let mut vars = Vec::new();
    for (i, (name, ty)) in child.hypotheses.iter().enumerate().skip(start) {
        vars.push(Binder {
            id: hyp_fvar(child, i)?,
            name: name.clone(),
            ty: ty.clone(),
        });
    }
    Some(Recipe::Bind {
        child: child.mvar_id,
        vars,
        value,
    })
}

/// Rewriting at a hypothesis changes its type in place. Rebind that
/// local in the child proof, using the old local to prove its new type.
pub(super) fn rebind(goal: &Goal, child: &Goal, index: usize, cast: Expr) -> Option<Recipe> {
    let id = hyp_fvar(goal, index)?;
    if hyp_fvar(child, index)? != id
        || goal.target.free_vars().contains(&id)
        || goal
            .hypotheses
            .iter()
            .skip(index + 1)
            .any(|(_, t)| t.free_vars().contains(&id))
    {
        return None;
    }
    let (name, ty) = child.hypotheses.get(index)?;
    let var = Binder {
        id,
        name: name.clone(),
        ty: ty.clone(),
    };
    Some(Recipe::Bind {
        child: child.mvar_id,
        vars: vec![var],
        value: Some(cast.mk_app_many(&[Expr::FVar(id)])),
    })
}

pub(super) fn refl(goal: &Goal) -> Option<Recipe> {
    let (head, args) = goal.target.app_head_args();
    let Expr::Const(n, levels) = head else {
        return None;
    };
    match (n.to_string().as_str(), args.as_slice()) {
        ("Eq", [ty, lhs, _]) => Some(Recipe::Term(
            Expr::Const(Name::str("Eq.refl"), levels.clone())
                .mk_app_many(&[(**ty).clone(), (**lhs).clone()]),
        )),
        ("Iff", [p, q]) => {
            let id = Expr::Lam(
                BinderInfo::Default,
                Name::str("h"),
                Node::new((**p).clone()),
                Node::new(Expr::BVar(0)),
            );
            Some(Recipe::Term(
                Expr::Const(Name::str("Iff.intro"), vec![]).mk_app_many(&[
                    (**p).clone(),
                    (**q).clone(),
                    id.clone(),
                    id,
                ]),
            ))
        }
        _ => None,
    }
}

/// A successful leaf must opt in to reconstruction. In particular an
/// unsupported transformation must not be skipped just because it leaves
/// the goal's type unchanged.
pub(super) fn after_leaf(
    call: &oxilean_parse::TacticCall,
    before: &TacticState,
    after: &mut TacticState,
) {
    if after.proof.is_none() {
        return;
    }
    let Some(g) = before.focus() else {
        after.proof = None;
        return;
    };
    let name = call.name.as_str();
    // Some tactics only consume the leading term; never silently ignore an
    // unimplemented suffix. The forward form is dispatched separately.
    use oxilean_parse::TacticArg;
    let recognized = match name {
        "apply" if super::leaf_logic::apply_at_args(call).is_some() => true,
        "apply" | "exact" => matches!(call.args.as_slice(), [TacticArg::Term(_)]),
        "refine" => {
            matches!(call.args.as_slice(), [TacticArg::Term(_)])
                || call.args.iter().all(|a| matches!(a, TacticArg::Token(_)))
        }
        "constructor" | "assumption" | "trivial" | "rfl" | "left" | "right" | "skip" | "tauto"
        | "decide" | "trace_state" => call.args.is_empty(),
        "exists" => call.args.iter().all(|a| {
            matches!(a, TacticArg::Term(_)) || matches!(a,TacticArg::Token(t) if t.value==",")
        }),
        _ => true,
    };
    if !recognized {
        after.proof = None;
        return;
    }
    match name {
        "intro" | "intros" => {
            if before.num_goals() != after.num_goals() {
                after.proof = None;
                return;
            }
            let rule = after.focus().and_then(|child| bind(g, child, None));
            after.record_proof(g, || rule);
        }
        "skip" | "trace_state" | "rename_i" => {}
        "trivial" => after.record_proof(g, || {
            if matches!(&g.target,Expr::Const(n,_) if n.to_string()=="True") {
                Some(Recipe::Term(Expr::Const(Name::str("True.intro"), vec![])))
            } else {
                None
            }
        }),
        // These record their own recipes where elaborated terms are available.
        "revert" | "symm" | "trans" | "by_cases" | "contradiction" | "tauto" | "decide"
        | "exact" | "assumption" | "apply" | "refine" | "constructor" | "left" | "right"
        | "rfl" | "have" | "exists" | "rw" | "nth_rw" | "rewrite" | "cases" | "induction"
        | "rcases" | "obtain" => {}
        _ => after.proof = None,
    }
}
