//! Proof-producing operations on hypotheses and propositional goals.
//!
//! Only selected when the frontend has enabled reconstruction. We handle one
//! hypothesis at a time, refusing shapes that would require generalization
//! or extra unification goals. Terms refer to locals by ID even under shadowing.

use super::leaf_misc::remove_hyp_at;
use super::leaf_tactics::{
    append_tag, find_hyp, main_goal, not_checked, parse_between, replace_main, set_tag, source_of,
    term_arg, with_target, LeafResult,
};
use super::proof::{self, Binder, Recipe};
use super::render::{hyp_fvar, user_name};
use super::term::{def_eq, whnf};
use super::walker::{LeafError, Walker};
use crate::tactic::{Goal, TacticState};
use oxilean_kernel::{abstract_expr, instantiate, BinderInfo, Expr, FVarId, Level, Name, Node};
use oxilean_parse::{Located, SurfaceExpr, TacticArg, TacticCall, TacticNode};

pub(super) fn app(name: &str, args: &[Expr]) -> Expr {
    Expr::Const(Name::str(name), vec![]).mk_app_many(args)
}

pub(super) fn lam(ty: &Expr, body: Expr) -> Expr {
    Expr::Lam(
        BinderInfo::Default,
        Name::str("h"),
        Node::new(ty.clone()),
        Node::new(body),
    )
}

pub(super) fn apply_at_args(call: &TacticCall) -> Option<(&Located<SurfaceExpr>, &str)> {
    match call.args.as_slice() {
        [TacticArg::Term(f), TacticArg::Token(at), TacticArg::Token(h)] if at.value == "at" => {
            Some((f, &h.value))
        }
        _ => None,
    }
}

fn independent_local(goal: &Goal, name: &str) -> Result<(usize, FVarId), LeafError> {
    let i =
        find_hyp(goal, name).ok_or_else(|| not_checked(format!("unknown hypothesis `{name}`")))?;
    let id = hyp_fvar(goal, i).ok_or_else(|| not_checked("missing local variable"))?;
    if goal.hypotheses[i + 1..]
        .iter()
        .any(|(_, t)| t.free_vars().contains(&id))
    {
        return Err(not_checked("a later hypothesis depends on this local"));
    }
    Ok((i, id))
}

impl Walker<'_, '_> {
    pub(super) fn logic_tactic(
        &mut self,
        state: &TacticState,
        node: &TacticNode,
        call: &TacticCall,
    ) -> Option<LeafResult> {
        Some(match call.name.as_str() {
            "apply" => {
                let (f, h) = apply_at_args(call)?;
                self.tac_apply_at(state, node, f, h)
            }
            "revert" => self.tac_revert(state, call),
            "symm" if call.args.is_empty() => self.tac_relation(state, node, call, false),
            "symm" => {
                let [TacticArg::Token(at), TacticArg::Token(h)] = call.args.as_slice() else {
                    return None;
                };
                if at.value != "at" {
                    return None;
                }
                self.tac_symm_at(state, &h.value)
            }
            "trans" => self.tac_relation(state, node, call, true),
            "by_cases" => self.tac_by_cases(state, node, call),
            "contradiction" if call.args.is_empty() => self.tac_contradiction(state),
            "tauto" | "decide" if call.args.is_empty() => {
                self.tac_propositional(state, call.name == "tauto")
            }
            _ => return None,
        })
    }

    /// An explicit argument with no unresolved term or synthetic holes.
    fn checked_arg(
        &mut self,
        goal: &Goal,
        node: &TacticNode,
        term: &Located<SurfaceExpr>,
        expected: Option<&Expr>,
    ) -> Result<(Expr, Expr), LeafError> {
        let el = self
            .elab
            .elab_term(goal, term, expected, source_of(node))
            .map_err(not_checked)?;
        proof::exact(&el).ok_or_else(|| not_checked("unresolved holes in tactic argument"))?;
        let ty = el
            .ty
            .ok_or_else(|| not_checked("cannot infer tactic argument type"))?;
        if expected.is_some_and(|t| !def_eq(self.env, goal, t, &ty)) {
            return Err(not_checked("tactic argument has the wrong type"));
        }
        Ok((el.expr, ty))
    }

    /// A proof of the generalized goal, applied to the old local.
    fn tac_revert(&mut self, state: &TacticState, call: &TacticCall) -> LeafResult {
        let [TacticArg::Token(h)] = call.args.as_slice() else {
            return Err(not_checked("revert: expected one local"));
        };
        let goal = main_goal(state)?;
        let (i, id) = independent_local(goal, &h.value)?;
        let (name, ty) = &goal.hypotheses[i];
        let target = Expr::Pi(
            BinderInfo::Default,
            name.clone(),
            Node::new(ty.clone()),
            Node::new(abstract_expr(&goal.target, id)),
        );
        let mut child = with_target(goal, target);
        remove_hyp_at(&mut child, i);
        let child_id = child.mvar_id;
        let mut out = replace_main(state, vec![child]);
        out.record_proof(goal, || {
            let slot = self.elab.fresh_fvar();
            Some(Recipe::Fill {
                template: Expr::FVar(slot).mk_app_many(&[Expr::FVar(id)]),
                holes: vec![(slot, child_id)],
            })
        });
        Ok(out)
    }

    /// Forward application: the new hypothesis is a let-bound proof of
    /// the codomain. The value is evaluated in the old context.
    fn tac_apply_at(
        &mut self,
        state: &TacticState,
        node: &TacticNode,
        f: &Located<SurfaceExpr>,
        h: &str,
    ) -> LeafResult {
        let goal = main_goal(state)?;
        let (i, id) = independent_local(goal, h)?;
        let (function, ty) = self.checked_arg(goal, node, f, None)?;
        let Expr::Pi(_, _, dom, body) = whnf(self.env, goal, &ty) else {
            return Err(not_checked("apply at: expected a function"));
        };
        if !def_eq(self.env, goal, &dom, &goal.hypotheses[i].1) {
            return Err(not_checked(format!(
                "apply at: `{h}` does not match the function domain"
            )));
        }
        let result = instantiate(&body, &Expr::FVar(id));
        self.replace_local(
            state,
            i,
            id,
            result,
            function.mk_app_many(&[Expr::FVar(id)]),
        )
    }

    /// Replace an independent local by a proof computed in the old context.
    fn replace_local(
        &mut self,
        state: &TacticState,
        i: usize,
        id: FVarId,
        result: Expr,
        value: Expr,
    ) -> LeafResult {
        let goal = main_goal(state)?;
        if result.free_vars().contains(&id) || goal.target.free_vars().contains(&id) {
            return Err(not_checked("cannot clear a dependent local"));
        }
        let mut child = with_target(goal, goal.target.clone());
        remove_hyp_at(&mut child, i);
        child.add_local(goal.hypotheses[i].0.clone(), self.elab.fresh_fvar(), result);
        let mut out = replace_main(state, vec![child]);
        let g = main_goal(&out)?;
        let rule = Binder::last(g).map(|var| Recipe::Bind {
            child: g.mvar_id,
            vars: vec![var],
            value: Some(value),
        });
        out.record_proof(goal, || rule);
        Ok(out)
    }

    fn tac_symm_at(&mut self, state: &TacticState, name: &str) -> LeafResult {
        let goal = main_goal(state)?;
        let (i, id) = independent_local(goal, name)?;
        let (head, args) = goal.hypotheses[i].1.app_head_args();
        let Expr::Const(relation, levels) = head else {
            return Err(not_checked("symm at: expected an equality or iff"));
        };
        let h = Expr::FVar(id);
        let (target, proof) = match (relation.to_string().as_str(), args.as_slice()) {
            ("Iff", [a, b]) => (
                app("Iff", &[(**b).clone(), (**a).clone()]),
                app(
                    "Iff.intro",
                    &[
                        (**b).clone(),
                        (**a).clone(),
                        app("Iff.mpr", &[(**a).clone(), (**b).clone(), h.clone()]),
                        app("Iff.mp", &[(**a).clone(), (**b).clone(), h]),
                    ],
                ),
            ),
            ("Eq", [ty, a, b]) => (
                head.clone()
                    .mk_app_many(&[(**ty).clone(), (**b).clone(), (**a).clone()]),
                Expr::Const(Name::str("Eq.symm"), levels.clone()).mk_app_many(&[
                    (**ty).clone(),
                    (**a).clone(),
                    (**b).clone(),
                    h,
                ]),
            ),
            _ => return Err(not_checked("symm at: expected an equality or iff")),
        };
        self.replace_local(state, i, id, target, proof)
    }

    /// Symmetry and explicit-middle transitivity for equality and iff.
    fn tac_relation(
        &mut self,
        state: &TacticState,
        node: &TacticNode,
        call: &TacticCall,
        trans: bool,
    ) -> LeafResult {
        let goal = main_goal(state)?;
        let (head, args) = goal.target.app_head_args();
        let Expr::Const(relation, levels) = head else {
            return Err(not_checked("expected an equality or iff goal"));
        };
        let (domain, a, b, iff) = match (relation.to_string().as_str(), args.as_slice()) {
            ("Iff", [a, b]) => (Expr::Sort(Level::zero()), *a, *b, true),
            ("Eq", [ty, a, b]) => ((**ty).clone(), *a, *b, false),
            _ => return Err(not_checked("expected an equality or iff goal")),
        };
        let related = |x: &Expr, y: &Expr| {
            let mut params = Vec::new();
            if !iff {
                params.push(domain.clone());
            }
            params.extend([x.clone(), y.clone()]);
            with_target(goal, head.clone().mk_app_many(&params))
        };
        let u = self.elab.fresh_fvar();
        let h = Expr::FVar(u);
        let (goals, template, slots) = if trans {
            let term = term_arg(node, call)?;
            let (mid, _) = self.checked_arg(goal, node, &term, Some(&domain))?;
            let first = related(a, &mid);
            let second = related(&mid, b);
            let v = self.elab.fresh_fvar();
            let k = Expr::FVar(v);
            let template = if iff {
                let mp = app(
                    "Iff.mp",
                    &[a.clone(), mid.clone(), h.clone(), Expr::BVar(0)],
                );
                let mpr = app(
                    "Iff.mpr",
                    &[mid.clone(), b.clone(), k.clone(), Expr::BVar(0)],
                );
                app(
                    "Iff.intro",
                    &[
                        a.clone(),
                        b.clone(),
                        lam(a, app("Iff.mp", &[mid.clone(), b.clone(), k, mp])),
                        lam(b, app("Iff.mpr", &[a.clone(), mid, h, mpr])),
                    ],
                )
            } else {
                Expr::Const(Name::str("Eq.trans"), levels.clone()).mk_app_many(&[
                    domain,
                    a.clone(),
                    mid,
                    b.clone(),
                    h,
                    k,
                ])
            };
            let slots = vec![(u, first.mvar_id), (v, second.mvar_id)];
            (vec![first, second], template, slots)
        } else {
            let flipped = related(b, a);
            let template = if iff {
                app(
                    "Iff.intro",
                    &[
                        a.clone(),
                        b.clone(),
                        app("Iff.mpr", &[b.clone(), a.clone(), h.clone()]),
                        app("Iff.mp", &[b.clone(), a.clone(), h]),
                    ],
                )
            } else {
                Expr::Const(Name::str("Eq.symm"), levels.clone()).mk_app_many(&[
                    domain,
                    b.clone(),
                    a.clone(),
                    h,
                ])
            };
            let slots = vec![(u, flipped.mvar_id)];
            (vec![flipped], template, slots)
        };
        // Both directions of Iff.intro refer to each child. Bind its proof
        // once, otherwise n consecutive symm steps print 2^n copies of it.
        let mut template = template;
        if iff {
            for ((id, _), g) in slots.iter().zip(&goals).rev() {
                template = Expr::Let(
                    Name::str("iffProof"),
                    Node::new(g.target.clone()),
                    Node::new(Expr::FVar(*id)),
                    Node::new(abstract_expr(&template, *id)),
                );
            }
        }
        let mut out = replace_main(state, goals);
        out.record_proof(goal, || {
            Some(Recipe::Fill {
                template,
                holes: slots,
            })
        });
        Ok(out)
    }

    /// Split on a proposition using a proved instance of excluded middle.
    fn tac_by_cases(
        &mut self,
        state: &TacticState,
        node: &TacticNode,
        call: &TacticCall,
    ) -> LeafResult {
        let goal = main_goal(state)?;
        let (name, term) = match call.args.as_slice() {
            [TacticArg::Token(h), TacticArg::Token(colon), ..] if colon.value == ":" => (
                h.value.as_str(),
                parse_between(node, colon.span.end, node.span.end)?,
            ),
            _ => ("h", term_arg(node, call)?),
        };
        let (p, _) = self.checked_arg(goal, node, &term, Some(&Expr::Sort(Level::zero())))?;
        if self
            .env
            .find(&Name::str("Classical.em"))
            .and_then(|c| c.value())
            .is_none()
        {
            return Err(not_checked("by_cases requires the classical proof prelude"));
        }
        let np = app("Not", std::slice::from_ref(&p));
        let mut children = Vec::new();
        let mut branches = Vec::new();
        let parent = user_name(goal);
        for (tag, ty) in [("pos", &p), ("neg", &np)] {
            let mut g = with_target(goal, goal.target.clone());
            g.add_local(Name::str(name), self.elab.fresh_fvar(), ty.clone());
            set_tag(&mut g, append_tag(parent.as_deref(), Some(tag)));
            let var = Binder::last(&g).ok_or_else(|| not_checked("missing case hypothesis"))?;
            branches.push((g.mvar_id, vec![var]));
            children.push(g);
        }
        let mut out = replace_main(state, children);
        out.record_proof(goal, || {
            let or = app("Or", &[p.clone(), np.clone()]);
            let recursor = app("Or.rec", &[p.clone(), np, lam(&or, goal.target.clone())]);
            Some(Recipe::Eliminate {
                recursor,
                branches,
                major: app("Classical.em", &[p]),
            })
        });
        Ok(out)
    }

    /// A negated reflexive equality is contradictory even when there is
    /// no separate proof of the equality in the context.
    fn reflexive_equality(&self, goal: &Goal, ty: &Expr) -> Option<Expr> {
        let (head, args) = ty.app_head_args();
        let (Expr::Const(n, levels), [domain, lhs, rhs]) = (head, args.as_slice()) else {
            return None;
        };
        if n.to_string() != "Eq" || !def_eq(self.env, goal, lhs, rhs) {
            return None;
        }
        Some(
            Expr::Const(Name::str("Eq.refl"), levels.clone())
                .mk_app_many(&[(**domain).clone(), (**lhs).clone()]),
        )
    }

    /// An explicit proof of False, p and p → False, or a self-disequality.
    fn tac_contradiction(&self, state: &TacticState) -> LeafResult {
        let goal = main_goal(state)?;
        let falsity = app("False", &[]);
        for (i, (_, ty)) in goal.hypotheses.iter().enumerate().rev() {
            let Some(id) = hyp_fvar(goal, i) else {
                continue;
            };
            let evidence = match whnf(self.env, goal, ty) {
                t if t == falsity => Expr::FVar(id),
                Expr::Pi(_, _, dom, body) if *body == falsity => {
                    let Some(arg) = goal
                        .hypotheses
                        .iter()
                        .enumerate()
                        .rev()
                        .find_map(|(j, (_, t))| {
                            if i != j && def_eq(self.env, goal, &dom, t) {
                                hyp_fvar(goal, j).map(Expr::FVar)
                            } else {
                                None
                            }
                        })
                        .or_else(|| self.reflexive_equality(goal, &dom))
                    else {
                        continue;
                    };
                    Expr::FVar(id).mk_app_many(&[arg])
                }
                _ => continue,
            };
            let mut out = replace_main(state, Vec::new());
            out.record_proof(goal, || {
                Some(Recipe::Term(
                    Expr::Const(Name::str("False.elim"), vec![Level::zero()])
                        .mk_app_many(&[goal.target.clone(), evidence]),
                ))
            });
            return Ok(out);
        }
        Err(self
            .contradiction_failure(state)
            .unwrap_or_else(|| not_checked("no direct contradiction")))
    }
}
