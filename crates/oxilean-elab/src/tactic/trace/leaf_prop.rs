//! Bounded propositional proof search in reconstruction mode.
//!
//! Each truth-table entry carries a term proving the formula or its negation.
//! `decide` stops at unknown atoms. Only `tauto` may split on an atom, using
//! the proved classical prelude. A countermodel or exhausted budget is failure.
//! As for all recipes, the final term must pass the independent kernel check.

use super::leaf_logic::{app, lam};
use super::leaf_tactics::{main_goal, not_checked, replace_main, LeafResult};
use super::proof::Recipe;
use super::render::hyp_fvar;
use super::term::{goal_checker, TermElab};
use super::walker::Walker;
use crate::tactic::TacticState;
use oxilean_kernel::{
    abstract_expr, expr_util::expr_size_within, BinderInfo, Expr, Level, Name, Node, TypeChecker,
};

#[derive(Clone)]
enum Evidence {
    Yes(Expr),
    No(Expr),
}
use Evidence::{No, Yes};

enum Failure {
    Atom(Expr),
    Limit,
    Counterexample,
}

fn arrow(p: &Expr, q: &Expr) -> Expr {
    Expr::Pi(
        BinderInfo::Default,
        Name::anonymous(),
        Node::new(p.clone()),
        Node::new(q.clone()),
    )
}

fn apply(f: Expr, x: Expr) -> Expr {
    f.mk_app_many(&[x])
}

fn implies(p: &Expr, q: &Expr, a: Evidence, b: Evidence) -> Evidence {
    match (a, b) {
        (_, Yes(hq)) => Yes(lam(p, hq)),
        (No(np), _) => Yes(lam(
            p,
            Expr::Const(Name::str("False.elim"), vec![Level::zero()])
                .mk_app_many(&[q.clone(), apply(np, Expr::BVar(0))]),
        )),
        (Yes(hp), No(nq)) => No(lam(&arrow(p, q), apply(nq, apply(Expr::BVar(0), hp)))),
    }
}

fn binary(op: &str, ty: &Expr, p: &Expr, q: &Expr, a: Evidence, b: Evidence) -> Evidence {
    let project = |name: &str, reject: Expr| {
        No(lam(
            ty,
            apply(reject, app(name, &[p.clone(), q.clone(), Expr::BVar(0)])),
        ))
    };
    match op {
        "And" => match (a, b) {
            (Yes(x), Yes(y)) => Yes(app("And.intro", &[p.clone(), q.clone(), x, y])),
            (No(nx), _) => project("And.left", nx),
            (_, No(ny)) => project("And.right", ny),
        },
        "Or" => match (a, b) {
            (Yes(x), _) => Yes(app("Or.inl", &[p.clone(), q.clone(), x])),
            (_, Yes(y)) => Yes(app("Or.inr", &[p.clone(), q.clone(), y])),
            (No(nx), No(ny)) => No(lam(
                ty,
                app(
                    "Or.elim",
                    &[
                        p.clone(),
                        q.clone(),
                        app("False", &[]),
                        Expr::BVar(0),
                        nx,
                        ny,
                    ],
                ),
            )),
        },
        "Iff" => match (implies(p, q, a.clone(), b.clone()), implies(q, p, b, a)) {
            (Yes(f), Yes(g)) => Yes(app("Iff.intro", &[p.clone(), q.clone(), f, g])),
            (No(nf), _) => project("Iff.mp", nf),
            (_, No(ng)) => project("Iff.mpr", ng),
        },
        _ => unreachable!(),
    }
}

struct Search<'a, 'e> {
    tc: TypeChecker<'e>,
    elab: &'a mut dyn TermElab,
    classical: bool,
    model: Vec<(Expr, Evidence)>,
    remaining: usize,
}

const MAX_PROOF: usize = 32_768;

impl Search<'_, '_> {
    fn atom(&self, t: &Expr) -> Result<Evidence, Failure> {
        self.model
            .iter()
            .find(|(p, _)| p == t)
            .map(|(_, e)| e.clone())
            .ok_or_else(|| Failure::Atom(t.clone()))
    }

    fn evaluate(&mut self, t: &Expr, depth: usize) -> Result<Evidence, Failure> {
        if depth >= 48 || self.remaining == 0 {
            return Err(Failure::Limit);
        }
        self.remaining -= 1;
        if let Expr::Pi(_, _, p, q) = t {
            // A dependent product is a single atom, not an implication.
            if q.is_closed() && self.tc.is_prop(p) {
                let a = self.evaluate(p, depth + 1)?;
                let b = self.evaluate(q, depth + 1)?;
                return Ok(implies(p, q, a, b));
            }
        }
        let (head, args) = t.app_head_args();
        let Expr::Const(n, levels) = head else {
            return self.atom(t);
        };
        match (n.to_string().as_str(), args.as_slice()) {
            ("Eq", [ty, lhs, rhs])
                if lhs == rhs
                    && **ty == app("Nat", &[])
                    && matches!(lhs, Expr::Lit(oxilean_kernel::Literal::Nat(_))) =>
            {
                Ok(Yes(Expr::Const(Name::str("Eq.refl"), levels.clone())
                    .mk_app_many(&[(**ty).clone(), (**lhs).clone()])))
            }
            ("True", []) => Ok(Yes(app("True.intro", &[]))),
            ("False", []) => Ok(No(lam(t, Expr::BVar(0)))),
            ("Not", [p]) => Ok(match self.evaluate(p, depth + 1)? {
                No(np) => Yes(np),
                Yes(hp) => No(lam(t, apply(Expr::BVar(0), hp))),
            }),
            (op @ ("And" | "Or" | "Iff"), [p, q]) => {
                let a = self.evaluate(p, depth + 1)?;
                let b = self.evaluate(q, depth + 1)?;
                Ok(binary(op, t, p, q, a, b))
            }
            _ => self.atom(t),
        }
    }

    fn branch(
        &mut self,
        goal: &Expr,
        atom: &Expr,
        ty: &Expr,
        positive: bool,
    ) -> Result<Expr, Failure> {
        let id = self.elab.fresh_fvar();
        let h = Expr::FVar(id);
        self.model
            .push((atom.clone(), if positive { Yes(h) } else { No(h) }));
        let proof = self.solve(goal);
        self.model.pop();
        Ok(lam(ty, abstract_expr(&proof?, id)))
    }

    fn solve(&mut self, goal: &Expr) -> Result<Expr, Failure> {
        let proof = match self.evaluate(goal, 0) {
            Ok(Yes(h)) => h,
            Ok(No(_)) => return Err(Failure::Counterexample),
            Err(Failure::Atom(p)) if self.classical => {
                if self.model.len() >= 8 {
                    return Err(Failure::Limit);
                }
                let np = app("Not", std::slice::from_ref(&p));
                let pos = self.branch(goal, &p, &p, true)?;
                let neg = self.branch(goal, &p, &np, false)?;
                let split = app("Classical.em", std::slice::from_ref(&p));
                app("Or.elim", &[p, np, goal.clone(), split, pos, neg])
            }
            Err(reason) => return Err(reason),
        };
        if !expr_size_within(&proof, MAX_PROOF) {
            return Err(Failure::Limit);
        }
        Ok(proof)
    }
}

impl Walker<'_, '_> {
    pub(super) fn tac_propositional(&mut self, state: &TacticState, tauto: bool) -> LeafResult {
        let goal = main_goal(state)?;
        let mut tc = goal_checker(self.env, goal, &[]);
        if !tc.is_prop(&goal.target) {
            return Err(not_checked("expected a proposition"));
        }
        let mut target = goal.target.clone();
        let mut args = Vec::new();
        // Prove a closed implication over the propositional hypotheses, then
        // specialize it to the actual locals (identified by ID, not spelling).
        if tauto {
            for (i, (_, ty)) in goal.hypotheses.iter().enumerate().rev() {
                if tc.is_prop(ty) {
                    let id =
                        hyp_fvar(goal, i).ok_or_else(|| not_checked("missing local variable"))?;
                    target = arrow(ty, &target);
                    args.push(Expr::FVar(id));
                }
            }
            args.reverse();
        }
        if !expr_size_within(&target, 1024) {
            return Err(not_checked("propositional search limit exceeded"));
        }
        let classical = tauto
            && self
                .env
                .find(&Name::str("Classical.em"))
                .and_then(|c| c.value())
                .is_some();
        let mut search = Search {
            tc,
            elab: self.elab,
            classical,
            model: Vec::new(),
            remaining: 8192,
        };
        let proof = search
            .solve(&target)
            .map_err(|err| {
                not_checked(match err {
                    Failure::Atom(_) => "cannot decide this proposition",
                    Failure::Limit => "propositional search limit exceeded",
                    Failure::Counterexample => "proposition is not true in every case",
                })
            })?
            .mk_app_many(&args);
        let mut out = replace_main(state, Vec::new());
        out.record_proof(goal, || Some(Recipe::Term(proof)));
        Ok(out)
    }
}
