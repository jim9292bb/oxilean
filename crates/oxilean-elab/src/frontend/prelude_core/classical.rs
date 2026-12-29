//! Checked classical logic for the opt-in proof environment. No new axioms.
//!
//! Construct excluded middle using choice, propositional extensionality, and
//! proof irrelevance. With p : Prop, choose x : PSum True p and y : PSum p True.
//! Let L p and R p say the respective choice used the left constructor. By
//! cases, p ∨ L p and p ∨ ¬R p. In the remaining case p would imply True = p,
//! hence L p → R p by transport from L True → R True. The latter is identity:
//! the two choices have the same type and their Nonempty proofs are irrelevant.
//!
//! PSum lives in Type even on propositions, so its constructors can be
//! distinguished by elimination into Sort 1. Doing that with Or is invalid.

use super::{app, c, cl, inductive, lam, lu, lv, pi, prop, theorem, v, D, I};
use oxilean_kernel::{abstract_expr, Environment, Expr, FVarId, Level};

fn one() -> Level {
    Level::succ(Level::zero())
}

fn add_psum(env: &mut Environment) -> Result<(), String> {
    let params = |bi, body| {
        pi(
            bi,
            "α",
            Expr::Sort(lu()),
            pi(bi, "β", Expr::Sort(lv()), body),
        )
    };
    let result = Expr::Sort(Level::max(Level::max(one(), lu()), lv()));
    let ctor = |ty| {
        params(
            I,
            pi(
                D,
                "val",
                ty,
                app(cl("PSum", vec![lu(), lv()]), &[v(2), v(1)]),
            ),
        )
    };
    inductive(
        env,
        &["u", "v"],
        2,
        "PSum",
        params(D, result),
        vec![("PSum.inl", ctor(v(1))), ("PSum.inr", ctor(v(0)))],
    )
}

fn not(p: Expr) -> Expr {
    app(c("Not"), &[p])
}

fn or(a: Expr, b: Expr) -> Expr {
    app(c("Or"), &[a, b])
}

fn psum(name: &str, a: Expr, b: Expr) -> Expr {
    app(cl(name, vec![Level::zero(), Level::zero()]), &[a, b])
}

fn rec(level: Level, a: Expr, b: Expr) -> Expr {
    app(
        cl("PSum.rec", vec![level, Level::zero(), Level::zero()]),
        &[a, b],
    )
}

fn tag(a: Expr, b: Expr, z: Expr) -> Expr {
    let ty = psum("PSum", a.clone(), b.clone());
    app(
        rec(one(), a.clone(), b.clone()),
        &[
            lam(D, "_", ty, prop()),
            lam(D, "_", a, c("True")),
            lam(D, "_", b, c("False")),
            z,
        ],
    )
}

/// Choose an inhabitant using the unconditional True side as a witness.
fn choose(p: Expr, left: bool) -> Expr {
    let (a, b, ctor) = if left {
        (c("True"), p, "PSum.inl")
    } else {
        (p, c("True"), "PSum.inr")
    };
    let ty = psum("PSum", a.clone(), b.clone());
    let seed = app(psum(ctor, a, b), &[c("True.intro")]);
    let inhabited = app(cl("Nonempty.intro", vec![one()]), &[ty.clone(), seed]);
    app(cl("Classical.choice", vec![one()]), &[ty, inhabited])
}

fn left(p: Expr) -> Expr {
    tag(c("True"), p.clone(), choose(p, true))
}

fn right(p: Expr) -> Expr {
    tag(p.clone(), c("True"), choose(p, false))
}

/// The two disjunctions obtained by inspecting the chosen constructors.
/// The argument p is a local, so it can be used under the minor binders.
fn alternatives(p: &Expr) -> (Expr, Expr) {
    let p = || p.clone();
    let t = || c("True");
    let f = || c("False");
    let hx = app(
        rec(Level::zero(), t(), p()),
        &[
            lam(D, "z", psum("PSum", t(), p()), or(p(), tag(t(), p(), v(0)))),
            lam(D, "t", t(), app(c("Or.inr"), &[p(), t(), v(0)])),
            lam(D, "h", p(), app(c("Or.inl"), &[p(), f(), v(0)])),
            choose(p(), true),
        ],
    );
    let hy = app(
        rec(Level::zero(), p(), t()),
        &[
            lam(
                D,
                "z",
                psum("PSum", p(), t()),
                or(p(), not(tag(p(), t(), v(0)))),
            ),
            lam(D, "h", p(), app(c("Or.inl"), &[p(), not(t()), v(0)])),
            lam(
                D,
                "_",
                t(),
                app(c("Or.inr"), &[p(), not(f()), lam(D, "e", f(), v(0))]),
            ),
            choose(p(), false),
        ],
    );
    (hx, hy)
}

fn excluded_middle() -> Expr {
    let id = FVarId(0);
    let p = || Expr::FVar(id);
    let (hx, hy) = alternatives(&p());
    let t = || c("True");
    // Under l : L p, r : ¬R p, hp : p, prove r (cast l).
    let iff = app(
        c("Iff.intro"),
        &[
            t(),
            p(),
            lam(D, "_", t(), v(1)),
            lam(D, "_", p(), c("True.intro")),
        ],
    );
    let eq = app(c("propext"), &[t(), p(), iff]);
    let motive = lam(D, "q", prop(), pi(D, "_", left(v(0)), right(v(1))));
    let cast = app(
        cl("Eq.subst", vec![one()]),
        &[prop(), motive, t(), p(), eq, lam(D, "u", left(t()), v(0))],
    );
    let np = lam(D, "hp", p(), app(v(1), &[app(cast, &[v(2)])]));
    let done = lam(D, "h", p(), app(c("Or.inl"), &[p(), not(p()), v(0)]));
    let last = lam(
        D,
        "r",
        not(right(p())),
        app(c("Or.inr"), &[p(), not(p()), np]),
    );
    let goal = or(p(), not(p()));
    let inner = app(
        c("Or.elim"),
        &[p(), not(right(p())), goal.clone(), hy, done.clone(), last],
    );
    let body = app(
        c("Or.elim"),
        &[
            p(),
            left(p()),
            goal,
            hx,
            done,
            lam(D, "l", left(p()), inner),
        ],
    );
    lam(D, "p", prop(), abstract_expr(&body, id))
}

fn double_negation() -> Expr {
    let id = FVarId(0);
    let p = || Expr::FVar(id);
    let refute = app(
        cl("False.elim", vec![Level::zero()]),
        &[p(), app(v(1), &[v(0)])],
    );
    let mp = lam(
        D,
        "nn",
        not(not(p())),
        app(
            c("Or.elim"),
            &[
                p(),
                not(p()),
                p(),
                app(c("Classical.em"), &[p()]),
                lam(D, "h", p(), v(0)),
                lam(D, "n", not(p()), refute),
            ],
        ),
    );
    let mpr = lam(D, "h", p(), lam(D, "n", not(p()), app(v(0), &[v(1)])));
    let body = app(c("Iff.intro"), &[not(not(p())), p(), mp, mpr]);
    lam(I, "p", prop(), abstract_expr(&body, id))
}

/// (p → q) ↔ (q ∨ ¬p). Split on p for the forward map. For the
/// reverse map use the disjunction, eliminating `¬p` against the argument.
fn implication_or_not(env: &mut Environment) -> Result<(), String> {
    let x = FVarId(0);
    let y = FVarId(1);
    let p = || Expr::FVar(x);
    let q = || Expr::FVar(y);
    let arrow = || pi(D, "_", p(), q());
    let choice = || or(q(), not(p()));
    let forward = lam(
        D,
        "f",
        arrow(),
        app(
            c("Or.elim"),
            &[
                p(),
                not(p()),
                choice(),
                app(c("Classical.em"), &[p()]),
                lam(
                    D,
                    "a",
                    p(),
                    app(c("Or.inl"), &[q(), not(p()), app(v(1), &[v(0)])]),
                ),
                lam(D, "n", not(p()), app(c("Or.inr"), &[q(), not(p()), v(0)])),
            ],
        ),
    );
    let eliminate = app(
        cl("False.elim", vec![Level::zero()]),
        &[q(), app(v(0), &[v(1)])],
    );
    let reverse = lam(
        D,
        "h",
        choice(),
        lam(
            D,
            "a",
            p(),
            app(
                c("Or.elim"),
                &[
                    q(),
                    not(p()),
                    q(),
                    v(1),
                    lam(D, "b", q(), v(0)),
                    lam(D, "n", not(p()), eliminate),
                ],
            ),
        ),
    );
    let ty = app(c("Iff"), &[arrow(), choice()]);
    let body = app(c("Iff.intro"), &[arrow(), choice(), forward, reverse]);
    let ty = pi(I, "q", prop(), abstract_expr(&ty, y));
    let body = lam(D, "q", prop(), abstract_expr(&body, y));
    // The theorem has implicit parameters. Its value uses explicit lambdas
    // so inlining it in a standalone certificate preserves application order.
    theorem(
        env,
        "imp_iff_or_not",
        &[],
        pi(I, "p", prop(), abstract_expr(&ty, x)),
        lam(D, "p", prop(), abstract_expr(&body, x)),
    )
}

pub(in crate::frontend) fn add_classical(env: &mut Environment) -> Result<(), String> {
    add_psum(env)?;
    theorem(
        env,
        "Classical.em",
        &[],
        pi(D, "p", prop(), or(v(0), not(v(0)))),
        excluded_middle(),
    )?;
    let ty = pi(I, "p", prop(), app(c("Iff"), &[not(not(v(0))), v(0)]));
    theorem(env, "Classical.not_not", &[], ty.clone(), double_negation())?;
    implication_or_not(env)?;
    // Also make the unqualified spelling available to rw, as with open Classical.
    theorem(env, "not_not", &[], ty, c("Classical.not_not"))
}
