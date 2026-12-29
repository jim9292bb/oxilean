//! The Nat instance of order, installed only in the opt-in proof environment.
//! These are checked declarations, not axioms or a general type class solver.

use super::{app, c, inductive, lam, pi, prop, v, D, I};
use oxilean_kernel::{Environment, Expr, Name};

pub(crate) const GT: &str = "OxiLean.natGT";
pub(crate) const GE: &str = "OxiLean.natGE";

/// Legacy notation heads from the parser. Let normal local/name resolution win.
/// The function domain of each order operation forces both arguments to be Nat.
pub(crate) fn resolve(env: &Environment, name: &str) -> Option<Name> {
    let target = match name {
        "ℕ" => "Nat",
        "Lt" => "Nat.lt",
        "Le" => "Nat.le",
        "Gt" => GT,
        "Ge" => GE,
        _ => return None,
    };
    env.contains(&Name::str(GT)).then(|| Name::str(target))
}

pub(in crate::frontend) fn add(env: &mut Environment) -> Result<(), String> {
    let nat = || c("Nat");
    let succ = |n| app(c("Nat.succ"), &[n]);
    let le = |n, m| app(c("Nat.le"), &[n, m]);
    let relation = || pi(D, "n", nat(), pi(D, "m", nat(), prop()));

    // Nat.le (n : Nat) : Nat → Prop, with an index m and a fixed parameter n.
    let refl = pi(I, "n", nat(), le(v(0), v(0)));
    let step = pi(
        I,
        "n",
        nat(),
        pi(
            I,
            "m",
            nat(),
            pi(D, "h", le(v(1), v(0)), le(v(2), succ(v(1)))),
        ),
    );
    inductive(
        env,
        &[],
        1,
        "Nat.le",
        relation(),
        vec![("Nat.le.refl", refl), ("Nat.le.step", step)],
    )?;

    // Preserve the source direction of > and ≥ in goal views. The two private
    // flipped definitions are expanded on export, so Lean needs no helper file.
    for (name, body) in [
        ("Nat.lt", le(succ(v(1)), v(0))),
        (GT, app(c("Nat.lt"), &[v(0), v(1)])),
        (GE, le(v(0), v(1))),
    ] {
        super::super::prelude::definition(
            env,
            name,
            vec![],
            relation(),
            lam(D, "n", nat(), lam(D, "m", nat(), body)),
        )?;
    }
    Ok(())
}
