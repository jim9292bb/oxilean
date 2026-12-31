//! A small, explicit printer for independent checking in Lean. Local names
//! are derived from binder depth. Universe instantiations and arguments
//! (including implicit ones) are printed, never delegated to proof search.

use oxilean_kernel::{
    axiom::transitive_axiom_deps, expr_util::replace_expr, BinderInfo, Environment, Expr, Level,
    Literal, Name, TypeChecker,
};
use std::collections::BTreeSet;

/// A closed proof checked against the supplied proposition, with its
/// transitive axiom dependencies. The strings are Lean term syntax.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofExport {
    /// The proposition, including all binders.
    pub ty: String,
    /// The checked proof term.
    pub term: String,
    /// Axioms appearing in the transitive closure of the type and value.
    pub axioms: Vec<String>,
}

/// Recheck a proof in `env`, then print the closed, monomorphic fragment
/// used for proof replay. Reject admissions and unsupported syntax. The
/// caller selects which other axioms, if any, are acceptable.
pub fn export_proof(env: &Environment, ty: &Expr, term: &Expr) -> Result<ProofExport, String> {
    let mut axioms = BTreeSet::new();
    for e in [ty, term] {
        if !e.is_closed() || !e.free_vars().is_empty() {
            return Err("proof or type contains open variables".into());
        }
        for n in transitive_axiom_deps(e, env) {
            let info = env
                .find(&n)
                .ok_or_else(|| format!("unknown proof dependency: {n}"))?;
            if matches!(n.to_string().as_str(), "sorry" | "sorryAx") {
                return Err("proof depends on an admission".into());
            }
            if info.is_axiom() {
                axioms.insert(n.to_string());
            }
        }
    }
    let mut checker = TypeChecker::new(env);
    checker
        .check(ty, &Expr::Sort(Level::zero()))
        .map_err(|e| e.to_string())?;
    checker.check(term, ty).map_err(|e| e.to_string())?;
    // Inline checked definitions that do not exist in Lean Init and the
    // local not_not alias. Recheck binder types as well as proof bodies.
    use super::prelude_core::nat_order;
    let expand = |e: &Expr| {
        let expanded = replace_expr(e, &mut |sub, _| match sub {
            Expr::Const(name, levels)
                if levels.is_empty()
                    && matches!(
                        name.to_string().as_str(),
                        "imp_iff_or_not" | "not_not" | nat_order::GT | nat_order::GE
                    ) =>
            {
                env.find(name).and_then(|info| info.value()).cloned()
            }
            _ => None,
        });
        if axioms.contains("Classical.choice") {
            share_classical_proofs(env, expanded)
        } else {
            expanded
        }
    };
    let expanded_ty = expand(ty);
    let expanded_term = expand(term);
    if expanded_ty != *ty || expanded_term != *term {
        checker
            .check(&expanded_ty, &Expr::Sort(Level::zero()))
            .map_err(|e| e.to_string())?;
        checker
            .check(&expanded_term, ty)
            .map_err(|e| e.to_string())?;
        checker
            .check(&expanded_term, &expanded_ty)
            .map_err(|e| e.to_string())?;
    }
    let render = |e| lean(e, 0).ok_or_else(|| "unsupported expression in proof export".to_string());
    Ok(ProofExport {
        ty: render(&expanded_ty)?,
        term: render(&expanded_term)?,
        axioms: axioms.into_iter().collect(),
    })
}

/// Lean Init proves `Classical.em` via function extensionality, so simply
/// printing its name adds `Quot.sound` on replay. Carry our checked proof
/// instead, once per expression. Bind dependents first, so the outer binding
/// also replaces the use of excluded middle inside double negation.
fn share_classical_proofs(env: &Environment, mut expr: Expr) -> Expr {
    for key in ["Classical.not_not", "Classical.em"] {
        let name = Name::str(key);
        let Some(info) = env.find(&name) else {
            continue;
        };
        let Some(value) = info.value() else { continue };
        let mut used = false;
        let body = replace_expr(&expr, &mut |e, depth| match e {
            Expr::Const(n, levels) if levels.is_empty() && *n == name => {
                used = true;
                Some(Expr::BVar(depth))
            }
            _ => None,
        });
        if used {
            expr = oxilean_kernel::expr::mk_let(name, info.ty().clone(), value.clone(), body);
        }
    }
    expr
}

fn lean(e: &Expr, depth: u32) -> Option<String> {
    let sub = |x: &Expr| lean(x, depth);
    Some(match e {
        Expr::BVar(i) => format!("v{}", depth.checked_sub(i.checked_add(1)?)?),
        Expr::FVar(_) => return None,
        Expr::Sort(l) => format!("(Sort {})", l.to_nat()?),
        Expr::Const(n, levels) => {
            let name = n.to_string();
            if !name
                .chars()
                .all(|c| c.is_alphanumeric() || "_.'?!".contains(c))
            {
                return None;
            }
            if levels.is_empty() {
                format!("@{name}")
            } else {
                let lvls = levels
                    .iter()
                    .map(|l| Some(l.to_nat()?.to_string()))
                    .collect::<Option<Vec<_>>>()?;
                format!("@{name}.{{{}}}", lvls.join(", "))
            }
        }
        Expr::App(..) => {
            let (head, args) = e.app_head_args();
            // Locally shared theorems may have implicit parameters too.
            let mut function = sub(head)?;
            if matches!(head, Expr::BVar(_)) {
                function.insert(0, '@');
            }
            let mut terms = vec![function];
            for a in args {
                terms.push(sub(a)?);
            }
            format!("({})", terms.join(" "))
        }
        Expr::Lam(bi, _, ty, body) | Expr::Pi(bi, _, ty, body) => {
            let (open, close) = match bi {
                BinderInfo::Default => ("(", ")"),
                BinderInfo::Implicit => ("{", "}"),
                BinderInfo::StrictImplicit => ("⦃", "⦄"),
                BinderInfo::InstImplicit => ("[", "]"),
            };
            let binder = format!("{open}v{depth} : {}{close}", sub(ty)?);
            let body = lean(body, depth + 1)?;
            if matches!(e, Expr::Lam(..)) {
                format!("(fun {binder} => {body})")
            } else {
                format!("(∀ {binder}, {body})")
            }
        }
        // The body can begin with implicit lambdas. Prevent Lean from
        // inserting them again before elaborating the enclosing let.
        Expr::Let(_, ty, val, body) => format!(
            "@(let v{depth} : {} := {}; {})",
            sub(ty)?,
            sub(val)?,
            lean(body, depth + 1)?
        ),
        Expr::Lit(Literal::Nat(n)) => format!("({n} : Nat)"),
        Expr::Lit(_) => return None,
        Expr::Proj(_, idx, x) => format!("({}).{}", sub(x)?, idx + 1),
    })
}
