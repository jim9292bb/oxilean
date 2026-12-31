//! Composing proofs against a trusted, precompiled Lean library.
//!
//! Module installation has the same trust boundary as loading a compiled
//! library. It is deliberately separate from the player proof interface.
//! Distributors must verify the complete export with oxilean-verify at build
//! time. No user declaration is ever installed in the environment.
#![forbid(unsafe_code)]

mod arena;
mod certificate;
use oxilean_export::{read_compact, read_streaming, ExportDecl, Limits, COMPACT_MAGIC};
use oxilean_kernel::{fuel, ConstantInfo, Environment, Expr, TheoremVal, TypeChecker};
use std::collections::BTreeMap;
use std::io::Cursor;
use wasm_bindgen::prelude::*;

// Give each request its own fuel. A resource cutoff must never be reported
// to the player as a mathematical failure. The kernel can still succeed via
// a different reduction path after an individual reduction hit a depth cap.
const QUERY_BUDGET: u64 = 10_000_000;
const PROOF_BUDGET: u64 = 50_000_000;
fn metered<T>(budget: u64, check: impl FnOnce() -> Option<T>) -> Result<Option<T>, String> {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            fuel::set_budget(None);
        }
    }

    fuel::set_budget(Some(budget));
    let _reset = Reset;
    let result = check();
    if fuel::is_exhausted() {
        Err("Proof exceeds the verification budget".into())
    } else if result.is_none() && fuel::reduction_limit_hit() {
        Err("Kernel reduction limit reached".into())
    } else {
        Ok(result)
    }
}

fn decision(budget: u64, check: impl FnOnce() -> bool) -> Result<bool, String> {
    Ok(metered(budget, || check().then_some(()))?.is_some())
}

/// A compiled mathematical context and a collection of open proof terms.
/// Rules are kept out of the environment so that checking a composition
/// always checks the real terms, including all holes supplied by the user.
#[wasm_bindgen]
pub struct ProofLibrary {
    env: Environment,
    rules: BTreeMap<u32, TheoremVal>,
    goals: BTreeMap<u32, Expr>,
    arena: arena::Arena,
    meta: Option<oxilean_export::Meta>,
}

impl ProofLibrary {
    fn import(&mut self, d: ExportDecl) -> Result<(), String> {
        let env = &mut self.env;
        let mut add = |ci| env.add_constant(ci).map_err(|e| format!("{e:?}"));
        match d {
            ExportDecl::Axiom(v) => {
                let name = v.common.name.to_string();
                if !matches!(name.as_str(), "propext" | "Classical.choice" | "Quot.sound") {
                    return Err(format!("Unexpected axiom: {name}"));
                }
                add(ConstantInfo::Axiom(v))
            }
            ExportDecl::Definition(v) => add(ConstantInfo::Definition(v)),
            ExportDecl::Opaque(v) => add(ConstantInfo::Opaque(v)),
            ExportDecl::Theorem(v) => {
                let name = v.common.name.to_string();
                if let Some(n) = name
                    .strip_prefix("Oxi.r")
                    .and_then(|s| s.parse::<u32>().ok())
                {
                    if self.rules.insert(n, v).is_some() {
                        return Err(format!("Repeated rule: {n}"));
                    }
                    Ok(())
                } else if let Some(n) = name
                    .strip_prefix("Oxi.g")
                    .and_then(|s| s.parse::<u32>().ok())
                {
                    let Expr::Pi(_, _, arg, ret) = v.common.ty else {
                        return Err("Malformed problem type".into());
                    };
                    if arg != ret || self.goals.insert(n, (*arg).clone()).is_some() {
                        return Err(format!("Invalid exercise: {n}"));
                    }
                    Ok(())
                } else {
                    add(ConstantInfo::Theorem(v))
                }
            }
            ExportDecl::Quot(_) | ExportDecl::Inductive(_) => {
                let r = oxilean_export::replay_decl(env, &d);
                if !r.outcome.is_checked() {
                    return Err(format!("{}: {:?}", r.name, r.outcome));
                }
                Ok(())
            }
            ExportDecl::Oversized(_) => Err("Library exceeds the materialization limit".into()),
        }
    }
}

#[wasm_bindgen]
impl ProofLibrary {
    /// Load a trusted library produced from a verified lean4export file.
    #[wasm_bindgen(constructor)]
    pub fn new(data: &[u8]) -> Result<Self, String> {
        let mut lib = Self {
            env: Environment::new(),
            rules: BTreeMap::new(),
            goals: BTreeMap::new(),
            arena: arena::Arena::default(),
            meta: None,
        };
        let mut result = Ok(());
        let install = |decl| {
            if result.is_ok() {
                result = lib.import(decl);
            }
            Ok(())
        };
        let (meta, _) = if data.starts_with(COMPACT_MAGIC) {
            read_compact(data, Limits::default(), install)
        } else {
            read_streaming(Cursor::new(data), Limits::default(), install)
        }
        .map_err(|e| e.to_string())?;
        result?;
        lib.meta = Some(meta);
        Ok(lib)
    }
    /// Number of rules in the module.
    #[wasm_bindgen(getter)]
    pub fn count(&self) -> usize {
        self.rules.len()
    }
    /// IDs need not be consecutive in a compiled module.
    pub fn rule_ids(&self) -> Vec<u32> {
        self.rules.keys().copied().collect()
    }
    /// Independently check a single proof transformer.
    pub fn audit(&self, id: u32) -> Result<bool, String> {
        let r = self.rules.get(&id).ok_or("No such rule")?;
        decision(PROOF_BUDGET, || {
            TypeChecker::new(&self.env).try_check(&r.value, &r.common.ty)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fuel_exhaustion_does_not_poison_later_queries() -> Result<(), String> {
        let exhausted = decision(1, || {
            fuel::charge(2);
            true
        });
        assert!(exhausted.is_err());
        assert!(!fuel::is_metered());
        assert!(decision(QUERY_BUDGET, || true)?);
        assert!(!decision(QUERY_BUDGET, || false)?);
        Ok(())
    }
}
