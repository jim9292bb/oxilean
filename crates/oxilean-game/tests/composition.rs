//! Small self-contained Lean export. There is no dependency on a Mathlib
//! checkout and the exercise can also be proved with no library rules.
use oxilean_game::ProofLibrary;
use oxilean_kernel::fuel;

// T := ∀ P : Prop, P → P
// Oxi.g7 : T → T, Oxi.r82 : T → T, Oxi.r4 : T
const MODULE: &str = r#"{"meta":{"exporter":{"name":"lean4export","version":"3.1.0"},"format":{"version":"3.1.0"},"lean":{"githash":"611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9","version":"4.36.0"}}}
{"in":1,"str":{"pre":0,"str":"Oxi"}}
{"in":2,"str":{"pre":1,"str":"g7"}}
{"in":3,"str":{"pre":1,"str":"r82"}}
{"in":4,"str":{"pre":1,"str":"r4"}}
{"in":5,"str":{"pre":0,"str":"P"}}
{"in":6,"str":{"pre":0,"str":"h"}}
{"ie":0,"sort":0}
{"ie":1,"bvar":0}
{"ie":2,"bvar":1}
{"ie":3,"forallE":{"binderInfo":"default","body":2,"name":6,"type":1}}
{"ie":4,"forallE":{"binderInfo":"default","body":3,"name":5,"type":0}}
{"ie":5,"lam":{"binderInfo":"default","body":1,"name":6,"type":1}}
{"ie":6,"lam":{"binderInfo":"default","body":5,"name":5,"type":0}}
{"ie":7,"forallE":{"binderInfo":"default","body":4,"name":6,"type":4}}
{"ie":8,"lam":{"binderInfo":"default","body":1,"name":6,"type":4}}
{"thm":{"all":[2],"levelParams":[],"name":2,"type":7,"value":8}}
{"thm":{"all":[3],"levelParams":[],"name":3,"type":7,"value":8}}
{"thm":{"all":[4],"levelParams":[],"name":4,"type":4,"value":6}}
"#;

fn library() -> Result<ProofLibrary, String> {
    ProofLibrary::new(MODULE.as_bytes())
}

#[test]
fn composes_sparse_rules_and_exports_only_the_proof() -> Result<(), String> {
    let mut lib = library()?;
    assert_eq!(lib.count(), 2);
    assert_eq!(lib.rule_ids(), [4, 82]);
    assert!(lib.audit(4)? && lib.audit(82)?);
    let goal = lib.goal(7)?;
    assert_eq!(lib.schema(82, 1)?, [goal, goal]);
    assert!(lib.schema(4, 1).is_err());
    assert!(lib.symbol("Oxi.r4", &[]).is_err());
    assert!(lib.symbol("Oxi.g7", &[]).is_err());
    let base = lib.apply(4, &[])?;
    let full = lib.apply(82, &[base])?;
    let export = lib.certify(7, full)?;
    assert!(export.contains("playerProof") && !export.contains("Oxi"));
    assert_eq!(ProofLibrary::new(export.as_bytes())?.count(), 0);
    assert!(!fuel::is_metered());
    Ok(())
}

#[test]
fn constructs_a_fresh_proof_with_renamed_binders() -> Result<(), String> {
    let mut lib = library()?;
    let goal = lib.goal(7)?;
    lib.freeze();
    let prop = lib.sort(0)?;
    let var = lib.bound(0)?;
    let inner = lib.bind(false, "proof", var, var, 0)?;
    let proof = lib.bind(false, "Q", prop, inner, 0)?;
    let ty = lib.infer(proof)?;
    assert_eq!(lib.key(ty)?, lib.key(goal)?);
    assert!(lib.equivalent(ty, goal)?);
    assert!(lib.checks(proof, goal)?);
    assert!(lib.certify(7, proof)?.contains("proof"));
    lib.reset();
    assert!(lib.inspect(proof).is_err());
    assert_eq!(lib.goal(7)?, goal);
    Ok(())
}

#[test]
fn fails_closed_for_unbound_or_incorrect_proofs() -> Result<(), String> {
    let mut lib = library()?;
    let prop = lib.sort(0)?;
    let var = lib.bound(0)?;
    let goal = lib.goal(7)?;
    assert_eq!(lib.infer(var)?, 0);
    assert!(!lib.checks(var, goal)?);
    assert!(lib.certify(7, var).is_err());
    assert!(lib.certify(7, prop).is_err());
    assert!(lib.certify(42, prop).is_err());
    assert!(lib.certify(7, 0).is_err());
    let missing = lib.apply(82, &[])?;
    let bad = lib.apply(82, &[prop])?;
    assert!(lib.certify(7, missing).is_err());
    assert!(lib.certify(7, bad).is_err());
    assert!(!fuel::is_metered());
    assert!(lib.apply(123, &[]).is_err());
    assert!(lib.symbol("sorryAx", &[0]).is_err());
    assert!(lib.bound(4097).is_err());
    assert!(lib.sort(65).is_err());
    Ok(())
}

#[test]
fn rejects_duplicate_declarations_and_foreign_axioms() {
    for line in MODULE.lines().filter(|s| s.starts_with(r#"{"thm""#)) {
        assert!(ProofLibrary::new(format!("{MODULE}{line}\n").as_bytes()).is_err());
    }
    let axiom = r#"{"axiom":{"isUnsafe":false,"levelParams":[],"name":6,"type":4}}"#;
    assert!(ProofLibrary::new(format!("{MODULE}{axiom}\n").as_bytes()).is_err());
    let malformed = MODULE.replace(r#""name":2,"type":7"#, r#""name":2,"type":4"#);
    assert!(ProofLibrary::new(malformed.as_bytes()).is_err());
}

#[test]
fn a_rule_with_a_lying_type_is_not_a_proof() -> Result<(), String> {
    let broken = MODULE.replace(r#""type":4,"value":6"#, r#""type":4,"value":0"#);
    let mut lib = ProofLibrary::new(broken.as_bytes())?;
    assert!(!lib.audit(4)?);
    let bad = lib.apply(4, &[])?;
    let term = lib.apply(82, &[bad])?;
    assert!(lib.certify(7, term).is_err());
    Ok(())
}
