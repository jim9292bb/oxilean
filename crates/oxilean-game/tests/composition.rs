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

fn compact_module() -> Vec<u8> {
    let mut bytes = oxilean_export::COMPACT_MAGIC.to_vec();
    let start = MODULE.find(r#"{"ie":3,"#).expect("first binder");
    let end = MODULE.find(r#"{"thm":"#).expect("first declaration");
    bytes.extend_from_slice(&MODULE.as_bytes()[..start]);
    // i3..8 above. Each child is a distance to an earlier record.
    bytes.extend_from_slice(&[
        5, 6, 2, 1, 5, 5, 4, 1, 1, 6, 4, 4, 1, 5, 6, 1, 5, 6, 3, 3, 1, 6, 4, 7,
    ]);
    bytes.extend_from_slice(&MODULE.as_bytes()[end..]);
    bytes.extend_from_slice(&[0, 3, 9]); // i9: app 6 0
    bytes
}

#[test]
fn compact_transport_preserves_the_export_and_certificate() -> Result<(), String> {
    use oxilean_export::{read_compact, read_streaming, Limits};
    let mut plain = MODULE.as_bytes().to_vec();
    plain.extend_from_slice(b"{\"ie\":9,\"app\":{\"fn\":6,\"arg\":0}}\n");
    let mut packed = compact_module();
    // Include a multi-byte backwards reference and all eight binder tags.
    for index in 10..=128 {
        let line = format!("{{\"ie\":{index},\"bvar\":0}}\n");
        packed.extend_from_slice(line.as_bytes());
        plain.extend_from_slice(line.as_bytes());
    }
    let kinds = ["default", "implicit", "strictImplicit", "instImplicit"];
    for tag in 1..=8u8 {
        let i = 128 + tag;
        let kind = kinds[usize::from((tag - 1) % 4)];
        let op = if tag <= 4 { "lam" } else { "forallE" };
        let line = format!(
            "{{\"ie\":{i},\"{op}\":{{\"binderInfo\":\"{kind}\",\"name\":6,\"type\":0,\"body\":1}}}}\n"
        );
        plain.extend_from_slice(line.as_bytes());
        packed.extend_from_slice(&[tag, 6, i, 1, i - 1, 1]);
    }
    let stats =
        read_streaming(&plain[..], Limits::default(), |_| Ok(())).map_err(|e| e.to_string())?;
    let other = read_compact(&packed, Limits::default(), |_| Ok(())).map_err(|e| e.to_string())?;
    assert_eq!(stats, other);
    assert!(read_streaming(&packed[..], Limits::default(), |_| Ok(())).is_err());
    assert!(read_compact(&plain, Limits::default(), |_| Ok(())).is_err());
    let limited = Limits {
        materialize_budget: 1,
        ..Limits::default()
    };
    assert!(read_compact(&packed, limited, |_| Ok(())).is_err());
    let prove = |data: &[u8]| -> Result<String, String> {
        let mut lib = ProofLibrary::new(data)?;
        assert!(lib.audit(4)? && lib.audit(82)?);
        let arg = lib.apply(4, &[])?;
        let term = lib.apply(82, &[arg])?;
        lib.certify(7, term)
    };
    assert_eq!(prove(&plain)?, prove(&packed)?);
    Ok(())
}

#[test]
fn compact_transport_rejects_malformed_records_and_untrusted_axioms() {
    use oxilean_export::COMPACT_MAGIC;
    let packed = compact_module();
    for suffix in [
        &[0u8][..],                      // truncated application
        &[0, 0, 1],                      // self-reference
        &[0, 11, 1],                     // reference before the start of the pool
        &[1, 8, 1, 1],                   // missing binder name
        &[9, 1, 1, 1],                   // unknown record
        &[0, 128, 0, 1],                 // non-canonical varint
        &[0, 255, 255, 255, 255, 16, 1], // not a u32
        b"{\"ie\":10,\"bvar\":0}",       // missing newline
        b"{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":6,\"type\":4}}\n",
    ] {
        let mut bad = packed.clone();
        bad.extend_from_slice(suffix);
        assert!(ProofLibrary::new(&bad).is_err(), "{suffix:?}");
    }
    assert!(ProofLibrary::new(COMPACT_MAGIC).is_err());
    assert!(ProofLibrary::new(&[COMPACT_MAGIC, &[0, 1, 1]].concat()).is_err());
    assert!(ProofLibrary::new(&packed[..packed.len() - 1]).is_err());
}
