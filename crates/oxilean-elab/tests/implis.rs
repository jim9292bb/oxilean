//! Check the original Robo Logo and Implis main paths. The fixture contains tactics,
//! never proof terms. Nothing in the elaborator depends on a level number.
mod data_gate;

use oxilean_elab::frontend::{
    elaborate_source, prelude_environment, proof_environment, DeclStatus, FrontendOptions,
};
use oxilean_elab::tactic::trace::StepKind;
use oxilean_kernel::{axiom::transitive_axiom_deps, Environment, Expr, Name, TypeChecker};
use serde_json::Value;

fn axioms(env: &Environment, proof: &Expr) -> Vec<String> {
    let mut names = transitive_axiom_deps(proof, env)
        .into_iter()
        .filter(|n| env.find(n).expect("unknown dependency").is_axiom())
        .map(|n| n.to_string())
        .collect::<Vec<_>>();
    names.sort();
    names
}

fn opts(trace: bool) -> FrontendOptions {
    let mut opts = FrontendOptions::default();
    opts.build_tactic_proofs = true;
    opts.trace_tactics = trace;
    opts.info_tree = trace;
    opts.timing = false;
    opts
}

#[test]
fn classical_helpers_are_checked_theorems_in_an_isolated_environment() {
    let env = proof_environment().unwrap();
    let ordinary = prelude_environment().unwrap();
    for name in ["Classical.em", "Classical.not_not", "not_not"] {
        let n = Name::str(name);
        assert!(ordinary.find(&n).is_none());
        let c = env.find(&n).unwrap();
        assert!(c.is_theorem());
        let value = c.value().unwrap();
        assert!(value.is_closed() && value.free_vars().is_empty());
        TypeChecker::new(&env).check(value, c.ty()).unwrap();
        assert_eq!(axioms(&env, value), ["Classical.choice", "propext"]);
    }
    assert!(ordinary.find(&Name::str("PSum")).is_none());
}

#[test]
fn all_implis_proofs_check_with_and_without_tracing() {
    check_world("implis");
}

#[test]
fn all_logo_proofs_check_with_and_without_tracing() {
    check_world("logo");
}

fn check_world(world: &str) {
    if data_gate::absent() {
        return;
    }
    let cases: Vec<Value> = serde_json::from_str(
        &std::fs::read_to_string(format!("tests/fixtures/{world}/cases.json")).unwrap(),
    )
    .unwrap();
    assert_eq!(cases.len(), 14);
    let pristine = proof_environment().unwrap();
    for (i, case) in cases.iter().enumerate() {
        let level = i + 1;
        assert_eq!(case["level"], level);
        let statement = case["statement"].as_str().unwrap();
        let proof = case["proof"].as_str().unwrap();
        let source = format!("theorem trial {statement} := by\n{proof}");
        let mut bodies = Vec::new();
        for trace in [false, true] {
            let mut env = pristine.clone();
            let file = elaborate_source(&source, &mut env, &opts(trace));
            let context = format!("{world} {level}, trace={trace}: {:?}", file.diagnostics);
            assert!(file.diagnostics.is_empty(), "{context}");
            assert!(file.first_blocker().is_none(), "{context}");
            assert_eq!(file.decls.len(), 1, "{context}");
            let d = &file.decls[0];
            assert_eq!(d.status, DeclStatus::Checked, "{context}");
            assert!(
                d.admitted.is_empty() && d.unverified_deps.is_empty(),
                "{context}"
            );
            assert_eq!(d.trace.is_some(), trace, "{context}");
            if let Some(run) = &d.trace {
                let only = case["only"].as_array().unwrap();
                let disabled = case["disabled"].as_array().unwrap();
                let mut seen = vec![];
                for step in &run.steps {
                    assert!(
                        step.admitted.is_empty() && step.error.is_none(),
                        "{context}"
                    );
                    if step.kind == StepKind::Tactic {
                        let name = step.name.as_str();
                        assert!(!disabled.iter().any(|x| x == name), "{context}: {name}");
                        assert!(
                            only.is_empty() || only.iter().any(|x| x == name),
                            "{context}: {name}"
                        );
                        seen.push(name);
                    }
                }
                let expected = proof
                    .lines()
                    .flat_map(|l| {
                        let mut words = l.split_whitespace();
                        let first = words.next().unwrap();
                        std::iter::once(first).chain(if first == "·" {
                            words.next()
                        } else {
                            None
                        })
                    })
                    .collect::<Vec<_>>();
                assert_eq!(seen, expected, "{context}");
            }
            let c = env.find(&Name::str("trial")).unwrap();
            assert!(c.is_theorem());
            let term = c.value().unwrap();
            assert!(term.is_closed() && term.free_vars().is_empty(), "{context}");
            // The new theorem is absent here. Self references cannot check.
            TypeChecker::new(&pristine).check(term, c.ty()).unwrap();
            let permitted = match (world, level) {
                ("implis", 8) => vec!["propext"],
                ("logo", 1) | ("implis", 12..=14) => vec!["Classical.choice", "propext"],
                _ => vec![],
            };
            assert_eq!(axioms(&pristine, term), permitted, "{context}");
            bodies.push(term.clone());
        }
        assert_eq!(
            bodies[0], bodies[1],
            "trace changed the level {level} proof"
        );
        // Keep each statement and the initial steps, replace the last step
        // with an admission. A solved goal view is insufficient for success.
        let broken = format!("{}\n  sorry", source.rsplit_once('\n').unwrap().0);
        let mut env = pristine.clone();
        let file = elaborate_source(&broken, &mut env, &opts(true));
        assert_ne!(
            file.decls[0].status,
            DeclStatus::Checked,
            "level {level}: {broken}"
        );
    }
}

#[test]
fn logic_tactics_are_general_and_fail_closed() {
    let pristine = proof_environment().unwrap();
    for trace in [false, true] {
        for (expect, inputs) in [
            (true, &[
                "(X Y Z : Prop) (f : X → Y) (g : Y → Z) (x : X) : Z := by apply f at x; apply g at x; exact x",
                "(X Y : Prop) (f : X ↔ Y) (y : Y) : X := by apply f.mpr at y; exact y",
                "(n : Nat) : n = n := by revert n; intro m; rfl",
                "(X Y : Prop) (f : X → Y) (x : X) : Y := by revert x; exact f",
                "(P Q : Prop) (h : P ↔ Q) : Q ↔ P := by symm at h; assumption",
                "(a b : Nat) (h : a = b) : b = a := by symm at h; exact h",
                "(a b c : Nat) (h : a = b) (g : c = b) : a = c := by trans b; exact h; symm; exact g",
                "(X Y Z : Prop) (f : X ↔ Y) (g : Z ↔ Y) : X ↔ Z := by trans Y; exact f; symm; exact g",
                "(X Y : Prop) : (X ∧ Y) ∨ ¬(X ∧ Y) := by by_cases h : X ∧ Y; left; exact h; right; exact h",
                "(P : Prop) (n : ¬P) (p : P) : False := by contradiction",
                "(P : Prop) (bot : False) : P := by contradiction",
                "(P : Prop) : ¬¬P ↔ P := by rw [not_not]",
            ][..]),
            (false, &[
                "(P : Prop) : P := by by_cases h : P; assumption; assumption",
                "(P : Prop) : P ∨ ¬P := by by_cases h : P; left; exact h",
                "(P : Prop) : P ∨ ¬P := by by_cases h : P; left; exact h; right; sorry",
                "(P : Prop) : P ∨ ¬P := by by_cases h : Nat; left; exact h; right; exact h",
                "(P : Prop) (p : P) : False := by contradiction",
                "(P Q : Prop) (p : P) (f : Q → P) : P := by apply f at p; assumption",
                "(P Q : Prop) (p : P) (f : P → Q) : P := by apply f at p; assumption",
                "(P Q : Prop) (p : P) (f : P → Q) : Q := by apply f at p junk; assumption",
                "(P Q : Prop) (p : P) : P := by revert q; assumption",
                "(P : Prop) (p : P) : P := by revert P; assumption",
                "(P Q : Prop) (f : P ↔ Q) : P ↔ Q := by symm at f; assumption",
                "(P : Prop) (p : P) : P := by symm at p; assumption",
                "(P Q : Prop) (f : P ↔ Q) : Q ↔ P := by symm junk; assumption",
                "(P Q : Prop) (f : P ↔ Q) : P ↔ Q := by trans Nat; assumption; assumption",
                "(P : Prop) : ¬¬P ↔ ¬P := by rw [not_not]",
            ][..]),
        ] {
            for input in inputs {
                let mut env = pristine.clone();
                let src = format!("theorem trial {input}");
                let file = elaborate_source(&src, &mut env, &opts(trace));
                assert_eq!(file.decls.len(), 1, "{src}");
                let d = &file.decls[0];
                assert_eq!(d.status == DeclStatus::Checked, expect,
                    "trace={trace}, {src}: {:?}", file.diagnostics);
                if expect {
                    assert!(file.diagnostics.is_empty(), "{src}");
                    let info = env.find(&Name::str("trial")).unwrap();
                    TypeChecker::new(&pristine).check(info.value().unwrap(),info.ty()).unwrap();
                }
            }
        }
    }
}

#[test]
fn repeated_iff_steps_share_each_child_proof() {
    let pristine = proof_environment().unwrap();
    for step in ["symm; ", "trans P; rfl; "] {
        let mut env = pristine.clone();
        let script = step.repeat(12);
        let src = format!("theorem trial (P Q : Prop) (h : P ↔ Q) : P ↔ Q := by {script}exact h");
        let file = elaborate_source(&src, &mut env, &opts(false));
        assert_eq!(
            file.decls[0].status,
            DeclStatus::Checked,
            "{src}: {:?}",
            file.diagnostics
        );
        let info = env.find(&Name::str("trial")).unwrap();
        let exported =
            oxilean_elab::frontend::export_proof(&pristine, info.ty(), info.value().unwrap())
                .unwrap();
        assert!(exported.term.len() < 6000, "expanded repeated {step}");
    }
}
