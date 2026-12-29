//! Stateless tactic checking for a host-supplied goal and an editable script.
//!
//! A successful parse, zero visible goals, or a checked declaration that
//! depends on an admitted fact are individually insufficient. Recheck the
//! stored value in the original environment against the original statement.

use oxilean_elab::frontend::{
    elaborate_source, export_proof, proof_environment, CommandKind, DeclStatus, FrontendOptions,
};
use oxilean_elab::tactic::trace::StepKind;
use oxilean_kernel::{Environment, Expr, Name};

/// Outcome of a single proof submission.
#[derive(Clone, Debug, Default)]
#[cfg_attr(feature = "wasm", derive(serde::Serialize))]
pub struct TacticProofResult {
    /// True only if the proof checked with the permitted axiom set.
    pub verified: bool,
    /// The proof certificate, present exactly on success.
    pub proof: Option<ClosedProof>,
    /// Written tactics in execution order, including nested blocks.
    pub steps: Vec<ProofStep>,
    /// Diagnostics from elaboration, reconstruction or kernel checking.
    pub diagnostics: Vec<String>,
}

/// Explicit terms suitable for independent checking in Lean.
#[derive(Clone, Debug)]
#[cfg_attr(feature = "wasm", derive(serde::Serialize))]
pub struct ClosedProof {
    /// The proposition, including its binders.
    pub ty: String,
    /// The closed proof of that proposition.
    pub term: String,
    /// Transitive axiom dependencies of the proposition and proof.
    pub axioms: Vec<String>,
}

/// One written tactic and its rendered goals.
#[derive(Clone, Debug)]
#[cfg_attr(feature = "wasm", derive(serde::Serialize))]
pub struct ProofStep {
    /// Parsed tactic name.
    pub name: String,
    /// Tactic text.
    pub text: String,
    /// One-based line in the script.
    pub line: usize,
    /// Goals before the step.
    pub before: Vec<String>,
    /// Goals after the step.
    pub after: Vec<String>,
    /// Failure in this step, if any.
    pub error: Option<String>,
}

/// Elaborate only the type of the requested theorem. The signature command
/// is checked on a disposable copy and never added to the proof environment.
fn expected_type(env: &Environment, statement: &str) -> Result<Expr, String> {
    let mut opts = FrontendOptions::check_command();
    opts.timing = false;
    opts.info_tree = false;
    opts.trace_tactics = false;
    opts.add_to_environment = false;
    let signature = format!("axiom _expected {statement}");
    let file = elaborate_source(&signature, &mut env.clone(), &opts);
    if let [d] = file.decls.as_slice() {
        if d.kind == CommandKind::Axiom
            && d.status == DeclStatus::Checked
            && d.name.as_deref() == Some("_expected")
            && file.diagnostics.is_empty()
            && d.tactic_blocks.is_empty()
        {
            return d.ty.clone().ok_or_else(|| "missing goal type".to_string());
        }
    }
    Err("expected one theorem signature (binders and a colon followed by a proposition)".into())
}

fn verify(
    statement: &str,
    script: &str,
    result: &mut TacticProofResult,
) -> Result<ClosedProof, String> {
    let pristine = proof_environment()?;
    let expected = expected_type(&pristine, statement)?;
    let mut env = pristine.clone();
    let mut opts = FrontendOptions::check_command();
    opts.timing = false;
    opts.info_tree = false;
    opts.trace_tactics = true;
    opts.build_tactic_proofs = true;
    let offset = statement.matches('\n').count() + 1;
    let body = script.replace('\n', "\n  ");
    let source = format!("theorem _submission {statement} := by\n  {body}");
    let file = elaborate_source(&source, &mut env, &opts);
    result.diagnostics = file.diagnostics.iter().map(|d| d.message.clone()).collect();
    let [d] = file.decls.as_slice() else {
        return Err("expected one theorem with a tactic block".into());
    };
    if let Some(trace) = &d.trace {
        result.steps = trace
            .steps
            .iter()
            .filter(|s| s.kind == StepKind::Tactic)
            .map(|s| ProofStep {
                name: s.name.clone(),
                text: s.text.clone(),
                line: s.span.line.saturating_sub(offset),
                before: s.goals_before.iter().map(|g| g.pretty.clone()).collect(),
                after: s.goals_after.iter().map(|g| g.pretty.clone()).collect(),
                error: s.error.as_ref().map(|e| e.message.clone()),
            })
            .collect();
    }
    if d.kind != CommandKind::Theorem
        || d.name.as_deref() != Some("_submission")
        || d.status != DeclStatus::Checked
        || !d.admitted.is_empty()
        || !d.unverified_deps.is_empty()
        || !file.diagnostics.is_empty()
        || file.first_blocker().is_some()
        || result.steps.is_empty()
    {
        return Err("no fully checked tactic proof".into());
    }
    let info = env
        .find(&Name::str("_submission"))
        .ok_or("missing theorem")?;
    if !info.is_theorem() || info.ty() != &expected {
        return Err("submitted theorem does not match the requested statement".into());
    }
    let value = info.value().ok_or("missing proof term")?;
    let proof = export_proof(&pristine, &expected, value)?;
    for axiom in &proof.axioms {
        if !matches!(
            axiom.as_str(),
            "propext" | "Classical.choice" | "Quot.sound"
        ) {
            return Err(format!("unapproved axiom: {axiom}"));
        }
    }
    Ok(ClosedProof {
        ty: proof.ty,
        term: proof.term,
        axioms: proof.axioms,
    })
}

/// Check a single proposition, e.g. `(A : Prop) : A → A`, against tactics
/// such as `intro h; exact h`. The caller owns the statement and any level
/// rules. The proof must not include `:= by` or additional declarations.
pub fn check_tactic_proof(statement: &str, script: &str) -> TacticProofResult {
    let mut result = TacticProofResult::default();
    match verify(statement, script, &mut result) {
        Ok(proof) => {
            result.verified = true;
            result.proof = Some(proof);
        }
        Err(e) if result.diagnostics.is_empty() => result.diagnostics.push(e),
        Err(_) => {}
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checked_terms_and_steps_are_returned_together() {
        let result = check_tactic_proof("(A : Prop) : A → A", "intro a\nexact a");
        assert!(result.verified, "{result:?}");
        assert_eq!(result.steps.len(), 2);
        assert_eq!(result.steps[0].line, 1);
        assert_eq!(result.steps[1].line, 2);
        assert!(!result.steps[0].before.is_empty());
        assert!(result.steps[1].after.is_empty());
        assert!(result.diagnostics.is_empty());
        let proof = result.proof.unwrap();
        assert!(proof.axioms.is_empty());
        assert!(!proof.term.contains("sorry"));
        let classical = check_tactic_proof("{P : Prop} : ¬¬P ↔ P", "rw [not_not]");
        assert!(classical.verified, "{classical:?}");
        assert_eq!(
            classical.proof.unwrap().axioms,
            ["Classical.choice", "propext"]
        );
    }

    #[test]
    fn no_admissions_extra_commands_or_state_leaks() {
        for (statement, body) in [
            (": False", "exact _expected"),
            (": False", "exact _submission"),
            (": False", "sorry"),
            (": False", "admit"),
            (": False", "exact sorry"),
            (": True", "exact True.intro\naxiom forged : False"),
            (": False", "exact forged"),
            (": True\naxiom forged : False", "exact forged"),
            ("(P : Prop) : P → P", "intro h"),
            ("(P : Prop) : P → P", "intro h; exact ?_"),
            (
                "(P : Prop) : P → P",
                "intro h; have bot : False := by sorry; exact h",
            ),
            ("(P : Prop) : P → P", "intro h; no_such_tactic; exact h"),
            (": Nat", "exact 0"),
        ] {
            let out = check_tactic_proof(statement, body);
            assert!(
                !out.verified && out.proof.is_none() && !out.diagnostics.is_empty(),
                "{body}: {out:?}"
            );
        }
        assert!(check_tactic_proof(": True", "exact True.intro").verified);
    }
}
