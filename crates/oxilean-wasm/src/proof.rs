//! Stateless tactic checking for a host-supplied goal and an editable script.
//!
//! A successful parse, zero visible goals, or a checked declaration that
//! depends on an admitted fact are individually insufficient. Recheck the
//! stored value in the original environment against the original statement.

use oxilean_elab::frontend::{
    elaborate_source, export_proof, proof_environment, CommandKind, DeclStatus, DiagnosticCause,
    FrontendOptions,
};
use oxilean_elab::tactic::trace::{GoalView, StepKind};
use oxilean_kernel::{Environment, Expr, Name};

/// Outcome of a single proof submission.
#[derive(Clone, Debug, Default)]
#[cfg_attr(feature = "wasm", derive(serde::Serialize))]
pub struct TacticProofResult {
    /// True only if the proof checked with the permitted axiom set.
    pub verified: bool,
    /// The proof certificate, present exactly on success.
    pub proof: Option<ClosedProof>,
    /// State at entry to the outer by block, even for an empty script.
    pub initial: Vec<ProofGoal>,
    /// Source positions corresponding to frontend diagnostics.
    pub locations: Vec<ProofLocation>,
    /// Written tactics in execution order, including nested blocks.
    pub steps: Vec<ProofStep>,
    /// Diagnostics from elaboration, reconstruction or kernel checking.
    pub diagnostics: Vec<String>,
}

/// A zero-based UTF-16 position relative to the player's script.
#[derive(Clone, Debug)]
#[cfg_attr(feature = "wasm", derive(serde::Serialize))]
pub struct ProofLocation {
    /// The line in the script.
    pub line: u32,
    /// The character within the line.
    pub character: u32,
    /// Whether the diagnostic belongs to the entire outer tactic block.
    pub outer: bool,
}

/// A goal without kernel-internal names or indices.
#[derive(Clone, Debug)]
#[cfg_attr(feature = "wasm", derive(serde::Serialize))]
pub struct ProofGoal {
    /// Case tag, if any.
    pub tag: Option<String>,
    /// Consecutive hypotheses of the same type are grouped.
    pub hyps: Vec<ProofHypothesis>,
    /// The proposition to prove.
    pub target: String,
}

/// A group of hypotheses in display order.
#[derive(Clone, Debug)]
#[cfg_attr(feature = "wasm", derive(serde::Serialize))]
pub struct ProofHypothesis {
    /// Local names as displayed in the infoview.
    pub names: Vec<String>,
    /// Shared type.
    pub ty: String,
    /// Whether the local proves a proposition, independent of its printed notation.
    #[cfg_attr(feature = "wasm", serde(rename = "isAssumption"))]
    pub is_assumption: bool,
    /// Body, for a let binding with a visible value.
    pub value: Option<String>,
}

fn views(env: &Environment, goals: &[GoalView]) -> Vec<ProofGoal> {
    goals
        .iter()
        .map(|g| {
            let locals = g
                .hyp_fvars
                .iter()
                .zip(&g.hyp_types)
                .filter_map(|(id, ty)| id.map(|id| (id.0, ty.clone())))
                .collect();
            let mut tc = oxilean_kernel::TypeChecker::with_fvar_types(env, &locals);
            // Rendering groups adjacent binders of the same type. Keep those groups
            // but classify them using the underlying local expressions.
            let mut offset = 0;
            let hyps = g
                .hyps
                .iter()
                .map(|h| {
                    let is_assumption = g.hyp_types.get(offset).is_some_and(|ty| tc.is_prop(ty));
                    offset += h.names.len();
                    ProofHypothesis {
                        names: h.names.clone(),
                        ty: h.ty.clone(),
                        is_assumption,
                        value: h.value.clone(),
                    }
                })
                .collect();
            ProofGoal {
                tag: g.user_name.clone(),
                target: g.target.clone(),
                hyps,
            }
        })
        .collect()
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
    /// Whether the step belongs directly to the outer tactic sequence.
    pub outer: bool,
    /// Structured goals after the step, including a goal's local context.
    pub goals: Vec<ProofGoal>,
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
    // Report errors from the same environment that checked the goal. The
    // ordinary source checker has a different prelude (e.g. for ℕ and <).
    if let Some(diag) = file.diagnostics.first() {
        return Err(diag.message.clone());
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
    // Diagnostics on the generated theorem header concern the whole proof.
    // Attribute those to the final turn, not a column inside the host's signature.
    let last_line = script.matches('\n').count() as u32;
    result.locations = file
        .diagnostics
        .iter()
        .map(|diag| {
            let pos = diag.range.start;
            let (line, character) = match pos.line.checked_sub(offset as u32) {
                Some(line) => (line, pos.character.saturating_sub(2)),
                None => (last_line, 0),
            };
            ProofLocation {
                line,
                character,
                outer: false,
            }
        })
        .collect();
    let [d] = file.decls.as_slice() else {
        return Err("expected one theorem with a tactic block".into());
    };
    if let Some(trace) = &d.trace {
        let block = trace
            .steps
            .iter()
            .find(|s| s.kind == StepKind::Block && s.parent.is_none());
        if let Some(root) = block {
            result.initial = views(&pristine, &root.goals_before);
            for (loc, diag) in result.locations.iter_mut().zip(&file.diagnostics) {
                loc.outer = matches!(&diag.cause, DiagnosticCause::Tactic(t) if t.step == root.id);
            }
        }
        // Only the direct children of the outer by-token are player steps.
        // Nested tactic blocks and combinators have their own child traces.
        let outer_by = block.and_then(|root| {
            trace
                .steps
                .iter()
                .find(|step| step.parent == Some(root.id) && step.kind == StepKind::ByToken)
        });
        result.steps = trace
            .steps
            .iter()
            .filter(|s| s.kind == StepKind::Tactic)
            .map(|s| {
                // A later failing rule rolls back the tactic. For the editor
                // retain the intermediate goals of the last traced rule only.
                // Verification below still rejects the entire submission.
                let visible = if s.error.is_some()
                    && matches!(s.name.as_str(), "rw" | "nth_rw" | "rewrite")
                {
                    trace
                        .steps
                        .iter()
                        .rev()
                        .find(|part| {
                            part.parent == Some(s.id)
                                && part.kind == StepKind::Part
                                && part.name == "rule"
                        })
                        .unwrap_or(s)
                } else {
                    s
                };
                ProofStep {
                    name: s.name.clone(),
                    text: s.text.clone(),
                    line: s.span.line.saturating_sub(offset),
                    outer: outer_by.is_some_and(|by| s.parent == Some(by.id)),
                    goals: views(&pristine, &visible.goals_after),
                    before: s.goals_before.iter().map(|g| g.pretty.clone()).collect(),
                    after: visible
                        .goals_after
                        .iter()
                        .map(|g| g.pretty.clone())
                        .collect(),
                    error: s.error.as_ref().map(|e| e.message.clone()),
                }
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
    fn bad_headers_report_the_first_error_in_the_proof_environment() {
        let result = check_tactic_proof("(n : ℕ) (h : n < 5) : MissingPredicate n", "assumption");
        assert!(!result.verified && result.proof.is_none() && result.initial.is_empty());
        assert!(
            result.diagnostics[0].contains("MissingPredicate"),
            "{result:?}"
        );
        let malformed = check_tactic_proof("(n : ℕ) : ∑ n", "rfl");
        assert!(
            malformed.diagnostics[0].starts_with("parse error"),
            "{malformed:?}"
        );
        assert!(!malformed.verified && malformed.proof.is_none());
    }

    #[test]
    fn checked_nat_order_has_no_axioms_or_private_export_names() {
        proof_environment().expect("checked order prelude");
        let result = check_tactic_proof(
            "(n : ℕ) (h₁ : 10 > n) (h₂ : 1 < n) (h₃ : n ≠ 5) : 1 < n",
            "assumption",
        );
        assert!(result.verified, "{result:?}");
        let goal = &result.initial[0];
        assert!(!goal.hyps[0].is_assumption);
        assert!(goal.hyps[1..].iter().all(|h| h.is_assumption));
        assert_eq!(goal.hyps[1].ty, "10 > n");
        let grouped = check_tactic_proof("(P Q : Prop) (m n : Nat) (p q : P) : Q", "");
        let flags = grouped.initial[0]
            .hyps
            .iter()
            .map(|h| h.is_assumption)
            .collect::<Vec<_>>();
        assert_eq!(flags, [false, false, true]);
        assert_eq!(goal.target, "1 < n");
        let proof = result.proof.unwrap();
        assert!(proof.axioms.is_empty());
        assert!(!proof.ty.contains("OxiLean") && !proof.term.contains("OxiLean"));
        for sig in [
            "(a b : Nat) (h : a ≤ b) : b ≥ a",
            "(b a : ℕ) (h : a > b) : b < a",
        ] {
            let r = check_tactic_proof(sig, "assumption");
            assert!(r.verified, "{sig} {r:?}");
        }
        for sig in ["(a b : Nat) (h : a < b) : b < a", "(x : Prop) : x > x"] {
            assert!(!check_tactic_proof(sig, "assumption").verified);
        }
    }

    #[test]
    fn contradiction_checks_the_endpoints_of_a_negated_equality() {
        for (sig, valid) in [
            ("(n : ℕ) (h : n ≠ n) : n = 37", true),
            ("(n : Nat) (h : ¬(n = n)) : False", true),
            ("(A : Type) (x y : A) (h : x ≠ y) : False", false),
            ("(n : Nat) (h : n ≠ 0) : False", false),
        ] {
            let r = check_tactic_proof(sig, "contradiction");
            assert_eq!(r.verified, valid, "{sig} {r:?}");
            assert_eq!(r.proof.is_some(), valid);
        }
    }

    #[test]
    fn constructor_steps_are_recorded_at_each_nesting_depth() {
        let sig = "(A B C : Prop) (h : A ∧ B ∧ C) : B";
        for (statement, script) in [
            (sig, "obtain ⟨_h₁, g, _h₃⟩ := h\nassumption"),
            (sig, "rcases h with ⟨a, ⟨b,c⟩⟩\nexact b"),
            (
                "(A B C : Prop) (h : (A ∧ B) ∧ C) : B",
                "obtain ⟨⟨a,b⟩,c⟩ := h\nexact b",
            ),
            (
                "(A B : Prop) (h : (A ∧ B) ∨ B) : B",
                "obtain ⟨a,b⟩ | b := h\n· assumption\n· assumption",
            ),
        ] {
            let r = check_tactic_proof(statement, script);
            assert!(r.verified, "{statement} {script} {r:?}");
        }
        for bad in ["obtain ⟨a,b,c⟩ := h\nexact a", "obtain ⟨a,b,c⟩ := h\nsorry"] {
            assert!(!check_tactic_proof(sig, bad).verified);
        }
    }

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
        let exported = classical.proof.unwrap();
        assert_eq!(exported.axioms, ["Classical.choice", "propext"]);
        assert!(!exported.term.contains("not_not"));
        assert!(!exported.term.contains("Classical.em"));
        assert!(exported.term.contains("@Classical.choice"));
    }

    #[test]
    fn repeated_case_splits_share_one_excluded_middle_proof() {
        let result = check_tactic_proof(
            "(P Q : Prop) : (P ∨ ¬P) ∧ (Q ∨ ¬Q)",
            "constructor\n· by_cases P\n  · left; assumption\n  · right; assumption\n· by_cases Q\n  · left; assumption\n  · right; assumption",
        );
        assert!(result.verified, "{result:?}");
        let proof = result.proof.unwrap();
        assert_eq!(proof.axioms, ["Classical.choice", "propext"]);
        assert!(!proof.term.contains("Classical.em"));
        assert_eq!(proof.term.matches("(let ").count(), 1);
    }

    #[test]
    fn a_classical_rewrite_exports_without_mathlib() {
        let statement = "{A B : Prop} : (A → B) ↔ ¬ A ∨ B";
        let rule = "rw [imp_iff_or_not]";
        let partial = check_tactic_proof(statement, rule);
        assert!(!partial.verified);
        assert_eq!(
            partial.steps[0].goals[0].target, "B ∨ ¬A ↔ ¬A ∨ B",
            "{partial:?}"
        );
        let branch = "intro h\nobtain h | h := h\nright\nassumption\nleft\nassumption";
        let result = check_tactic_proof(
            statement,
            &format!("{rule}\nconstructor\n{branch}\n{branch}"),
        );
        assert!(result.verified, "{result:?}");
        let proof = result.proof.unwrap();
        assert!(!proof.term.contains("imp_iff_or_not"));
        assert!(proof.term.starts_with("@(let "));
        assert!(!proof.term.contains("Classical.em"));
        assert!(!proof.term.contains("sorry"));
        assert_eq!(proof.axioms, ["Classical.choice", "propext"]);
    }

    #[test]
    fn selected_occurrences_preserve_the_exact_motive_in_proof_terms() {
        for (statement, script) in [
            (
                "(A B : Prop) (h : A ↔ B) : (A ∧ A) ↔ (A ∧ B)",
                "nth_rw 2 [h]",
            ),
            (
                "(A B : Prop) (h : A ↔ B) : (A ∧ A) ↔ (B ∧ B)",
                "nth_rw 1 2 [h]",
            ),
            (
                "(A B : Prop) : (¬¬A ∨ ¬¬B) ↔ (¬¬A ∨ B)",
                "nth_rw 2 [not_not]",
            ),
            (
                "(A B : Prop) (h : A ↔ B) (x : B ∧ B) : B ∧ A",
                "nth_rw 2 [← h] at x\nassumption",
            ),
            (
                "(A B C : Prop) (h : A ↔ B) (k : B ↔ C) : (A ∧ A) ↔ (A ∧ C)",
                "nth_rw 2 [h]\nnth_rw 1 [k]",
            ),
        ] {
            let result = check_tactic_proof(statement, script);
            assert!(result.verified, "{script}: {result:?}");
            assert!(!result.proof.unwrap().term.contains("sorry"));
        }
        for invalid in ["nth_rw [h]", "nth_rw n [h]", "nth_rw 0 [h]", "nth_rw 3 [h]"] {
            let result = check_tactic_proof("(A B : Prop) (h : A ↔ B) : A ↔ B", invalid);
            assert!(!result.verified && result.proof.is_none(), "{invalid}");
            assert!(!result.diagnostics.is_empty(), "{invalid}");
        }
    }

    #[test]
    fn failed_rewrite_chain_exposes_only_its_intermediate_state() {
        let result = check_tactic_proof(
            "(A B C D : Prop) (h : C ↔ D) (k : A ↔ D) : B ↔ C",
            "rw [h, k]",
        );
        assert!(!result.verified && result.proof.is_none());
        assert!(result.steps[0].error.is_some());
        assert_eq!(result.steps[0].goals[0].target, "B ↔ D", "{result:?}");
    }

    #[test]
    fn empty_script_and_nested_blocks_expose_their_real_goal_boundaries() {
        let statement = "(A B : Prop) (f : A → B) : A → B";
        let start = check_tactic_proof(statement, "");
        assert_eq!(start.initial.len(), 1, "{start:?}");
        assert_eq!(start.initial[0].target, "A → B");
        assert_eq!(start.initial[0].hyps[0].names, ["A", "B"]);
        assert!(start.locations[0].outer);
        assert_eq!(start.locations[0].character, 0);
        let sorry = check_tactic_proof(statement, "intro x\nsorry");
        assert!(sorry
            .locations
            .iter()
            .all(|l| (l.line, l.character) == (1, 0)));
        let s = "intro x\nhave y : B := by\n  apply f\n  assumption";
        let partial = check_tactic_proof(statement, s);
        assert_eq!(
            partial.steps.iter().map(|s| s.outer).collect::<Vec<_>>(),
            [true, true, false, false],
            "{partial:?}"
        );
        assert_eq!(partial.steps[1].goals[0].hyps.last().unwrap().names, ["y"]);
        assert_eq!(partial.locations.len(), 1);
        assert!(partial.locations[0].outer);
        let bad = check_tactic_proof(statement, "intro z\nexact z");
        let loc = &bad.locations[0];
        assert!(!loc.outer);
        assert_eq!((loc.line, loc.character), (1, 0), "{bad:?}");
        let nested = check_tactic_proof(statement, "intro x\nhave y : B := by");
        assert_eq!(nested.locations.iter().filter(|l| l.outer).count(), 1);
        assert_eq!(nested.locations.iter().filter(|l| !l.outer).count(), 1);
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

    #[test]
    fn constructive_decisions_and_classical_tautologies_have_certificates() {
        for statement in [
            ": True",
            ": ¬False",
            ": 42 = 42",
            ": (¬True ∨ True) ∧ (False ↔ ¬True)",
            ": False → False",
        ] {
            let result = check_tactic_proof(statement, "decide");
            assert!(result.verified, "{statement}: {result:?}");
            assert!(result.proof.unwrap().axioms.is_empty());
        }
        for statement in [
            "(A B C : Prop) : ¬((¬B ∨ ¬ C) ∨ (A → B)) → (¬A ∨ B) ∧ ¬ (B ∧ C)",
            "(A B : Prop) (h : A ∨ B) (k : ¬A) : B",
            "(A B : Prop) : (A → B) ↔ ¬ A ∨ B",
            "(A B : Prop) : ¬(A ↔ B) ↔ (A ↔ ¬B)",
            "(A : Prop) : A ∨ ¬A",
            "(A B C : Prop) : ¬ (A ∧ (B ∧ C)) ↔ (¬ A ∨ ¬ B ∨ ¬ C)",
        ] {
            let result = check_tactic_proof(statement, "tauto");
            assert!(result.verified, "{statement}: {result:?}");
            assert!(!result.proof.unwrap().term.contains("sorry"));
        }
        let mixed = check_tactic_proof(
            "(A : Prop) : A → (True ∧ A)",
            "intro a\nconstructor\ndecide\ntauto",
        );
        assert!(mixed.verified, "{mixed:?}");
    }

    #[test]
    fn decisions_fail_closed_on_false_unsupported_or_oversized_goals() {
        for (statement, body) in [
            (": False", "decide"),
            (": 3 = 4", "decide"),
            ("(n : Nat) : n = n", "decide"),
            (": False", "tauto"),
            (": True", "decide x"),
            (": True", "tauto x"),
            ("(A : Prop) : A ∨ ¬A", "decide"),
            ("(A : Prop) (h : A) : A", "decide"),
            ("(A B : Prop) : A → B", "tauto"),
            ("(A B : Prop) (h : A ∨ B) : A", "tauto"),
            ("(A B : Prop) : (A → B) ↔ (B → A)", "tauto"),
            (
                "(A B C D E F G H I : Prop) : (A ∧ B ∧ C ∧ D ∧ E ∧ F ∧ G ∧ H ∧ I) → A",
                "tauto",
            ),
        ] {
            let result = check_tactic_proof(statement, body);
            assert!(
                !result.verified && result.proof.is_none() && !result.diagnostics.is_empty(),
                "{statement} {body}: {result:?}"
            );
        }
    }
}
