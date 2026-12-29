//! Proof-producing tactics are strictly opt-in. Inspect stored terms, not only the goal view.
use oxilean_elab::frontend::{
    elaborate_source, environment, DeclStatus, EnvSetup, FrontendOptions,
};
use oxilean_kernel::{Name, TypeChecker};

fn check(source: &str, trace: bool, enable: bool, expected: bool) {
    let (mut env, failures) = environment(EnvSetup::Prelude);
    assert!(failures.is_empty());
    let mut opts = FrontendOptions::default();
    opts.build_tactic_proofs = enable;
    opts.trace_tactics = trace;
    opts.info_tree = trace;
    opts.timing = false;
    let file = elaborate_source(source, &mut env, &opts);
    assert_eq!(file.decls.len(), 1, "{source}");
    let decl = &file.decls[0];
    assert_eq!(
        decl.status == DeclStatus::Checked,
        expected,
        "trace={trace} enable={enable} status={:?} {source}",
        decl.status
    );
    if expected {
        assert!(file.diagnostics.is_empty(), "{source}");
        assert!(decl.admitted.is_empty());
        assert!(decl.unverified_deps.is_empty());
        let constant = env.find(decl.kernel_name.as_ref().unwrap()).unwrap();
        let term = constant.value().unwrap();
        assert!(term.is_closed() && term.free_vars().is_empty());
        assert!(!term.constants().contains(&Name::str("sorryAx")));
        let mut checker = TypeChecker::new(&env);
        let actual = checker.infer_type(term).unwrap();
        assert!(checker.is_def_eq(&actual, constant.ty()), "{source}");
    }
}

fn roundtrip(sources: &[&str]) {
    for &src in sources {
        for trace in [false, true] {
            check(src, trace, false, false);
            check(src, trace, true, true);
        }
    }
}

#[test]
fn default_remains_admitted_and_no_session_state_leaks() {
    assert!(!FrontendOptions::default().build_tactic_proofs);
    let source = "theorem trial (P : Prop) : P → P := by intro h; exact h";
    check(source, true, true, true);
    check(source, true, false, false);
    check(source, false, true, true);
    check(source, false, false, false);
}

#[test]
fn binders_and_shadowing() {
    roundtrip(&[
        "theorem trial (P Q : Prop) (h : P) : Q → P := by intro h; assumption",
        "theorem trial (P Q : Prop) : P → Q → Q := by intros p q; exact q",
        "theorem trial : ∀ n : Nat, n = n := by intro n; rfl",
        "theorem trial (P : Prop) : P → ¬¬P := by intro p hn; exact hn p",
    ]);
}

#[test]
fn connect_children_by_identity_and_close_under_binders() {
    roundtrip(&[
        "theorem trial (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by\n  constructor\n  case right => exact q\n  case left => exact p",
        "theorem trial (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by refine And.intro ?_ ?_; exact p; exact q",
        "theorem trial (P Q R : Prop) (f : P → Q → R) (p : P) (q : Q) : R := by apply f; exact p; exact q",
        "theorem trial (P Q : Prop) (q : Q) : P ∨ Q := by right; assumption",
        "theorem trial (P : Prop) : P → P ∧ P := by intro p; constructor <;> assumption",
        "theorem trial : ∃ n : Nat, n = n := by exists 0",
    ]);
}

#[test]
fn rollback_and_nested_blocks() {
    roundtrip(&[
        "theorem trial (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by\n  try (constructor; exact p; exact p)\n  exact And.intro p q",
        "theorem trial (P Q : Prop) (p : P) (q : Q) : P ∧ Q := by\n  first | (constructor; exact p; exact p) | exact And.intro p q",
        "theorem trial (P Q : Prop) (p : P) (f : P → Q) : Q := by\n  have h : Q := by\n    apply f\n    exact p\n  exact h",
        "theorem trial (P : Prop) : P → P := by intro p; exact (by exact p)",
    ]);
}

#[test]
fn goal_equality_transport() {
    roundtrip(&[
        "theorem trial (x y z : Nat) (h : x = y) (g : z = y) : x = z := by rw [h, ← g]",
        "theorem trial (x y : Nat) (h : x = y) : y = x := by rewrite [h]; rfl",
        "theorem trial (x y : Nat) (h : x = y) : ∀ k : Nat, x = y := by rw [h]; intro k; rfl",
        "theorem trial (x y : Nat) (P : Nat → Prop) (h : x = y) (py : P y) : P x := by rw [h]; exact py",
    ]);
}

#[test]
fn recursor_minors_follow_constructor_order() {
    roundtrip(&[
        "theorem trial (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by\n  cases h with\n  | inr q => left; exact q\n  | inl p => right; exact p",
        "theorem trial (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by\n  cases h\n  · right; assumption\n  · left; assumption",
        "theorem trial (P Q : Prop) (h : P ∧ Q) : Q ∧ P := by\n  cases h with\n  | intro p q => constructor; exact q; exact p",
        "theorem trial (b : Bool) : b = b := by\n  cases b <;> rfl",
        "theorem trial (P : Nat → Prop) (h : ∃ n : Nat, P n) : ∃ n : Nat, P n := by\n  cases h with\n  | intro x hx => exists x",
        "theorem trial (P : Prop) (h : False) : P := by cases h",
        "theorem trial (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by\n  rcases h with p | q\n  · right; exact p\n  · left; exact q",
        "theorem trial (P Q : Prop) (h : P ↔ Q) : Q → P := by\n  obtain ⟨f, g⟩ := h\n  exact g",
    ]);
}

#[test]
fn induction_uses_the_actual_inductive_hypothesis() {
    roundtrip(&[
        "theorem trial (n : Nat) : n = n := by\n  induction n with\n  | zero => rfl\n  | succ k ih => rfl",
        "theorem trial (P : Nat → Prop) (hz : P Nat.zero)\n    (hs : ∀ k : Nat, P k → P (Nat.succ k)) (n : Nat) : P n := by\n  induction n with\n  | succ k ih => exact hs k ih\n  | zero => exact hz",
        "theorem trial (P : Nat → Prop) (hz : P Nat.zero)\n    (hs : ∀ k : Nat, P k → P (Nat.succ k)) (n : Nat) : P n := by\n  induction n with\n  | zero => exact hz\n  | succ k ih => exact hs k ih",
        "theorem trial (P : Nat → Prop) (hz : P Nat.zero)\n    (hs : ∀ k : Nat, P k → P (Nat.succ k)) (n : Nat) : P n := by\n  induction n\n  · exact hz\n  · apply hs\n    assumption",
        "theorem trial (n : Nat) : n = n := by\n  have e : n = n := by\n    induction n with\n    | zero => rfl\n    | succ k ih => rfl\n  exact e",
        "theorem trial (P : Nat → Prop) (hz : P Nat.zero)\n    (hs : ∀ k : Nat, P k → P (Nat.succ k)) : ∀ n : Nat, P n := by\n  intro n\n  induction n with\n  | zero => exact hz\n  | succ k ih => apply hs; exact ih",
    ]);
}

#[test]
fn single_hypothesis_and_iff_transport() {
    roundtrip(&[
        "theorem trial (x y : Nat) (h : x = y) (P : Nat → Prop) (px : P x) : P y := by rw [h] at px; exact px",
        "theorem trial (x y z : Nat) (h : x = y) (g : y = z) (P : Nat → Prop) (px : P x) : P z := by rw [h, g] at px; exact px",
        "theorem trial (x y : Nat) (h : x = y) (P : Nat → Prop) (py : P y) : P x := by rw [← h] at py; assumption",
        "theorem trial (P Q : Prop) (h : P ↔ Q) (q : Q) : P := by rw [h]; exact q",
        "theorem trial (P Q : Prop) (h : P ↔ Q) (p : P) : Q := by rw [h] at p; exact p",
    ]);
}

#[test]
fn no_promotion_for_missing_invalid_admitted_or_unsupported_steps() {
    for source in [
        "theorem trial (P Q : Prop) (p : P) : P ∧ Q := by constructor; exact p",
        "theorem trial (P Q : Prop) (p : P) : P ∧ Q := by constructor; exact p; exact p",
        "theorem trial : False := by sorry",
        "theorem trial : False := by exact sorry",
        "theorem trial : True := by\n  have h : False := by sorry\n  exact True.intro",
        "theorem trial (P : Prop) : P := by exact ?_",
        "theorem trial (P Q : Prop) (p : P) (f : P → Q) : Q := by apply f at p junk; assumption",
        "theorem trial (n : Nat) : n = n := by rfl junk",
        "theorem trial (P Q : Prop) (h : P ∨ Q) : Q ∨ P := by\n  cases h with\n  | inl p => right; exact p",
        "theorem trial (P Q : Prop) (h : P ∨ Q) : P := by\n  cases h with\n  | inl p => exact p\n  | inr q => exact q",
        "theorem trial (P Q : Prop) (h : P ∨ Q) : P := by\n  cases h with\n  | inl p => exact p\n  | inr q => sorry",
        "theorem trial (n : Nat) : n = 0 := by\n  induction n with\n  | zero => rfl\n  | succ k ih => exact ih",
        "theorem trial (n : Nat) : n = n := by\n  induction n with\n  | zero => sorry\n  | succ k ih => rfl",
        "theorem trial (n : Nat) (p : Nat → Prop) (h : p n) : p n := by\n  induction n <;> assumption",
        "theorem trial (x y : Nat) (h : x = y) (P : Nat → Prop) (px qx : P x) : P y := by rw [h] at px qx; exact px",
        "theorem trial (x y : Nat) (h : x = y) (px : x = x) : x = y := by rw [h] at px; exact px",
        "theorem trial (P : Nat → Prop) (n : Nat) (h : P n) : P n := by\n  have hx : P n := by\n    induction n <;> assumption\n  exact hx",
    ] {
        for trace in [true, false] {
            check(source, trace, true, false);
        }
    }
}

#[test]
fn kernel_check_is_required() {
    let (mut env, failures) = environment(EnvSetup::Prelude);
    assert!(failures.is_empty());
    let mut opts = FrontendOptions::default();
    opts.kernel_check = false;
    opts.build_tactic_proofs = true;
    let f = elaborate_source(
        "theorem trial : True := by exact True.intro",
        &mut env,
        &opts,
    );
    assert_eq!(f.decls.len(), 1);
    assert_ne!(f.decls[0].status, DeclStatus::Checked);
}

#[test]
fn exceeding_the_plan_limit_does_not_install_a_partial_term() {
    let before = "theorem trial : True := by\n";
    let boundary = format!(
        "{before}{}  exact True.intro",
        "  have : True := True.intro\n".repeat(256)
    );
    check(&boundary, false, true, false);
}
