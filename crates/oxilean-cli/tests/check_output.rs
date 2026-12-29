//! `oxilean check`: every diagnostic once, as Lean's command line prints it
//! (`file:line:col: error: …`, the line from 1 and the column from 0; an information is its
//! text only), and a `#`-command never makes the check fail (R3-m2, S1-15).

use std::path::PathBuf;
use std::process::Command;

/// Writes `source` to a fresh file below the temporary directory and runs `oxilean check` on it:
/// whether it succeeded, its standard output, and the path it printed.
fn check(stem: &str, source: &str) -> (bool, String, String) {
    check_with_flags(stem, source, &[])
}

fn check_with_flags(stem: &str, source: &str, flags: &[&str]) -> (bool, String, String) {
    let dir: PathBuf = std::env::temp_dir().join(format!(
        "oxilean_check_output_{}_{stem}",
        std::process::id()
    ));
    std::fs::create_dir_all(&dir).expect("temporary directory");
    let path = dir.join(format!("{stem}.lean"));
    std::fs::write(&path, source).expect("write the input");
    let out = Command::new(env!("CARGO_BIN_EXE_oxilean"))
        .arg("check")
        .args(flags)
        .arg(&path)
        .output()
        .expect("failed to run oxilean binary");
    let _ = std::fs::remove_dir_all(&dir);
    (
        out.status.success(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        path.display().to_string(),
    )
}

#[test]
fn valid_declarations_with_hash_commands_check() {
    let (ok, stdout, path) = check(
        "valid_hash",
        "def two : Nat := Nat.succ (Nat.succ Nat.zero)\n\n\
         theorem two_eq : two = two := rfl\n\n\
         #check two\n\n#check two_eq\n\n#eval two\n\n\
         #check fun (n : Nat) => Nat.succ n\n\n#print two\n\n#reduce two\n",
    );
    assert!(ok, "{stdout}");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines,
        vec![
            "two : Nat",
            "two_eq : two = two",
            "OxiLean does not run `#eval` yet (Lean evaluates the term and prints its value here)",
            "fun n => n.succ : Nat → Nat",
            "OxiLean does not run `#print` yet (Lean prints the declaration here)",
            "OxiLean does not run `#reduce` yet (Lean prints the reduced term here)",
            "✓ File checked successfully",
        ],
        "{path}"
    );
}

#[test]
fn every_error_is_printed_once_where_lean_puts_it() {
    let (ok, stdout, path) = check(
        "errors",
        "theorem un1 (p : Prop) (hp : p) : p := hpp\n\n\
         theorem fine (p : Prop) (hp : p) : p := hp\n\n\
         theorem un2 (n : Nat) : n = n := Nat.le_refl_typo n\n\n\
         #check nope_name\n",
    );
    assert!(!ok, "{stdout}");
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(
        lines,
        vec![
            format!("{path}:1:39: error: Unknown identifier `hpp`"),
            format!("{path}:5:33: error: Unknown constant `Nat.le_refl_typo`"),
            format!("{path}:7:7: error: Unknown identifier `nope_name`"),
        ],
    );
}

#[test]
fn a_warning_is_printed_with_its_place_and_does_not_fail() {
    let (ok, stdout, path) = check("sorry", "theorem s (p : Prop) : p := sorry\n\n#check s\n");
    assert!(ok, "{stdout}");
    assert_eq!(
        stdout.lines().collect::<Vec<_>>(),
        vec![
            format!("{path}:1:8: warning: declaration uses `sorry`"),
            "s (p : Prop) : p".to_string(),
            "✓ File checked successfully".to_string(),
        ]
    );
}

#[test]
fn tactic_proof_mode_checks_scripts_and_rejects_admissions() {
    let proof =
        "theorem em (P : Prop) : ¬P ∨ P := by by_cases h : P; right; exact h; left; exact h";
    let flags = &["--tactic-proofs"];
    let (ok, stdout, _) = check_with_flags("checked_tactics", proof, flags);
    assert!(ok, "{stdout}");
    assert!(!check("no_tactic_terms", proof).0);
    for (stem, input) in [
        ("sorry", "theorem trial : False := by sorry"),
        ("unsolved", "theorem trial (P : Prop) : P → P := by intro p"),
        (
            "incorrect",
            "theorem trial (P Q : Prop) (h : P) : Q := by exact h",
        ),
    ] {
        let (ok, stdout, _) = check_with_flags(stem, input, flags);
        assert!(
            !ok && !stdout.contains("checked successfully"),
            "{input} {stdout}"
        );
    }
}
