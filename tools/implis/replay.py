"""Export the Logo or Implis proof terms and recheck them in an independent Lean process.

The default check requires only standalone Lean. --reference additionally needs
Robo's two tactic modules and the pinned Batteries and Mathlib on LEAN_PATH.
"""

import argparse
import json
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FIXTURES = ROOT / "crates/oxilean-elab/tests/fixtures"
HELPERS = {
    "Classical.em": "replayedEM",
    "Classical.not_not": "replayedNotNot",
    "not_not": "replayedAlias",
}
CLASSICAL = ["Classical.choice", "propext"]
REFERENCE = """import Lean
import Game.Metadata.Tactic.ByCases
import Game.Metadata.Tactic.Constructor
import Mathlib.Tactic.ApplyAt
import Batteries.Tactic.Trans

-- Match the setting in Robo's lakefile, so by_cases produces accessible names.
set_option tactic.hygienic false
set_option linter.tacticAnalysis.rwaSuggestion false
set_option linter.tacticAnalysis.introMerge false
open Classical
open Lean Elab Command Meta in
elab "#compareTypes " a:ident b:ident : command => liftTermElabM do
  let x ← getConstInfo a.getId
  let y ← getConstInfo b.getId
  unless ← isDefEq x.type y.type do throwError "different theorem types"
  logInfo m!"same type: {a.getId}"
"""


def source(cases):
    return (
        "\n\n".join(
            f"theorem robo{c['level']} {c['statement']} := by\n{c['proof']}"
            for c in cases
        )
        + "\n"
    )


def export(src):
    cmd = [
        "cargo",
        "run",
        "-p",
        "oxilean-elab",
        "--example",
        "proof_dump",
        "--",
        "--classical",
    ]
    out = subprocess.run(
        cmd, cwd=ROOT, input=src, text=True, stdout=subprocess.PIPE, check=True
    )
    return json.loads(out.stdout)


def corpus(cases, proofs, reference, world):
    # Namespace just the three helper references to prove their actual bodies,
    # instead of silently substituting Lean's library implementations of them.
    header = REFERENCE
    if world == "logo":
        header = header.replace("import Lean", "import Lean\nimport Mathlib.Tactic.Tauto")
    lines = [header] if reference else []
    if world == "logo":
        lines.append('local notation "ℕ" => Nat')
    lines.extend(
        ["set_option autoImplicit false", "set_option linter.unusedVariables false"]
    )
    expected = [*HELPERS, *(f"robo{c['level']}" for c in cases)]
    if [p["name"] for p in proofs] != expected:
        raise ValueError("expected all helper proofs and 14 level proofs, in order")
    axioms = {}
    for p in proofs:
        original = p["name"]
        name = HELPERS.get(original, "checked_" + original)
        level = None if original in HELPERS else int(original[4:])
        allowed = (
            CLASSICAL
            if level is None or (level == 1 if world == "logo" else level >= 12)
            else ["propext"]
            if world == "implis" and level == 8
            else []
        )
        if p["axioms"] != allowed:
            raise ValueError(f"unexpected dependencies for {name}")
        body = p["term"]
        for old, new in HELPERS.items():
            body = re.sub(r"@" + re.escape(old) + r"(?=[ )]|$)", "@" + new, body)
        lines.append(f"theorem {name} : {p['ty']} := {body}\n#print axioms {name}")
        axioms[name] = allowed
        if level is not None:
            header = cases[level - 1]["statement"]
            if header.startswith(":"):
                expected_type = header[1:].strip()
            else:
                binders, target = header.rsplit(" : ", 1)
                expected_type = f"∀ {binders}, {target}"
            lines.append(f"example : {p['ty']} = ({expected_type}) := rfl")
    if reference:
        # Declare the original tactic proofs last, so none can justify an export.
        lines.append(source(cases))
        for level in range(1, 15):
            lines.append(
                f"#compareTypes robo{level} checked_robo{level}\n#print axioms robo{level}"
            )
            axioms[f"robo{level}"] = sorted(
                [*CLASSICAL, "Quot.sound"]
                if (level == 1 if world == "logo" else level >= 12)
                else axioms[f"checked_robo{level}"]
            )
    return "\n\n".join(lines) + "\n", axioms


def validate(lean, file, expected, reference):
    out = subprocess.run(
        [lean, "--json", str(file)], text=True, stdout=subprocess.PIPE, check=False
    )
    messages = [json.loads(line) for line in out.stdout.splitlines()]
    for msg in messages:
        if msg["severity"] != "information":
            print(msg["severity"], msg["pos"], msg["data"])
    out.check_returncode()
    if any(msg["severity"] in ("error", "warning") for msg in messages):
        raise ValueError("unexpected Lean diagnostics")
    actual = {}
    matches = set()
    for msg in messages:
        text = msg["data"]
        m = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[(.*)\])",
            text,
        )
        if m:
            deps = m[2].split(", ") if m[2] else []
            actual[m[1]] = sorted(
                "Classical.choice" if d == "choice" else d for d in deps
            )
        if text.startswith("same type: "):
            matches.add(text.removeprefix("same type: "))
    if actual != expected:
        raise ValueError(f"Lean axiom mismatch: {actual!r} vs {expected!r}")
    if reference and matches != {f"robo{i}" for i in range(1, 15)}:
        raise ValueError(f"missing comparisons: {matches}")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--world", choices=["logo", "implis"], default="implis")
    parser.add_argument("--out", type=Path)
    parser.add_argument("--reference", action="store_true")
    args = parser.parse_args()
    if not args.out:
        args.out = ROOT / "target" / args.world
    path = FIXTURES / args.world / "cases.json"
    cases = json.loads(path.read_text(encoding="utf-8"))
    if [c["level"] for c in cases] != list(range(1, 15)):
        raise ValueError("expected 14 ordered levels")
    args.out.mkdir(parents=True, exist_ok=True)
    version = subprocess.check_output([args.lean, "--version"], text=True).strip()
    print(version, flush=True)
    src = source(cases)
    proofs = export(src)
    (args.out / "tactics.lean").write_text(src, encoding="utf-8")
    (args.out / "proofs.json").write_text(
        json.dumps(proofs, indent=2) + "\n", encoding="utf-8"
    )
    code, expected = corpus(cases, proofs, args.reference, args.world)
    file = args.out / ("WithReferences.lean" if args.reference else "Standalone.lean")
    file.write_text(code, encoding="utf-8")
    actual = validate(args.lean, file, expected, args.reference)
    result = {
        "lean": version,
        "levels": 14,
        "references": args.reference,
        "axioms": actual,
    }
    file.with_suffix(".json").write_text(
        json.dumps(result, indent=2) + "\n", encoding="utf-8"
    )
    print(f"14/14 proof terms, original propositions and axiom sets verified in {file}")
    if args.reference:
        print("14/14 original tactic proofs verified and compared by Lean.Meta.isDefEq")


if __name__ == "__main__":
    main()
