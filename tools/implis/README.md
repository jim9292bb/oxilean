# Proof-producing tactics for Robo Logo and Implis

This fork of OxiLean 0.1.7 reconstructs kernel terms for a subset of Lean tactics.
The regression set includes **28 primary reference proofs** in
[Robo Logo](https://github.com/hhu-adam/Robo/tree/5e0a13ebf20bab4f1322964bcb28d731bae6d1f4/Game/Levels/Logo)
and [Implis](https://github.com/hhu-adam/Robo/tree/5e0a13ebf20bab4f1322964bcb28d731bae6d1f4/Game/Levels/Implis).
Each test starts in a fresh environment. The engine has no level-specific code.

## Quick check

Run from the OxiLean checkout with Rust and Cargo installed.

```sh
cargo test -p oxilean-elab --test tactic_proofs --test implis
cargo test -p oxilean-wasm proof::tests
```

The tests compare the terms with recording on and off, recheck them without the
new theorem in the environment, inspect transitive axiom dependencies, match
the executed tactics against the reference scripts and check the recorded
`OnlyTactic` and `DisabledTactic` lists. Replacing any final step with
`sorry` must fail. Additional tests cover incorrect proofs and other statements.

## Logo coverage and limits

The default CLI arguments below select Implis. To check Logo too, run these
commands from the repository root. The Node step uses the web package built in
the browser section below. Only the final two commands require a Robo checkout.

```sh
python3 tools/implis/replay.py --world logo
node tools/implis/check-wasm.mjs target/implis/web target/logo/proofs.json logo
python3 tools/implis/extract.py "$ROBO" --world logo | cmp - crates/oxilean-elab/tests/fixtures/logo/cases.json
ROOT="$PWD"
(cd "$ROBO" && lake env python3 "$ROOT/tools/implis/replay.py" --world logo --reference)
```

- `tauto` builds propositional certificates using the checked excluded-middle
  proof, implications, and the introduction and elimination rules of the
  connectives. Search is bounded by formula size, recursion depth, total
  visits, eight distinct atoms per branch and proof size. This is the only
  Logo reference proof using `Classical.choice` and `propext` in the fork.
- `decide` handles closed propositional combinations of truth and falsity
  and reflexive equalities of natural number literals. It does not implement
  general Lean typeclass search. A false or undecided goal yields no certificate.
- The proof environment supports `ℕ` and natural number comparisons via checked
  `Nat.le` and `Nat.lt` declarations. Internal flipped relations are expanded and
  typechecked before export. No arithmetic solver is assumed.
- `contradiction` can use reflexivity against a negated equality.
  `obtain` and `rcases` reconstruct nested eliminations on named locals.
  The default trace oracle remains a check against the Lean prelude.
  The additional Mathlib syntax `nth_rw` runs in proof-building mode.

## Independent Lean check

Python 3.10+ and a standalone `lean` binary on PATH are sufficient for the
replay below. The pinned game uses Lean 4.36.0. Pass `--lean /path/to/lean`
to select a binary.

```sh
python3 tools/implis/replay.py
cargo run -p oxilean-cli --bin oxilean -- check --tactic-proofs target/implis/tactics.lean
lean target/implis/Standalone.lean
```

The script runs the [proof dumper](../../crates/oxilean-elab/examples/proof_dump.rs)
on the tactics. It writes the actual expressions to `target/implis/proofs.json`.
`Standalone.lean` checks their printed values, uses `rfl` to compare each printed
type with the proposition extracted from Robo, and prints the axioms. The only
renames are the three classical helper constants, to check the fork's own
proofs in Lean. The file contains no reference proofs or Mathlib dependencies.

| Levels | Reference operations | Axioms in the replayed OxiLean proofs |
| --- | --- | --- |
| 1–5 | `intro`, `constructor`, `assumption`, `revert`, `apply`, `apply … at`, nested `have` | None |
| 6–7 | `constructor`, `symm` on equivalences | None |
| 8 | Forward and backward `rw` with equivalences | `propext` |
| 9–11 | `trans`, `symm`, `apply h.mp at`, `obtain` | None |
| 12–14 | `by_cases`, `left`, `right`, `rw [not_not]`, `obtain`, `contradiction` | `propext`, `Classical.choice` |

To independently extract the fixtures, set `ROBO` to a clean checkout at
`5e0a13ebf20bab4f1322964bcb28d731bae6d1f4`. To additionally run the original
tactics in Lean, use the Mathlib and Batteries versions in Robo's manifest
and build the two Robo tactic modules. The optional step below assumes that
Robo's dependencies are installed.

```sh
python3 tools/implis/extract.py "$ROBO" > target/implis/reextracted.json
cmp target/implis/reextracted.json crates/oxilean-elab/tests/fixtures/implis/cases.json
ROOT="$PWD"
(
  cd "$ROBO"
  lake build Game.Metadata.Tactic.ByCases Game.Metadata.Tactic.Constructor Mathlib.Tactic.ApplyAt Batteries.Tactic.Trans
  lake env python3 "$ROOT/tools/implis/replay.py" --reference
)
```

`WithReferences.lean` declares the original proofs **after** the reconstructed
ones and compares their types using `Lean.Meta.isDefEq`. Robo sets
`tactic.hygienic` to false, making the named `by_cases` hypotheses accessible.
Lean's library implementation of classical reasoning additionally uses
`Quot.sound`. Both runs check the exact expected axiom sets.

## Browser and Node.js

Build the fork locally. The generated JS exposes `checkTacticProof` separately
from `checkSource`, whose success flag describes parsing. Use a wasm-bindgen
CLI version matching the resolved crate in your Cargo.lock.

```sh
rustup target add wasm32-unknown-unknown
cargo build -p oxilean-wasm --features wasm --target wasm32-unknown-unknown
wasm-bindgen --target web --out-dir target/implis/web target/wasm32-unknown-unknown/debug/oxilean_wasm.wasm
node tools/implis/check-wasm.mjs target/implis/web target/implis/proofs.json
```

The Node.js check compares all 14 WebAssembly outputs to the native exports,
including the types, proof terms and axiom lists. It also checks 34 negative cases.

```js
import init, { checkTacticProof } from "./web/oxilean_wasm.js";
await init();
const result = checkTacticProof(
  "(A B : Prop) (h : A) (f : A → B) : B",
  "apply f at h\nassumption",
);
if (result.verified) console.log(result.proof.term, result.proof.axioms);
else console.log(result.diagnostics);
console.log(result.steps);
```

Keep the statement in the host application. Pass only the body following
`by` as player input. The checker elaborates the signature on a disposable
copy, requires one checked theorem, and checks its stored value against the
requested proposition in an environment containing neither the signature nor
the submitted theorem. It rejects admissions, open variables, diagnostics,
unverified dependencies and axioms outside Lean's standard three. The host
owns game rules. Use a dedicated Web Worker with a timeout for untrusted input.

## Implementation and limits

- Rust callers use `frontend::proof_environment()?`, set
  `FrontendOptions::build_tactic_proofs = true` and leave kernel checking on.
  `frontend::export_proof` prints checked, closed propositions with concrete
  universe levels. The default frontend keeps the upstream behavior.
- A branch-local [proof plan](../../crates/oxilean-elab/src/tactic/trace/proof.rs)
  reconstructs a parent from its children by goal ID. Backtracking restores the
  plan. The checker resolves all obligations and checks the original target
  before the ordinary declaration check. Unsupported reconstructions fail
  closed. The limit is 256 recorded links per block.
- The [classical prelude](../../crates/oxilean-elab/src/frontend/prelude_core/classical.rs)
  adds a checked `PSum` family and derives `Classical.em` and
  `Classical.not_not`, its unqualified alias and `imp_iff_or_not`. It adds no
  axioms. The exporter inlines the proof of the Mathlib lemma
  `imp_iff_or_not` and rechecks the result so Lean core can replay it.
- This covers the pinned main paths. The fixture extractor strips game
  commands, hints and alternate teaching branches. There is no GameServer
  interpreter or general Mathlib import support. In particular, forward
  application consumes the first matching explicit domain without extra
  unification goals, `revert` handles one local with no dependent hypotheses,
  `symm` and `trans` handle equality and iff, and `contradiction` uses False
  or a directly contradictory pair, including reflexive equalities. Other valid Lean scripts may be unsupported.

### Structured output for a web game

`checkTacticProof` also returns `initial` even when the submitted script is
empty. Each step includes grouped hypotheses with an `isAssumption` flag computed from the local
type, case tags and targets in
`goals`. Select steps with `outer` for the player's top-level transcript and
inspect **all** steps for tactic restrictions, including nested ones. Step
lines are one-based. Each frontend diagnostic has a matching entry in
`locations` with zero-based UTF-16 line and character, relative to the
submitted script. Its `outer` flag identifies diagnostics of the enclosing
`by` block. Unfinished goals in a subproof are separate diagnostics.
An export failure after elaboration can lack a location. Only `verified`
certifies a proof. The game may impose additional rules.

Symmetry is supported both at the target and at a single independent
hypothesis, e.g. `symm at h` when `h : A ↔ B`.

`nth_rw 2 [h]` rewrites the second matching occurrence. Multiple indices
and reverse rules also work, e.g. `nth_rw 1 3 [← h]`. Each rule starts
counting at one. Skipping a match leaves unification variables open for
the selected matches. As for `rw`, a successful proof uses a transport
motive checked by the kernel.

For a failing rewrite chain such as `rw [h₁, h₃]`, the editor receives the
intermediate state reached before the failing rule. It can show the
diagnostic and retry from the previous successful command. A partial
rewrite never supplies a certificate.
