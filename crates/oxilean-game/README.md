# oxilean-game

This private workspace crate exposes the OxiLean kernel to a browser tactic
frontend. It also builds as a native Rust library. It does not need a Lean
process at run time.

## Library format and trust

Use a trusted, **build-time checked** Lean export as the source of the module.
Verify the full dependency closure with `oxilean-verify` before distributing a
slice. Keep a record of the upstream revision, full export digest and verdicts.
The loader reads the NDJSON records after any application-specific header
has been removed. Loading has the trust boundary of installing a compiled
library. In particular, ordinary opaque theorem bodies are not rechecked by
the loader. Never feed a player submission or a save file to the constructor.

* A declaration `Oxi.gN : T → T` fixes the closed goal `T` for exercise N.
  Only the type is retained.
* A declaration `Oxi.rN : P₁ → … → Pₖ → T` provides a proof transformer.
  Each premise is a closed telescope over its own local context. Rules can
  also be universally quantified lemmas, specialized by ordinary application.
* Neither kind of declaration enters the kernel environment. The only
  permitted explicit axioms are `propext`, `Classical.choice` and `Quot.sound`.
  The frontend can audit every retained rule by calling `audit` on each entry
  of `rule_ids`. Run `cargo run -p oxilean-game --release --example audit --
  /path/to/slice.ndjson` for the native version.

## Player proofs

A frontend may use the expression constructors, definitional equality,
closed-type inference and `checks` to implement its tactic language. A handle
is valid only in its originating pool. Call `freeze` once after indexing the
library, and `reset` before a fresh submission. Reset discards scratch handles
and their numeric IDs can be reused.

`apply` inlines the actual rule and arguments. The completion gate is
`certify(problem, term)`. It rejects loose variables and checks the entire
expression against the goal fixed by the library. Each kernel query has a
fuel limit. Resource limits are reported separately from failed judgements.
Successful verification produces a Lean export with one theorem named
`playerProof`. An independent Lean checker can import the original library,
decode the theorem, and check it against the original statement without
running any player tactic.

Run `cargo test -p oxilean-game` for self-contained composition, failure and
round-trip tests.
