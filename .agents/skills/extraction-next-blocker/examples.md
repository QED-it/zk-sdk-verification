# Examples

## Gold standard: equivalent pre-extraction patch

Already in the tree. Copy this shape; do not invent a looser one.

**Blocker.** Charon emits mismatched `Iterator` trait clauses when
`.cloned()` is reachable. Aeneas then dies on the LLBC and the range-proof
target emits no Lean.

**Diagnosis.** Refactorable Rust shape (treatment 3). Not a curve
external. Not a hand-written verifier.

**Rewrite.** Seven `.cloned()` calls on `Copy` scalar/point iterators
become `.map(|x| *x)`.

```diff
-            bp_gens.G(nm).cloned().collect(),
-            bp_gens.H(nm).cloned().collect(),
+            bp_gens.G(nm).map(|x| *x).collect(),
+            bp_gens.H(nm).map(|x| *x).collect(),
```

**Records.**

- Patch: `patches/extraction/pre/zksdk/range-proof-cloned.patch`
- Manifest: `PRE-RANGE-CLONED-001`, `scope = "zksdk"`,
  `targets = ["ZksdkRangeProof"]`, `repo = "zk-elgamal-proof"`
- Gap: `GAP-CHARON-CLONED`, `mechanism = "pre-extraction-patch"`,
  `artifact` points at that patch
- Upstream writeup: `docs/issues/charon-cloned-mismatched-trait-clause.md`

**Claim.** `.map(|x| *x)` is extensionally equal to `.cloned()` for the
`Copy` element types used here. Not a deviation.

**Evidence.** `DIFF-PATCH-RANGE-001`: pristine vs patched Rust oracles.
CI builds both oracles and runs `differential/run.py --patched`.

**Why this is the template.** The change is local, the claim is one
sentence, the pinned checkout is untouched, and a mismatch would fail CI
instead of disappearing into an axiom.

## Hypothetical: post-extraction hand model

**Blocker.** After shared scope fixes, Aeneas still skips
`verification_scalars` (`GAP-EARLY-RETURN-LOOPS`). The emitted Lean is
`sorry` or a dropped body. Early returns inside the loop are the cause.

**Diagnosis.** Required body still cannot be translated (treatment 5).
A pre-extraction rewrite to first-error accumulation is the first thing
to try (treatment 3). Only if that fails do you write Lean by hand.

**If you write the Lean.** Match Rust's first-error behavior and the
successful scalar sequence. Record a post-extraction patch (or a
hand-written dest file that extraction will not overwrite). Name a
refinement obligation back to the pinned Rust function.

**Evidence that counts.**

- `model.range_verification_scalars` (name is illustrative) in
  `differential/protocol.md`
- Rust oracle implements the same op
- `Differential/Main.lean` calls the Lean definition; it does not call
  `CT_BOUNDARY_ORACLE` for this op
- JSONL cases: success path, first error among several, empty/invalid
  inputs
- `boundary.*` agreement is not this evidence

**How to talk about it.** Hand model, not "clean" (state 3) and not
"differentially tested" (state 6) until those exit signals are actually
met. If the Lean function is simpler than the Rust, that is a
`SEMANTIC DEVIATION` and a stop, not a quiet success.

## What EX-01 looks like when this skill is doing the right thing

**Blocker.** Narrow `SolanaZkSdk` is clean for types; `Funs.lean` is
empty.

**Diagnosis.** Unrelated / unselected code (treatment 1). Current
`start_from` is only `PedersenCommitment` and `PedersenOpening`.

**Treatment.** Add the smallest commitment entry point to `start_from`
in `verification/scopes/zksdk-pedersen.toml` without pulling Debug,
serde, `from_bytes`, or `H`.

**Success.** `Funs.lean` contains that entry point. The run names the
next single blocker (likely `H` / curve externals). Write the session
report and ask whether to open a PR. Do not solve EX-02 or EX-03 in the
same session. If the user says yes, the PR body follows
[pr-template.md](pr-template.md).
