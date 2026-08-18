# Treatments

Pick exactly one row. Apply the cheapest matching treatment. Required evidence
is the gate; do not mark the blocker removed without it.

The roadmap treatment table is the authority. This file adds recognition
signals and the commands to run.

## 1. Unrelated code is reachable

**Recognize.** Debug, serde, `from_bytes`, owner/file/signer APIs, `OsRng`,
proof construction, or the `H` `LazyLock` closure appear in the log or LLBC,
and they are not the theorem-bearing entry point.

**Treatment.** Narrow `start_from` or exclude a demonstrably unreachable item.
Prefer exact function/type names over a whole module. Inherent-impl patterns
(`{impl for T}`) are unparseable; `--start-from` comma-splits, so `<_, _>`
belongs on `--exclude` only.

**Evidence.** A reachability note that names the theorem-bearing items and why
the excluded code cannot be reached from them. Re-extract; those symbols are
absent from the new log/LLBC.

**Do not.** Patch Rust to delete those APIs. Do not `--exclude` a body that a
transparent required function still references (Aeneas can crash).

**EX-01 default.** Current `zksdk-pedersen` starts from the two types only, so
`Funs.lean` is empty. First experiment: add the commitment operation to
`start_from` without pulling formatting, serde, or `H`. That is
`GAP-PEDERSEN-SCOPE-OVERREACH` / `GAP-PEDERSEN-H`, not a Rust patch.

## 2. Ordinary safe Rust crashes Aeneas

**Recognize.** Uncaught OCaml exception (`Invalid_argument`, `Failure`,
`ty_regions`, `Can't get the list of fields`, type/abstraction internals)
on code that looks like ordinary safe Rust. A 20-line crate still crashes.

**Treatment.** Minimize. Prefer an upstream Aeneas fix plus a writeup under
`docs/issues/`. A local rewrite is allowed only after the crash has one
understood cause and a smaller in-tree change is the workaround.

**Evidence.** Minimized reproducer. Clean translation of that repro on the
pinned toolchain, or a reviewed pre-extraction workaround with a semantic
claim.

**Do not.** Add an axiom, `sorry`, or a per-target external to skip the crash.

## 3. Refactorable Rust shape outside the supported subset

**Recognize.** Arrow/closure, `.cloned()`, early return inside a loop,
discriminant read, or a similar local construct. A named function or explicit
`match` would express the same behavior.

**Treatment.** Pre-extraction patch in the derived tree. Write the unified
diff against the pinned checkout; let `extract.py` / `build_oracle.py` apply
it. See [patch-schema.md](patch-schema.md) and [examples.md](examples.md).

Allowed rewrites are local and boring: `.cloned()` -> `.map(|x| *x)` for
`Copy` elements, closure -> named function with the same captures, early
return -> first-error accumulation. If the claim needs more than one
sentence, the patch is too big.

**Evidence.** `semantic_claim` plus pristine vs patched Rust oracles on the
affected symbols:

```sh
python3 differential/build_oracle.py \
  --source vendor/zk-elgamal-proof \
  --out differential/bin/rust-oracle-pristine

python3 differential/build_oracle.py \
  --source vendor/zk-elgamal-proof \
  --scope <scope> --target <target> \
  --out differential/bin/rust-oracle-patched

python3 differential/run.py \
  --rust differential/bin/rust-oracle-pristine \
  --patched differential/bin/rust-oracle-patched
```

Add cases that exercise the rewritten symbols if the current corpus does not.

**Do not.** `git apply` into `vendor/`. Do not hide a pristine/patched
mismatch by editing the controller.

## 4. Genuine curve/transcript boundary

**Recognize.** The hole is `curve25519_dalek::*`, `merlin::*`, `sha3::*`,
`H`, or another item already classified as an axiomatized interface.

**Treatment.** Bind it through `TypesExternal.lean` / a future
`FunsExternal.lean` to `CtVerification.Spec.Curve` (or the future
transcript spec). Classify the gap. Do not grow this surface with verifier
logic. When writing the Lean binding, follow `../lean-proof/SKILL.md`.
Extraction rules still win: no `sorry` or `native_decide` on the required
body.

**Evidence.** Reviewed contract in `gaps.toml` plus independent vectors
(`boundary.*` is acceptable here; that is what the boundary harness is for).

**Do not.** Hand-write group law or sponge behavior inside the extracted
module as if it were translated Rust.

## 5. Required body still cannot be translated

**Recognize.** After a real minimization, Aeneas still drops the
theorem-bearing body, emits `sorry`, or produces no usable definition.

**Treatment.** Hand model with a named refinement obligation. Write Lean
that matches the pinned Rust behavior, record it as a post-extraction patch
or a dest-local hand-written file that `extract.py` will not overwrite, and
add `model.*` cases. Follow `../lean-proof/SKILL.md` for the Lean edit.
`lean-proof`'s `by sorry` rule does not apply to the required entry point.

This is not a "small translation fix." Say hand model in the gap, the
roadmap, and the session report.

**Evidence.** Rust vs extracted Lean on positive, negative, boundary, and
error cases. The Lean handler must call `SolanaZkSdk.Funs` (or the target
`dest`) directly and must not delegate that function to Rust.

When adding `model.*`:

1. Document the op in `differential/protocol.md`.
2. Implement it in the Rust oracle.
3. Implement it in `Differential/Main.lean` by calling generated Lean.
4. Keep the existing refusal for unknown / non-model / non-boundary ops.
5. Add JSONL cases. Do not cite `boundary.*` agreement as this evidence.

**Do not.** Invent a simpler function than the Rust. Do not implement
`model.*` by calling `CT_BOUNDARY_ORACLE`.

## 6. Standard-library operation is external

**Recognize.** `axiom core.`, `axiom alloc.`, iterator/slice/option models
in the generated externals, after scope narrowing.

**Treatment.** Reuse or extend an Aeneas library model. One reusable model,
not an ad hoc per-target axiom.

**Evidence.** Tests of that reusable model. Gap stays open until the
library model is reviewed.

**Do not.** Close `GAP-RUST-LIBRARY-MODELS` with a one-off axiom on a
single verifier.

## 7. Something extracted, but the Lean is wrong

**Recognize.** Aeneas wrote a body (or a near-body) whose control flow,
error order, or values do not match Rust.

**Treatment.** Post-extraction patch aimed at Rust equivalence. Same
manifest schema with `stage = "post-extraction"`; omit `repo`; `targets`
selects the generated module directory. `extract.py` applies these only
after a successful Aeneas run. Follow `../lean-proof/SKILL.md` for the Lean
edit. Extraction rules still win: no `sorry` or `native_decide` on the
required body.

If you are writing the function from scratch because the body was dropped,
that is treatment 5, not this row.

**Evidence.** `model.*` cases as in treatment 5. A compiling post-patch
without those cases is not done.

**Do not.** Edit committed dest files as a one-off that extraction will
clobber. Land the change as a reviewed post-extraction patch.

## Opaque plain-data ADT construction

If Aeneas dies constructing an opaque `Option` / `Result` / similar
plain-data ADT, prefer a scope `include` (see `ZksdkRangeProof` and
`GAP-OPAQUE-ADT-CONSTRUCTION`) over a source rewrite. That is a scope
decision, recorded in the scope file and the gap ledger, not a patch.
