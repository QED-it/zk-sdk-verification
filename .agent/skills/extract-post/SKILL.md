---
name: extract-post
description: >-
  Write a post-extraction Lean patch that replays the Rust call Aeneas failed
  to emit, or fill a committed FunsExternal / TypesExternal boundary. Use when
  extract-gap falls back from pre, when authoring patches/post/, or when a
  generated Lean def is sorry at an opaque merlin/dalek call. Prefers semantic
  fidelity to the Rust.
disable-model-invocation: true
---

# Post-extraction

Replay the Rust call in extracted Lean. The spec is not a source of bodies.

Invoked from [extract-gap](../extract-gap/SKILL.md) after pre is too-strong, or
standalone when the gap is already classified as Lean-side.

Commands: [commands.md](commands.md). Worked cases: [examples.md](examples.md).

If you do not yet have a classified function, follow extract-gap first. Prefer
[extract-pre](../extract-pre/SKILL.md) when the rewrite is still an in-crate
equivalent.

## Loop

1. Confirm the operational spec from the Rust (inputs, success, failure).
2. Replay the Rust call in a post-patch, or fill committed `FunsExternal` / `TypesExternal` if this symbol is the designated boundary.
3. Write `patches/post/<Scope>/<Target>/<name>.patch` - heading (`Side: post`) then the diff against the control - and re-extract `--only` to confirm it applies and the function has a body.
4. Typecheck ([commands.md](commands.md)). The function must elaborate; `#print axioms` must not list `sorryAx` and must match the heading's `Axioms:`; no diagnostic may be new against the control copy. A `sorry` count and a clean Aeneas log are not a typecheck - run this before you report.

## Evidence: typechecking is not an equivalence proof

Same bar as [extract-pre](../extract-pre/SKILL.md), and for the same reason: the
Lean body *claims* to be the Rust call, and nothing checks that claim for you.
`#print axioms` shows what the body rests on, not that it is right, and the
typecheck only shows it elaborates.

Ship, in the same patch:

1. A Rust test that pins the observable the Lean body claims to replay - for a
   transcript wrapper, the `Op` sequence: labels, bytes, order, squeeze length,
   and the error paths. It lives in the crate and runs under
   `cargo test --locked`. Be honest about what it is: a **reference vector** a
   reader diffs the Lean against, not an automatic check of the patch. That is
   the "backed by differential testing against reference vectors" leg of the
   `docs/m0.md` classification.
2. Where the patched definition is computable, a Lean `example` / `#guard`
   beside it pinning the same thing. This one *is* automatic.
3. The **mutation check**: change a label byte or drop a branch in the Lean
   body and confirm (1) or (2) catches it. Record it in the heading.

Not every post-patch gets (2): a body that bottoms out in an opaque merlin or
dalek call is not computable, so the Lean cannot check itself. Then (1) is a
reference vector checked **by eye**, and the mutation check is manual. Say that
in the heading rather than letting `Tests:` imply the suite binds the Lean.

A post-patch whose observable cannot be *stated* at all is a `hand-model`, not a
`replay`. Say so and get the user's approval.

## Too strong - refuse

Refuse if any of:

1. The body is a `Spec/` function, unless the user approved `hand-model` in this session.
2. A guard is dropped or an error is swallowed.
3. A new `axiom` appears in generated `Funs.lean`.
4. Templates are patched when `FunsExternal` / `TypesExternal` is the hole.

## Classes

Typical: `replay` (literals/ops match the Rust), `boundary` (once per Step-3
interface, not per wrapper), `totality` (panic / `Result` / `Option` channel
changed; record the paths). `hand-model` is max and needs user approval.
`weaken` / `strengthen` refuse by default.

For transcript wrappers the check is the `Op` sequence: same labels, bytes, order, squeeze length, errors.

Heading: [extract-gap](../extract-gap/SKILL.md). `Side: post`. Post is the
fallback. `Why not the other side` must record the Rust tries and why pre was
too-strong; that is what justifies leaving the preferred side. Same
thoroughness bar: the failure, the attempts, why the Lean body is the Rust call.

## Forbid

- Editing `libs/**/{Types,Funs,TypesExternal_Template,FunsExternal_Template}.lean`.
- Editing `libs/` generated files (imports are rewritten). Edit `OUT/<Target>/`.
- Capturing `TypesExternal.lean` / `FunsExternal.lean` as a post-patch (not generated).
- Patching merlin, dalek, or other opaque crates.
- Reporting a body as done on a `sorry` count, a diff, or the Aeneas log alone. Typecheck it.
