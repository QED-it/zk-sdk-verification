---
name: extract-gap
description: >-
  Investigate one Rust function that Charon/Aeneas did not extract cleanly and
  iterate on pre-extraction (Rust) and post-extraction (Lean) patches until it
  has a body. Prioritizes semantic fidelity to the Rust. Use when pointed at
  this skill, when a generated Lean def is sorry, or when an Aeneas/Charon
  log names a dropped or untranslated function.
disable-model-invocation: true
---

# Extract gap

The extract models the Rust. The spec is not a source of bodies.

One function per run, or one cluster that shares a single Aeneas/Charon error
(e.g. the nine transcript separators). Not a whole target. Not a toolchain bump.

Success: that function has a Lean body that typechecks, the rest of the target is
no worse, and the patch heading records class, tests, and any observable change.

Commands: [commands.md](commands.md). Worked cases: [examples.md](examples.md).

## Loop

1. Read the Rust, the Aeneas/Charon log, and the generated `sorry`. Join them via the Aeneas `Source:` comment and the log's name pattern, not via `Spec/` (see [commands.md](commands.md)). Do not open `Spec/` yet.
2. Write an operational spec from the Rust: inputs, success (state + return), failure (error, state unchanged?).
3. Classify: language feature, opaque-boundary typing, toolchain crash, or algorithm outside the subset.
4. Try a scope-file cut first (`start_from` / `opaque` / `exclude` / `include`).
5. Rust loop. `--only` that target. At most three distinct strategies, not three tweaks of one rewrite.
6. Every pre-patch: `cargo test --locked` in the crate (see [commands.md](commands.md)). Zero failures is the default. Any failure must be listed in the heading with a reason; only when there is no other path.
7. Stop Rust when the next change trips "too strong" below.
8. Lean: replay the Rust call in a post-patch, or fill committed `FunsExternal` / `TypesExternal` if this symbol is the designated boundary.
9. Capture, replace the placeholder heading, re-extract `--only`, confirm this function has a body and nothing else went `no-lean`.
10. Typecheck ([commands.md](commands.md)). The function must elaborate; `#print axioms` must not list `sorryAx` and must match the heading's `Axioms:`; no diagnostic may be new against the `raw/` control. A `sorry` count and a clean Aeneas log are not a typecheck - run this before you report.

## Too strong

**Rust - stop, go Lean** if any of:

1. Changes absorbed bytes, labels, order, or dest length.
2. Changes which inputs succeed vs error, except turning a panic the verify path already treated as death into a documented `Result`.
3. Changes a public signature of an in-scope item.
4. Reimplements merlin/dalek in-crate to avoid an opaque call.
5. Is longer than the original function and not a mechanical subset rewrite.
6. Needs call-site edits in other modules.
7. The next idea is "write a different function Aeneas will like."

**Lean - refuse** if any of:

1. The body is a `Spec/` function, unless the user approved `hand-model` in this session.
2. A guard is dropped or an error is swallowed.
3. A new `axiom` appears in generated `Funs.lean`.
4. Templates are patched when `FunsExternal` / `TypesExternal` is the hole.

**Prefer Lean** (after one or two Rust tries) when the error is "cannot type this opaque call" and the Rust is already a thin wrapper, or when the function *is* merlin/dalek.

**Prefer Rust** when the rewrite is an in-crate equivalent (`.cloned()` -> `.map(|x| *x)`), unblocks many functions, or is upstreamable.

## Classes

| Class | Meaning | Record as |
|---|---|---|
| `equiv-rewrite` | Same ops on all inputs | not a deviation |
| `replay` | Lean body is the Rust call Aeneas failed to emit | not a deviation if literals/ops match |
| `totality` | Panic / `Result` / `Option` channel changed | record the paths |
| `boundary` | Identified with a Step-3 interface | once per boundary, not per wrapper |
| `hand-model` | Body is the spec, or a new implementation | max; user must approve |
| `weaken` / `strengthen` | Dropped or extra guard, different absorb | refuse by default |

For transcript wrappers the check is the `Op` sequence: same labels, bytes, order, squeeze length, errors.

## Heading

After `create-pre` / `create-post`, replace the placeholder with:

```
Gap: <rust item>
Error: <one-line Aeneas/Charon failure>
Side: pre | post
Class: equiv-rewrite | replay | totality | boundary | hand-model | weaken | strengthen
Observable change: none | <what>
Ops: <labeled absorbs/squeezes or "n/a">
Why not the other side: <one line>
Tests: cargo test --locked in <crate> (N passed, 0 failed)
  failures: <name: reason>     # omit if zero
Upstreamable: yes | no
Axioms: unchanged | <what>
```

If this heading outgrows a short block, stop and ask about a `docs/gaps/cards/` file. Do not invent that path.

## Forbid

- Opening `Spec/` first and copying names into the extract.
- Extracting the whole `ZkSdk` scope while iterating.
- Editing `libs/**/{Types,Funs,TypesExternal_Template,FunsExternal_Template}.lean`.
- Editing `libs/` generated files (imports are rewritten). Edit `OUT/<Target>/`.
- Patching merlin, dalek, or other opaque crates.
- Treating `cargo test` green as permission to change labels.
- One giant patch that hides several judgments.
- Excluding the function to get a green verdict.
- Iterating on a tens-of-MB llbc: one attempt, then report.
- Capturing `TypesExternal.lean` / `FunsExternal.lean` as a post-patch (not generated).
- Reporting a body as done on a `sorry` count, a diff, or the Aeneas log alone. Typecheck it.
