---
name: extract-pre
description: >-
  Write a pre-extraction Rust patch so Charon/Aeneas emit a body. Use when
  extract-gap chooses the pre side, when authoring patches/pre/, or when an
  in-crate rewrite (cloned, bindings, Result wrapping) should unblock
  extraction. Prefers semantic fidelity to the Rust.
disable-model-invocation: true
---

# Pre-extraction

Edit vendor Rust so the next extract emits a body. The rewrite must be the same
ops on all inputs, or a documented totality change.

Invoked from [extract-gap](../extract-gap/SKILL.md) (preferred side), or
standalone when the gap is already classified as a Rust rewrite.

Commands: [commands.md](commands.md). Worked case: [examples.md](examples.md).

If you do not yet have a classified function, follow extract-gap first.

## Loop

1. Confirm the operational spec from the Rust (inputs, success, failure).
2. At most three distinct strategies, not three tweaks of one rewrite. `--only` that target.
3. Every pre-patch: `cargo test --locked` in the crate (see [commands.md](commands.md)). Zero failures is the default. Any failure must be listed in the heading with a reason; only when there is no other path.
4. Write `patches/pre/<repo>/<name>.patch` - heading (`Side: pre`) then the diff against the copy you took - and re-extract so `fetch-repos.sh` applies it.
5. Confirm this function has a Lean body and nothing else went `no-lean`. Typecheck via [extract-post/commands.md](../extract-post/commands.md) before reporting.

Stop and return to extract-gap for post when the next change trips "too strong".

## Too strong - stop, go Lean

Stop immediately (zero strategies) if the function *is* merlin/dalek, or if the
error is "cannot type this opaque call" and the Rust is already a thin wrapper.

Stop after the current try if any of:

1. Changes absorbed bytes, labels, order, or dest length.
2. Changes which inputs succeed vs error, except turning a panic the verify path already treated as death into a documented `Result`.
3. Changes a public signature of an in-scope item.
4. Reimplements merlin/dalek in-crate to avoid an opaque call.
5. Is longer than the original function and not a mechanical subset rewrite.
6. Needs call-site edits in other modules.
7. The next idea is "write a different function Aeneas will like."

A good pre-patch is an in-crate equivalent (`.cloned()` -> `.map(|x| *x)`),
unblocks many functions, or is upstreamable.

## Classes

Typical: `equiv-rewrite`, `totality`. `weaken` / `strengthen` refuse by default.
`hand-model` is not a pre-patch.

Heading: [extract-gap](../extract-gap/SKILL.md). `Side: pre`. Pre is the preferred
side. `Why not the other side` records why this rewrite belongs here (same ops,
in-crate, upstreamable), not a defense of skipping post. Same thoroughness bar:
the failure, the rewrite, why it is the same ops.

## Forbid

- Patching merlin, dalek, or other opaque crates.
- Treating `cargo test` green as permission to change labels.
- Editing `libs/` or generated Lean; this skill only touches vendor Rust and `patches/pre/`.
