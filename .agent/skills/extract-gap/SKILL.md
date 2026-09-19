---
name: extract-gap
description: >-
  Investigate one Rust function that Charon/Aeneas did not extract cleanly,
  classify the failure, then close it with a patch. Prefers a pre-extraction
  (Rust) patch; falls back to post-extraction (Lean) only when pre is too
  strong. Use when pointed at this skill, when a generated Lean def is sorry,
  or when an Aeneas/Charon log names a dropped or untranslated function.
disable-model-invocation: true
---

# Extract gap

The extract models the Rust. The spec is not a source of bodies.

One function per run, or one cluster that shares a single Aeneas/Charon error
(e.g. the nine transcript separators). Not a whole target. Not a toolchain bump.

Success: that function has a Lean body that typechecks, the rest of the target is
no worse, and the patch heading is a self-contained record of why the patch
exists (class, tries, tests, any observable change).

Shared commands: [commands.md](commands.md).

Side skills (read and follow the one you take):

- Pre-extraction (preferred): [../extract-pre/SKILL.md](../extract-pre/SKILL.md)
- Post-extraction (fallback): [../extract-post/SKILL.md](../extract-post/SKILL.md)

## Loop

1. Read the Rust, the Aeneas/Charon log, and the generated `sorry`. Join them via the Aeneas `Source:` comment and the log's name pattern, not via `Spec/` (see [commands.md](commands.md)). Do not open `Spec/` yet.
2. Write an operational spec from the Rust: inputs, success (state + return), failure (error, state unchanged?).
3. Classify: language feature, opaque-boundary typing, toolchain crash, or algorithm outside the subset.
4. Try a scope-file cut first (`start_from` / `opaque` / `exclude` / `include`).
5. Follow [extract-pre](../extract-pre/SKILL.md). Prefer a pre-extraction patch.
6. If extract-pre stops as too-strong, follow [extract-post](../extract-post/SKILL.md).
7. Write the patch (heading, then the diff), run the no-toolchain checks ([commands.md](commands.md)), re-extract `--only`, confirm this function has a body and nothing else went `no-lean`.
8. Read `<OUT>/<Scope>/GAPS.md` - an `--only` run does not publish. Pre: the function is gone from section 3. Post: it reads `patched by <your file>`, not `dropped`, and section 7 does not list your patch as **not applied**.
9. Typecheck ([extract-post/commands.md](../extract-post/commands.md)). Required after either side. The function must elaborate; `#print axioms` must not list `sorryAx` and must match the heading's `Axioms:`; no diagnostic may be new against the control copy ([commands.md](commands.md)). A `sorry` count and a clean Aeneas log are not a typecheck - run this before you report.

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

The heading is the record of why this patch exists. A reviewer should not need
the chat. Thorough: the failure, what you tried, why this side, why the body is
the Rust. Compact: facts, not narration. No extra headings.

Every patch file opens with this block, above the diff:

```
Gap: <post: the function exactly as the Aeneas log names it. pre: one line that
  completes "<patch> fixes ..." in the inventory>
Error: <Aeneas/Charon failure; include the mismatch if there is one>
Side: pre | post
Class: equiv-rewrite | replay | totality | boundary | hand-model | weaken | strengthen
Observable change: none | <what>
Ops: <labeled absorbs/squeezes or "n/a">
Why not the other side: <pre: why this rewrite belongs on the preferred side
  (same ops, in-crate, upstreamable). post: the Rust tries and why they were
  too-strong - this is the field that justifies leaving pre>
Tests: <pre: cargo test --locked in <crate> (N passed, 0 failed)
  new: <tests added for the rewritten item: branches, one pass, one fail>
  mutation: <what you broke on purpose> -> <which of those failed>
  failures: <name: reason>     # omit if zero
  post: the CI checks that bind the Lean, and whether `lake build` compiles it>
Upstreamable: yes | no
Axioms: unchanged | <what>
```

Both `Gap:` and `Ops:` are read by the pipeline, not just by reviewers:
`extract.py` requires a `Gap:` line on every patch, `gap_report` matches a post
`Gap:` against the Aeneas log to drop the function from the no-model list, and
`check_post_patches.py` matches `Ops:` against the Lean literals a `replay` adds
([extract-post](../extract-post/SKILL.md#evidence-typechecking-is-not-an-equivalence-proof)).

On pre, `new` and `mutation` are not optional: the crate's suite predates the
patch, so nothing in it was chosen to tell the original and the replacement
apart. If the item has no branches and no failure mode, write that instead of
manufacturing a case. On post, `cargo test` can neither pass nor fail on a patch
that edits Lean - say what checks it and what does not. See
[extract-pre](../extract-pre/SKILL.md#evidence-the-suite-is-not-an-equivalence-proof)
and [extract-post](../extract-post/SKILL.md#evidence-typechecking-is-not-an-equivalence-proof).

`Error` and `Why not the other side` may wrap a few lines when the evidence
needs it. On post, that includes the type mismatch and the `const` / `static`
tries. Do not compress those into a slogan.

If this heading outgrows a short block, stop and ask about a `docs/gaps/cards/` file. Do not invent that path.

## Forbid

- Opening `Spec/` first and copying names into the extract.
- Extracting the whole `ZkSdk` scope while iterating.
- One giant patch that hides several judgments.
- Excluding the function to get a green verdict.
- Iterating on a tens-of-MB llbc: one attempt, then report.
- Reporting a body as done on a `sorry` count, a diff, or the Aeneas log alone. Typecheck it.
