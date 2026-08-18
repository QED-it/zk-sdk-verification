---
name: extraction-next-blocker
description: >
  Advance one Charon/Aeneas extraction blocker from docs/extraction-roadmap.md.
  Diagnose the next extraction error, choose a treatment (scope narrowing,
  pre-extraction Rust patch, post-extraction Lean patch, external binding, or
  hand model), record it in the gap ledger and patch manifest, and verify with
  extract.py plus differential tests. Use when asked to extract, fix the next
  Aeneas or Charon error, write an extraction patch, or advance an EX-* item.
---

# Extraction next blocker

Work **one target** and **one first useful failure**. Then ask before
opening a PR.

Do not copy the 227-error inventory, the Charon subset, or `docs/m0.md` into
working notes. Canonical files stay authoritative.

## Canonical files

| Question | Source |
| --- | --- |
| What to work next | `docs/extraction-roadmap.md` ("What to do next", target board) |
| What is extracted | `verification/scopes/*.toml` |
| How a gap is classified | `verification/gaps.toml` |
| What transformations exist | `patches/extraction/manifest.toml` |
| Whether Lean is independently tested | `differential/protocol.md` (`boundary.*` vs `model.*`) |

Supporting recipes: [treatments.md](treatments.md), [patch-schema.md](patch-schema.md),
[examples.md](examples.md), [pr-template.md](pr-template.md).

When a treatment writes or repairs Lean, follow `../lean-proof/SKILL.md`.
Extraction rules still win: no `sorry` or `native_decide` on the required
body, match pinned Rust, and add `model.*` cases if the function is
executable. Do not use `lean-pr` or Mathlib PR conventions for this repo.

## Hard rules

- One target, one first failure. Do not work from the total error count.
- Do not continue to the next EX-* item unless the user says so.
- Classify before editing. Scope overreach is not a patch.
- Never turn a translator failure into an axiom to obtain Lean.
- Never edit `vendor/`. Pre-extraction patches apply only in the derived worktree.
- Do not delete a required body to go green. If the theorem-bearing function
  disappears, the run is a regression even if the error count dropped.
- `boundary.*` is not Lean semantics. Today's `Differential/Main.lean` re-calls
  the Rust oracle. Independent evidence starts only when a `model.*` handler
  calls generated Lean directly.
- If a rewrite changed behavior, banner-document it and stop. Do not weaken
  `differential/run.py` to hide a pristine/patched mismatch.
- Do not call a target clean before state 4, or differentially tested before
  state 6 (`docs/extraction-roadmap.md` state ladder).
- Do not add `sorry` or `native_decide` to get `lake build` green.
- Do not fill `TypesExternal.lean` / `FunsExternal.lean` with verifier logic.
  Those files are the curve/transcript boundary.
- Do not invent a new `GAP-*` if an existing entry's `match_error` /
  `match_external` already covers the observation.
- Do not edit `docs/trust-boundary.md` by hand. Render it from `gaps.toml`.
- Do not run the full `zksdk` scope to "see all the errors." Use `--only`.
- One blocker, one branch, one PR. Do not stack the next EX-* item onto it.
- After the session report, ask whether to open a PR. Do not commit, push,
  or run `gh pr create` until the user says yes.

## Loop

Copy this checklist and complete it in order.

```
Task progress:
- [ ] 0. Read, do not explore
- [ ] 1. Baseline extract of the named target
- [ ] 2. Name the first useful failure
- [ ] 3. Diagnose (exactly one row)
- [ ] 4. Apply the matching treatment
- [ ] 5. Record before relying on it
- [ ] 6. Rerun the same --scope --only
- [ ] 7. Update the roadmap rows that changed
- [ ] 8. Walk the downstream matrix and write the session report
- [ ] 9. Ask whether to open a PR; open it only after yes
```

### 0. Read, do not explore

Read:

1. `docs/extraction-roadmap.md` - What to do next, treatment table, the named
   target row, downstream matrix, done checklist
2. The named scope file under `verification/scopes/`
3. Matching entries in `verification/gaps.toml`
4. `patches/extraction/manifest.toml`
5. Latest `extractions/<scope>/{summary.tsv,GAPS.md,charon-*.log,aeneas-*.log}`
   if present

Default current work (confirm against the roadmap before using):

```sh
python3 scripts/extract.py \
  --scope zksdk-pedersen \
  --only SolanaZkSdk \
  extractions
```

EX-01 is a scope problem until `Funs.lean` contains the commitment entry point.
Do not open with a Rust patch.

### 1. Baseline

Run only the roadmap target. Keep `summary.tsv`, `GAPS.md`, the relevant
charon/aeneas log, and generated `Funs.lean` / `Types.lean`.

### 2. Name the first useful failure

Choose the earliest failure that prevents the required theorem-bearing function
from appearing as an executable Lean definition. Quote the log line.

Ignore later noise. Read `summary.tsv` first, then the log in order.

### 3. Diagnose

Pick exactly one cause from [treatments.md](treatments.md). Cheapest first:
scope overreach, then translator crash, then refactorable Rust shape, then
post-extraction Lean, then admitted externals, then hand model.

### 4. Apply the matching treatment

Smallest change that addresses that one cause. Recipes are in
[treatments.md](treatments.md). Templates are in [patch-schema.md](patch-schema.md).

### 5. Record before relying on it

Update the scope file and/or patch manifest and/or `gaps.toml` before treating
the change as real. Then:

```sh
python3 verification/tooling/trust_boundary.py --write-doc
python3 verification/tooling/trust_boundary.py --check-doc
python3 -m unittest discover -s verification/tooling/tests -v
```

### 6. Rerun the same target

Same `--scope` and `--only` as the baseline. Confirm:

- the named blocker is gone, or is replaced by a new first blocker
- the required body is still present (name the symbols)
- no new executable `sorry` or `native_decide`

### 7. Update the roadmap

Update only the rows that changed: target state, current first problem, next
move, work-queue checkboxes, shared blocker board. Do not paste logs into
`docs/extraction-roadmap.md`.

Advance the state number only when that state's exit signal is demonstrated.

### 8. Downstream matrix and session report

Walk every applicable row of the roadmap's downstream update matrix. Write
the session report. Do not start the next EX-* item.

### 9. Ask, then maybe open a PR

Show the session report, then ask exactly:

> Ready for me to open a PR for this blocker?

Wait. If the answer is no, stop. The session report is the record.

If yes: one branch, one commit, one PR.

- Branch: `extract/<work-item>-<short-slug>`
  (e.g. `extract/ex-01-pedersen-start-from`)
- Commit message: why, not a file list. If behavior changed, the first
  line is `SEMANTIC DEVIATION:`. No `Co-Authored-By` or AI attribution.
- Title: `extract: EX-NN <what the blocker was>` so a reviewer can see
  the issue without opening the diff. Prefix `extract: SEMANTIC DEVIATION`
  when relevant.
- Body: [pr-template.md](pr-template.md) filled in. That body is the
  scrutiny document. Do not replace it with a file-touch summary. Do not
  paste `GAPS.md` or full logs; quote the one failure line and the
  extract command.
- `gh pr create`, print the URL, stop.

## Equivalence

Default claim is extensional equality with the pinned Rust.

If the rewrite is intended to preserve behavior:

- `semantic_claim` states the equality in one sentence
- pristine vs patched Rust oracles must pass on the affected symbols

If the rewrite changed behavior:

- first line of `semantic_claim` is exactly `SEMANTIC DEVIATION:`
- patch file, gap `contract`/`trust`, and the roadmap target row all repeat
  the observable difference
- session report leads with a `SEMANTIC DEVIATION` section
- pristine/patched mismatches in `differential/run.py` are the alarm. List the
  failing case `id`s. Do not edit cases, the controller, or the Lean adapter
  to hide them. Stop for human review.

See [patch-schema.md](patch-schema.md) for the banner and field templates.

## Session report

Close with this shape. Do not substitute a file-touch summary.

```text
## Extraction step
- Work item / target / previous state -> new state
- First useful failure (quote the log line)
- Diagnosis (one row from treatments.md)
- Treatment (scope | pre-patch | post-patch | external | hand model)

## Equivalence
- preserved | DEVIATED
- if preserved: claim + which differential command passed
- if DEVIATED: observable difference, why, failing case ids, why it might
  still be acceptable

## Evidence
- extract command and new first blocker
- required function still present? (symbol names)
- files updated from the downstream matrix

## Stop
- next first problem
- asked about opening a PR; did not open one unless the user said yes
```
