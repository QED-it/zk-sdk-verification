# zk-sdk Verification

Formal verification (Lean 4) of Solana's zk-sdk verifiers (`solana-program/zk-elgamal-proof`):
encryption, sigma proofs, range proof, transcript.

## Working style

Be compact. No redundant or trivial info.

Plain ASCII punctuation in all prose and docs: `-` not an em dash, `->` not an arrow.

Never add a `Co-Authored-By` trailer or any Claude/AI attribution to commits or PRs.

## Scripts

`scripts/README.md` says which to run when. `scripts/*.py` have no dependencies beyond the
stdlib. Lint config is `ruff.toml`; CI runs the same check. After heavy edits, lint with ruff
(the `ruff` on PATH if it is `ruff.toml`'s pinned version, otherwise that version via `uvx`):

```sh
scripts/ci_checks.py lint
```

## Extraction

`vendor/` is unversioned and outlives branch switches. `fetch.sh repos` (run by `extract.py`)
resets each repo to its pin and re-applies `patches/pre/`, but untracked files survive. After
switching branches, check `git -C vendor/<repo> status --short`: patches are staged; any `??` or
unstaged edit is a leftover.

New patch hunks carry no leading context, one trailing line (the floor for `git apply`) and no
`@@` function header. Keep one hunk across a gap of up to 3 unchanged lines; split at 4 or more.

## Documentation

Project documentation lives in the `docs/` folder.

- `docs/zk-sdk-scope.md` - **the scope of record.** Start here. What is proven (verifier
  correctness: the verifiers are functionally correct implementations of their documented
  algebraic checks), what is assumed (soundness, confidentiality, Bulletproofs soundness),
  the milestones (M0 -> A1 -> A2 -> A3, the last being the range proof), the trusted base, and
  the schedule policy. Any doc that conflicts with this file is stale, not authoritative.
- `docs/m0.md` - M0 step breakdown, extraction-target tables, and current progress.
