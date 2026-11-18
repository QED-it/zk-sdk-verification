# zk-sdk Verification

Formal verification (Lean 4) of Solana's zk-sdk verifiers (`solana-program/zk-elgamal-proof`):
encryption, sigma proofs, range proof, transcript.

## Working style

Be compact. No redundant or trivial info.

Plain ASCII punctuation in all prose and docs: `-` not an em dash, `->` not an arrow.

Never add a `Co-Authored-By` trailer or any Claude/AI attribution to commits or PRs.

## Python scripts

`scripts/*.py` have no dependencies beyond the stdlib. Lint config is `ruff.toml`; CI runs the
same check. After heavy edits, lint with ruff (via `uvx`, so nothing is installed):

```sh
scripts/ci-checks.sh lint
```

## Extraction

`vendor/` is unversioned and outlives branch switches. `extract.py` resets each repo to its pin
and re-applies the current `patches/pre/`, but untracked files survive. After switching branches,
check `git -C vendor/<repo> status --short`: patches are staged; any `??` or unstaged edit is a
leftover.

New patch hunks carry no leading context and one trailing line, the floor for `git apply`.

## Documentation

Project documentation lives in the `docs/` folder.

- `docs/zk-sdk-scope.md` - **the scope of record.** Start here. What is proven (verifier
  correctness: the verifiers are functionally correct implementations of their documented
  algebraic checks), what is assumed (soundness, confidentiality, Bulletproofs soundness),
  the milestones (M0 -> A1 -> A2 -> A3, the last being the range proof), the trusted base, and
  the schedule policy. Any doc that conflicts with this file is stale, not authoritative.
- `docs/m0.md` - M0 step breakdown, extraction-target tables, and current progress.
