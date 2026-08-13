# zk-sdk Verification

Formal verification (Lean 4) of Solana's zk-sdk verifiers (`solana-program/zk-elgamal-proof`):
encryption, sigma proofs, range proof, transcript.

## Working style

Be compact. No redundant or trivial info.

Plain ASCII punctuation in all prose and docs: `-` not an em dash, `->` not an arrow.

Never add a `Co-Authored-By` trailer or any Claude/AI attribution to commits or PRs.

## Python scripts

`scripts/*.py` have no dependencies beyond the stdlib, and no lint config is checked in.
After heavy edits to them, optionally lint with ruff - via `uvx`, so nothing is installed:

```sh
uvx ruff check --target-version py311 scripts/
```

## Documentation

Project documentation lives in the `docs/` folder.

- `docs/zk-sdk-scope.md` - **the scope of record.** Start here. What is proven (verifier
  correctness: the verifiers are functionally correct implementations of their documented
  algebraic checks), what is assumed (soundness, confidentiality, Bulletproofs soundness),
  the milestones (M0 -> A1 -> A2, range proof A3 optional), the enumerated trusted base, and
  the schedule policy. Any doc that conflicts with this file is stale, not authoritative.
- `docs/m0.md` - M0 step breakdown, extraction-target tables, and current progress.
- `docs/token2022-ct-scope.md` - **parked, out of current scope.** The earlier Token-2022
  confidential-transfer engagement, preserved for later. All Token-2022 material belongs in
  that document and nowhere else. Do not plan against it, do not reference it from the README.

Token-2022 artifacts still in the tree (the `token22-ct-paths` extraction scope, `patches/`,
the `token-2022` pin in `repos.lock`) are preserved deliberately. Leave them in place unless
asked; do not extend them.
