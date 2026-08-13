# CT Verification

Formal verification (Lean 4) of Solana's Token-2022 Confidential Transfer (CT) verification path.

## Working style

Be compact. No redundant or trivial info.

Never add a `Co-Authored-By` trailer or any Claude/AI attribution to commits or PRs.

## Python scripts

`scripts/*.py` have no dependencies beyond the stdlib, and no lint config is checked in.
After heavy edits to them, optionally lint with ruff — via `uvx`, so nothing is installed:

```sh
uvx ruff check --target-version py311 scripts/
```

`--target-version` is required: without it ruff assumes an older Python, treats `tomllib`
as third-party, and reports a bogus import-order fix. Not part of CI; a judgement call,
not a gate.

## Documentation

Project documentation lives in the `docs/` folder.

- `docs/full-proposal.md` — the full project proposal: goals, scope, properties to be proven, the bounded composability model, milestones (M0, Tracks A/B, join C), assumptions/trusted base, and schedule. Start here for context on what this effort proves (CT **integrity**: no inflation, value conservation, correct gating) and what it deliberately does not (confidentiality).
