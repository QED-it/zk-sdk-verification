# CT Verification

Formal verification (Lean 4) of Solana's Token-2022 Confidential Transfer (CT) verification path.

## Working style

Be compact. No redundant or trivial info.

Never add a `Co-Authored-By` trailer or any Claude/AI attribution to commits or PRs.

## Documentation

Project documentation lives in the `docs/` folder.

- `docs/full-proposal.md` — the full project proposal: goals, scope, properties to be proven, the bounded composability model, milestones (M0, Tracks A/B, join C), assumptions/trusted base, and schedule. Start here for context on what this effort proves (CT **integrity**: no inflation, value conservation, correct gating) and what it deliberately does not (confidentiality).
- `docs/TCB.md` — in-progress trust ledger separating candidate theorem premises from model/deployment/checker trust and out-of-scope claims.
- `docs/GAPS.md` + `docs/GAP-DECISIONS.md` — generated extraction observations and the separate provisional decision register for M0 Step 2.
