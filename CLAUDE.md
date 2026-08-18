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
  the milestones (M0 -> A1 -> A2 -> A3, the last being the range proof), the trusted base, and
  the schedule policy. Any doc that conflicts with this file is stale, not authoritative.
- `docs/m0.md` - M0 step breakdown, extraction-target tables, and current progress.
- `docs/extraction-roadmap.md` - current extraction work order and next blocker.

When advancing extraction, Charon/Aeneas errors, or EX-* work items, use
`.agents/skills/extraction-next-blocker/SKILL.md`. One blocker per session.
When writing or repairing Lean for an extraction treatment, follow
`.agents/skills/lean-proof/SKILL.md`. Extraction rules still win: no `sorry`
or `native_decide` on the required body.
