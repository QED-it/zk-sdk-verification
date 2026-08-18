# Pull request body

Use this body verbatim with `gh pr create`. Fill every section. This is
the document a reviewer should be able to audit without the chat
transcript.

Do not dump `GAPS.md` or full tool logs. Quote the one first-failure
line and point at the extract command.

```markdown
## Blocker
- Work item / target / previous state -> new state
- First useful failure (quote the log line)
- Diagnosis (one treatments.md row)

## What changed
- Treatment: scope | pre-patch | post-patch | external | hand model
- The concrete edit, in one short paragraph
- Equivalence: preserved | DEVIATED
  - if preserved: the one-sentence claim
  - if DEVIATED: observable difference, why, failing case ids

## How to scrutinize
- Exact extract command to reproduce
- Before: required function absent / log line X
- After: required function present (symbol names) / new first blocker
- Differential command(s) run, and what they do *not* prove
  (say explicitly if Lean was not compared)

## Review checklist
- [ ] Required body did not disappear
- [ ] No new sorry / native_decide / undocumented axiom
- [ ] Ledger / manifest / roadmap / trust-boundary updated
- [ ] I looked at the semantic claim (or the DEVIATION banner)

## Test plan
- [ ] rerun the same `--scope --only`
- [ ] trust-boundary + tooling tests
- [ ] pristine vs patched if a pre-patch exists
- [ ] `model.*` only if this PR actually added independent Lean
```

Title: `extract: EX-NN <short blocker>`. If behavior changed:
`extract: SEMANTIC DEVIATION in <symbol>`.
