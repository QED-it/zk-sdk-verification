# zk-sdk-verification

Lean 4 verification of Solana zk-sdk verifier implementations. Charon and Aeneas translate the
pinned Rust into Lean; the project then proves that the translated functions implement independent
protocol specifications.

Soundness and confidentiality are named assumptions, not claims proved from the Rust.

## Start here

| Question | Document |
| --- | --- |
| What is in scope and what is assumed? | [`docs/zk-sdk-scope.md`](docs/zk-sdk-scope.md) |
| How do extraction, Lean, and differential testing fit together? | [`docs/extraction-infra.md`](docs/extraction-infra.md) |
| What extraction issue should I work next, and what must it update? | [`docs/extraction-roadmap.md`](docs/extraction-roadmap.md) |
| What is the current explicit trust boundary? | [`docs/trust-boundary.md`](docs/trust-boundary.md) |
| What was the original M0 breakdown? | [`docs/m0.md`](docs/m0.md) |

The trust-boundary document is generated from `verification/gaps.toml`; edit the ledger rather
than the generated Markdown.

## Mental model

```text
pinned Rust ──Charon──> LLBC ──Aeneas──> generated Lean functions
                                               │
trusted curve/transcript interfaces ───────────┤
                                               ▼
                                  refinement proofs against
                                  CtVerification.Spec
```

- `SolanaZkSdk` is the generated model of the Rust.
- `CtVerification.Spec` is the hand-written statement of protocol intent.
- External definitions connect deliberately untranslated curve/transcript operations to explicit
  trusted interfaces.
- Differential tests should compare original Rust with functions evaluated by Lean. The current
  `boundary.*` Lean adapter is scaffolding; genuine comparison begins with direct `model.*`
  handlers.

See the diagrams for the full provenance, trust, and testing flows.

## Current state

- The toolchain, derived-worktree patching, provenance, gap ledger, and fast CI guardrails are in
  place. Byte-for-byte re-extraction is currently a local/release check; cached CI execution is
  tracked as EX-00F in the roadmap.
- The narrow Pedersen slice reproducibly extracts and builds its two types, but no executable
  Pedersen function yet.
- The full scope has twelve blocked targets: ten emit no Lean; transcript and range proof emit
  `sorry`-bearing stubs.
- The next vertical slice is an executable Pedersen commitment compared directly between original
  Rust, patched Rust, and generated Lean.

The dated measurements, current status, and target-by-target work queue live only in the
extraction roadmap. `m0.md` is retained unchanged as the original milestone breakdown.

## Repository layout

| Path | Role |
| --- | --- |
| `verification/CtVerification/` | Hand-written specifications and proofs |
| `verification/SolanaZkSdk/` | Generated Rust model, external bindings, and bridge |
| `verification/scopes/` | Exact extraction entry points and opaque/excluded items |
| `verification/gaps.toml` | Canonical gap and trust-boundary ledger |
| `verification/tooling/` | Extraction support, validation, guardrails, and tests |
| `patches/extraction/` | Reviewed pre/post-extraction transformations |
| `differential/` | Protocol, fixtures, Rust oracle, and comparison controller |
| `scripts/` | Stable repository setup and extraction entry points |
| `repos.lock` | Pinned source and translator revisions |

## Setup

Prerequisites: Rustup, Elan, opam 2.5+, GNU Make 4+, and Python 3.11+ on macOS or Linux.

From the repository root:

```sh
./scripts/setup-toolchain.sh
./scripts/setup-verification.sh
```

The first command fetches and builds the pinned Charon/Aeneas toolchain. The second fetches the
Mathlib cache and builds the Lean dependencies and project.

## Common commands

List, validate, run, or reproducibility-check an extraction scope:

```sh
python3 scripts/extract.py --list-scopes
python3 scripts/extract.py --scope zksdk-pedersen --dry-run
python3 scripts/extract.py --scope NAME extractions
python3 scripts/extract.py --scope NAME --only TARGET extractions
python3 scripts/extract.py --scope NAME --check extractions
```

An extraction writes models, logs, `GAPS.md`, `summary.tsv`, and `run-manifest.json` under
`extractions/NAME/`. Regenerate a report without rerunning the translators with:

```sh
python3 scripts/gap_report.py extractions/NAME
```

Build Lean and run the repository checks:

```sh
cd verification && lake build && cd ..
python3 -m unittest discover -s verification/tooling/tests -v
python3 verification/tooling/trust_boundary.py --check-doc
python3 verification/tooling/lean_guardrails.py
```

Build and run the current differential harness:

```sh
python3 differential/build_oracle.py \
  --source vendor/zk-elgamal-proof \
  --out differential/bin/rust-oracle
cd verification && lake build ct-differential && cd ..
python3 differential/run.py \
  --rust differential/bin/rust-oracle \
  --lean verification/.lake/build/bin/ct-differential
```

See [`differential/README.md`](differential/README.md) for patch-equivalence operation. Remember
that today’s Lean boundary adapter ultimately calls the Rust boundary oracle; it does not yet
measure extracted Lean behavior.

## Review rule

Every extraction change must keep the pinned checkout immutable, record transformations and trust
claims explicitly, reproduce committed generated files, and update the target checklist in the
extraction roadmap. No translation failure may disappear into an undocumented axiom or hand model.
