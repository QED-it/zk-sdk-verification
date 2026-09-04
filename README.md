# zk-sdk-verification

Lean 4 proofs of **verifier correctness** for Solana's zk-sdk (`solana-program/zk-elgamal-proof`):
the verifiers are functionally correct implementations of their documented algebraic checks.
Soundness and confidentiality are named assumptions, not theorems.

The scope of record is [`docs/zk-sdk-scope.md`](docs/zk-sdk-scope.md): what is proven, what is
assumed, the milestones (M0 -> A1 -> A2 -> A3, the last being the range proof), and the enumerated
trusted base. Read it before this file.

## Pipeline

The Rust under verification is *translated* to Lean, not re-modelled by hand: Charon lowers
Rust to LLBC (borrows made explicit), Aeneas turns LLBC into pure Lean functions. The theorems
are therefore about the source, and re-running the pipeline on a new commit re-derives the
model instead of inviting drift. Whatever falls outside Aeneas's supported subset is not
silently lost - it surfaces as a named hole, and each hole is resolved on the record:

![Charon/Aeneas gap-resolution chain](docs/charon_aeneas_gap_resolution_chain.png)

*Axiomatized* items assert properties with no body, backed by differential testing against
reference vectors; *hand-modelled* items get a Lean definition plus a refinement obligation
back to the source. The complete classification is the M0 translation-gap inventory, frozen
with the Solana team before proof work begins, so the trust surface is a reviewed artifact
rather than a residue.

Three things make that work in practice.

**The boundary is chosen up front.** Extraction starts from named items (Charon's
`--start-from`) with the curve and runtime crates left opaque, so the cut lands at a clean type
seam: `RistrettoPoint` stays an opaque type that `Spec/Curve.lean` can axiomatize as a group,
and each target's LLBC stays small enough for Aeneas. Those selections live in
[`scopes/`](scopes/), frozen alongside the gap classification.

**The holes come named.** Aeneas's `-split-files` emits `TypesExternal_Template.lean` /
`FunsExternal_Template.lean` listing exactly what to supply. Filling them against the trusted
interface types the generated model against `Spec/Curve.lean` rather than against fresh,
disconnected axioms - the Pedersen example below walks that path end to end.

**No compiler is crossed.** The zk-sdk verifiers are compiled natively into the validator as
the ZK ElGamal Proof builtin; they never see sBPF. The pipeline reads them as Rust source,
upstream of that compiler, which is why the compiler stays a named assumption rather than
something the proofs traverse.

```
                          zk-elgamal-proof
                          zk-sdk verifiers
             encryption, sigma_proofs, range_proof, transcript
              native in the validator (builtin, never sBPF)
                                  │
                                  ▼
                           scope selection
             named items in; curve + runtime crates opaque
                                  │
                                  │  charon
                                  ▼
                                LLBC
                                  │  aeneas
                                  ▼
            ┌─────────────────────┴──────────────────┐
            ▼                                        ▼
  Types.lean, Funs.lean            {Types,Funs}External_Template.lean
   the extracted model                        the named holes
            │                                        │
            │                        ┌───────────────┴──────────────┐
            │                        ▼                              ▼
            │                   axiomatized                   hand-modelled
            │               properties, no body             Lean definition +
            │               differential-tested           refinement obligation
            │                        └───────────────┬──────────────┘
            │                                        ▼
            │                            {Types,Funs}External.lean
            │                  filled against the trusted interface
            │                                        │
            │                                        ▼
            │                        Spec/{Curve,Transcript}.lean
            │                            trusted interfaces
            │                                        │
            └─────────────────────┬──────────────────┘
                                  ▼
                      Bridge.lean, Spec/*.lean
                extracted model  =  trusted interface
              kernel-checked; the theorems build on it
```

`Spec/Curve.lean` and `Spec/Transcript.lean` are the only two axiomatized interfaces the scope
admits: the Ristretto group with its scalar field, and the transcript sponge with the
key-derivation hash. Everything else in the trusted base is the Charon+Aeneas translation
itself, a hand-modelled item recorded in the gap inventory, or the Lean kernel and its three
standard built-in axioms.

## Setup

Works on macOS and Linux. Prerequisites, installed once:

- `rustup` - provides Charon's pinned Rust nightly automatically.
- `elan` - Lean toolchain manager (installs Lean v4.31.0, pinned by `lean-toolchain`).
- `opam` (2.5+) - OCaml package manager for Aeneas; setup creates a dedicated
  `zk-sdk-verification` switch (OCaml 5.3.0) whose only repository is a pinned
  opam-repository commit, so the resolved package set cannot drift.
- GNU `make` >= 4 - the default `make` on Linux; on macOS `brew install make` provides `gmake`.
- `python` >= 3.11

System libraries (e.g. `gmp` for zarith) are installed automatically by opam through
your platform's package manager. Then build from the pinned commits, in two ordered steps.

**1. Build the translator binaries** (Charon + Aeneas; Rust + OCaml):

```sh
./scripts/setup-toolchain.sh
```

This fetches `vendor/`, installs Aeneas's opam deps, builds `vendor/charon/bin/charon`
and `vendor/aeneas/bin/aeneas`.

**2. Warm the Lean side** (Mathlib cache + Aeneas Lean library + spec):

```sh
./scripts/setup-verification.sh
```

This fetches the Mathlib oleans we and Aeneas import (~1/6 of Mathlib, via
[`fetch-mathlib-cache.sh`](scripts/fetch-mathlib-cache.sh)), compiles the Aeneas Lean library from source once
(a long one-time build; it is not covered by the Mathlib cache), and builds the spec.
Every later `lake build` reuses the cached `.lake/`, so this cost is paid once.

Step 2 depends on step 1: the Aeneas Lean library is a path dependency on the
`vendor/aeneas` checkout that step 1 fetches. Run them in order.

## Layout

This repository's structure follows conventions established by our Rust -> Lean extraction
pipeline tooling. The layout is described below, as well as explanations about `scopes`.

```
scopes/<Scope>.toml        one self-contained extraction job
libs/<Scope>/              the Lean library it yields
  Spec/                    hand-written: axiomatized interfaces, theorem statements
  <Target>/                one per target: Aeneas output + hand-written bridge
extractions/<Scope>/       work dir: llbcs, logs, GAPS.md (gitignored)
patches/pre/<Repo>/        Rust patches applied before Charon
patches/post/<Scope>/<Target>/
                           Lean patches applied after Aeneas
docs/gaps/<Scope>.md       published inventory (committed; review it in the diff)
```

The scope name namespaces Specs, extracted code modules and gap inventories. This way, scopes never collide
and can be re-run independently. Scope and target names are Lean module components - CamelCase,
`[A-Z][A-Za-z0-9]*` - so `libs/ZkSdk/Pedersen/Types.lean` is module
`ZkSdk.Pedersen.Types`. `scripts/extract.py` enforces that and derives every path from
the two names.

Generated `.lean` files are gitignored, for every scope; the hand-written
`TypesExternal.lean`, `FunsExternal.lean` and `Bridge.lean` are committed.
`lakefile.toml` declares one `lean_lib` per scope, at the repo root.

- [`docs/`](docs/) - scope and plans: [`docs/zk-sdk-scope.md`](docs/zk-sdk-scope.md) (the scope
  of record) and [`docs/m0.md`](docs/m0.md) (M0 step breakdown, extraction tables, progress).
- [`repos.lock`](repos.lock) + [`scripts/fetch-repos.sh`](scripts/fetch-repos.sh) - commit-pinned, shallow checkouts
  of the source under verification (`zk-elgamal-proof`) and the verification toolchain
  (`aeneas`, `charon`) into `vendor/` (gitignored). The pipeline applies the reviewed
  [`patches/`](patches/) in sorted order: source patches before Charon and generated-Lean
  patches after Aeneas. A patch that stops applying is a build failure, not silent drift.
- [`scripts/setup-toolchain.sh`](scripts/setup-toolchain.sh) - builds the translator binaries (Charon + Aeneas) from those pinned commits.
- [`scripts/setup-verification.sh`](scripts/setup-verification.sh) - warms the Lean side: fetches the Mathlib olean
  cache, compiles the Aeneas Lean library once, builds the libraries. After this, `lake build` is fast.
- [`scripts/extract.py`](scripts/extract.py) + [`scripts/gap_report.py`](scripts/gap_report.py) - run one scope through Charon + Aeneas, then inventory what did not translate.
- [`scopes/README.md`](scopes/README.md) - field reference for scope files.

## Extraction scopes

There is no inheritance between scope files: the file you are reading is the whole story
for the targets it declares.

| Scope | Covers |
| --- | --- |
| `ZkSdk` | one target per verifier / primitive submodule: the A1-A3 surface |
| `Example` | the narrow Pedersen slice that must build; the worked example below |

```sh
python scripts/extract.py --list-scopes                       # what exists
python scripts/extract.py --scope NAME OUT_DIR                # run one
python scripts/extract.py --scope NAME --only TARGET          # one target of it
python scripts/extract.py --scope NAME --dry-run              # validate, no toolchain needed

# For all commands, use `--help`
python scripts/extract.py --help
```

A run extracts into `extractions/NAME/`, then copies each target's generated `.lean` into
`libs/NAME/TARGET/`, leaving hand-written files there untouched. A complete run also
publishes its inventory to `docs/gaps/NAME.md`.

## Extraction patch workflow

Pre-extraction patches are preferred when a semantics-preserving Rust rewrite makes the
source fit Charon or Aeneas. Fetch the pinned checkout, edit it, then capture only the delta
on top of the already committed patches:

```sh
./scripts/fetch-repos.sh zk-elgamal-proof
# edit vendor/zk-elgamal-proof/...
python scripts/extraction_patch.py create-pre \
  --repo zk-elgamal-proof --name concise-gap-name
```

Post-extraction patches support Lean-side experiments. Run one target into an explicit output
root, edit its generated Lean in place, and capture the delta from the saved patched baseline:

```sh
python scripts/extract.py --scope ZkSdk --only Transcript --no-publish extractions
# edit extractions/ZkSdk/Transcript/Funs.lean
python scripts/extraction_patch.py create-post --scope ZkSdk --target Transcript \
  --name pubkey-domain-separator extractions
```

The next extraction applies the new patch automatically. Post patches are target-local and may
touch only Aeneas's four generated files. The ignored `.patch-state/` under the extraction
directory preserves raw Aeneas output and the effective baseline; `GAPS.md` reports both raw
and effective verdicts and lists every applied patch. Generated Lean remains ignored - commit
the patch, not the edited output. Replace the generated patch's placeholder first line with a
short explanation of the gap and why the repair is faithful. Because each new patch is diffed
from the fully patched baseline, its name must sort after the existing patches in that directory.

A library may import another's spec rather than duplicating it - `libs/Example` reuses
`ZkSdk.Spec.*`.

**Import rewriting.** Aeneas derives its Lean module prefix from the llbc filename, so it
emits `import Pedersen.Types` - a single component, with no way to know where its output
will live. The copy step rewrites those sibling imports to the real module path
(`ZkSdk.Pedersen.Types`). This is the one place the pipeline edits generated code; see
`sync_dest` in [`scripts/extract.py`](scripts/extract.py).

[`scripts/gap_report.py`](scripts/gap_report.py) regenerates the report from a finished
output directory, without re-extracting, e.g. if the extraction was generated in `extractions`
(i.e. `python scripts/extract.py --scope NAME extractions`); then run:

```sh
python scripts/gap_report.py extractions/NAME
```

It republishes `docs/gaps/NAME.md` as it goes, so a regenerated report never leaves a stale
published copy behind. Only the `extract.py` path gates publishing on the run being complete.

## Example: Pedersen commitment (A1.1)

A worked slice: extracted code, the spec it feeds, and the bridge tying them together.
It is the one end-to-end path through the pipeline, and the template every other target follows.

**Spec.** Committed under [`libs/ZkSdk/Spec/`](libs/ZkSdk/Spec/):
[`Curve.lean`](libs/ZkSdk/Spec/Curve.lean) axiomatizes the Ristretto group; [`Pedersen.lean`](libs/ZkSdk/Spec/Pedersen.lean) states
`commit(x,r) = x*G + r*H` and proves the additive homomorphism. `scripts/setup-verification.sh`
already built these (the default `lake build` target); open them to inspect the trust surface.

**Extraction + bridge.** From the repo root, translate the Pedersen types from the pinned
source and check they connect to the spec's curve interface:

```sh
python scripts/extract.py --scope Example extractions
lake build Example.PedersenSlice.Bridge
```

The extracted `PedersenCommitment` is `curve25519_dalek::ristretto::RistrettoPoint`, an
opaque external. The hand-written bridge [`TypesExternal.lean`](libs/Example/PedersenSlice/TypesExternal.lean)
identifies it with `ZkSdk.Curve.Point`, so [`Bridge.lean`](libs/Example/PedersenSlice/Bridge.lean)
can prove `PedersenCommitment = ZkSdk.Curve.Point` by `rfl` - the extracted code is typed against
the trusted interface, not fresh axioms. (Generated `Types.lean`/`Funs.lean` are gitignored;
`TypesExternal.lean`, `FunsExternal.lean` and `Bridge.lean` are committed.)

Aeneas can't translate the `H` generator (`LazyLock` + hashing -> closure) or serde
`derive` impls, so extraction starts from the target types rather than the whole module;
see [`docs/m0.md`](docs/m0.md) for the extraction recipe and how this maps onto the M0 steps.

## Lean guardrails

CI runs `lake build` and rejects `native_decide` in the Lean sources. Its Mathlib cache is
keyed on the same import list `fetch-mathlib-cache.sh` derives, so ordinary proof changes reuse
the cache while import changes refresh it. A no-`sorry` rule and the reviewed axiom whitelist
land once the statement skeleton stabilizes; the whitelist is the mechanical form of the
trusted base enumerated in [`docs/zk-sdk-scope.md`](docs/zk-sdk-scope.md).
