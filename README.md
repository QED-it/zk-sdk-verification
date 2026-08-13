# ct-verification

Lean 4 proofs of Confidential Transfer integrity for Solana Token-2022: no inflation, conservation, correct gating.

## Pipeline

The Rust under verification is *translated* to Lean, not re-modelled by hand: Charon lowers
Rust to LLBC (borrows made explicit), Aeneas turns LLBC into pure Lean functions. The theorems
are therefore about the source, and re-running the pipeline on a new commit re-derives the
model instead of inviting drift. Whatever falls outside Aeneas's supported subset is not
silently lost — it surfaces as a named hole, and each hole is resolved on the record:

![Charon/Aeneas gap-resolution chain](docs/charon_aeneas_gap_resolution_chain.png)

*Axiomatized* items assert properties with no body, backed by differential testing against
reference vectors; *hand-modelled* items get a Lean definition plus a refinement obligation
back to the source. The complete classification is the M0 Step 2 deliverable, frozen with the
Solana team before proof work begins, so the trust surface is a reviewed artifact rather than
a residue.

Two things make that work in practice.

**The boundary is chosen up front.** Extraction starts from named items (Charon's
`--start-from`) with the curve and runtime crates left opaque, so the cut lands at a clean type
seam: `RistrettoPoint` stays an opaque type that `Spec/Curve.lean` can axiomatize as a group,
and each target's LLBC stays small enough for Aeneas. Those selections currently live in the
per-target extraction scripts; they are intended to become one committed scope file
(`verification/scope.toml`) frozen alongside the gap classification.

**The holes come named.** Aeneas's `-split-files` emits `TypesExternal_Template.lean` /
`FunsExternal_Template.lean` listing exactly what to supply. Filling them against the trusted
interface types the generated model against `Spec/Curve.lean` rather than against fresh,
disconnected axioms — the Pedersen example below walks that path end to end.

**Both halves of the CT path enter the same way.** They ship very differently: token-2022's
`confidential_transfer{,_fee,_mint_burn}` extensions are compiled to sBPF and deployed on-chain,
while the zk-sdk verifiers are compiled natively into the validator as the ZK ElGamal Proof
builtin and never see sBPF. The on-chain side links only the pod types and proof-data encodings,
not the verifiers, so that encoding is the seam binding the two halves. Both enter the pipeline
as Rust source, upstream of either compiler — which is why the compilers stay named assumptions
rather than something the proofs cross.

```
       token-2022                       zk-elgamal-proof
 confidential_transfer*                 zk-sdk verifiers
    process_transfer,             twisted ElGamal, Pedersen, etc.
  process_withdraw, etc.             native in the validator
 sBPF, deployed on-chain              (builtin, never sBPF)
            │                                   │
            │        shared pod types +         │
            │       proof-data encodings        │
            └─────────────────┬─────────────────┘
                              ▼
                       scope selection
        named items in; curve + runtime crates opaque
                              │
                              │  charon
                              ▼
                            LLBC
                              │  aeneas
                              ▼
            ┌─────────────────┴─────────────────┐
            ▼                                   ▼
  Types.lean, Funs.lean        {Types,Funs}External_Template.lean
   the extracted model                   the named holes
            │                                   │
            │                    ┌──────────────┴──────────────┐
            │                    ▼                             ▼
            │               axiomatized                  hand-modelled
            │           properties, no body            Lean definition +
            │           differential-tested          refinement obligation
            │                    └──────────────┬──────────────┘
            │                                   ▼
            │                       {Types,Funs}External.lean
            │             filled against the trusted interface
            │                                   │
            │                                   ▼
            │                         Spec/{Curve,..}.lean
            │                          trusted interfaces
            │                                   │
            └─────────────────┬─────────────────┘
                              ▼
                  Bridge.lean, Spec/*.lean
            extracted model  =  trusted interface
          kernel-checked; the theorems build on it
```

## Layout

- [`docs/`](docs/) - proposal and plans ([`docs/full-proposal.md`](docs/full-proposal.md), [`docs/m0.md`](docs/m0.md)).
- [`repos.lock`](repos.lock) + [`scripts/fetch-repos.sh`](scripts/fetch-repos.sh) - pinned, shallow checkouts of the source
  under verification (`zk-elgamal-proof`, `token-2022`) and the verification toolchain
  (`aeneas`, `charon`) into `vendor/` (gitignored); downloads are sha256-verified and the
  committed [`patches/`](patches/) (host-build fixes, rationale in `docs/m0.md`) are applied on checkout.
- [`scripts/setup-toolchain.sh`](scripts/setup-toolchain.sh) - builds the translator binaries (Charon + Aeneas) from those pinned commits.
- [`scripts/setup-verification.sh`](scripts/setup-verification.sh) - warms the Lean side: fetches the Mathlib olean
  cache, compiles the Aeneas Lean library once, builds the spec. After this, `lake build` is fast.
- [`verification/`](verification/) - the Lean 4 proof package ([`lakefile.toml`](verification/lakefile.toml), [`lean-toolchain`](verification/lean-toolchain)).
- [`verification/scopes/`](verification/scopes/) - one TOML per extraction: which crates, modules and items Charon translates, and which theorems each target claims. Field reference in [`verification/scopes/README.md`](verification/scopes/README.md).
- [`scripts/extract.py`](scripts/extract.py) + [`scripts/gap_report.py`](scripts/gap_report.py) - run one scope through Charon + Aeneas, then inventory what did not translate.
- `extractions/` (gitignored - optional) - work dir output root; one subdirectory per scope.
- `docs/gaps/` (gitignored) - gap translation reports published per scope by a complete run.

## Setup

Works on macOS and Linux. Prerequisites, installed once:

- `rustup` - provides Charon's pinned Rust nightly automatically.
- `elan` - Lean toolchain manager (installs Lean v4.31.0, pinned by `verification/lean-toolchain`).
- `opam` (2.5+) - OCaml package manager for Aeneas; setup creates a dedicated
  `ct-verification` switch (OCaml 5.3.0) whose only repository is a pinned
  opam-repository commit, so the resolved package set cannot drift.
- GNU `make` >= 4 - the default `make` on Linux; on macOS `brew install make` provides `gmake`.
- `python` >= 3.11+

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

## Extraction scopes

An extraction is one file in `verification/scopes/`. Each is self-contained - no
inheritance between them - so the file you are reading is the whole story for the
targets it declares.

```sh
python scripts/extract.py --list-scopes                          # what exists
python scripts/extract.py --scope NAME extractions               # run one
python scripts/extract.py --scope NAME --only TARGET extractions # one target of it
python scripts/extract.py --scope NAME --dry-run                 # validate, no toolchain needed
```

Each run writes its models, logs and a `GAPS.md` + `summary.tsv` inventory under
`extractions/NAME/`; a complete run also publishes the inventory to `docs/gaps/NAME.md`.
[`scripts/gap_report.py`](scripts/gap_report.py) regenerates that report from a finished
output directory, without re-extracting:

```sh
python scripts/gap_report.py extractions/NAME
```

## Example: Pedersen commitment (A1.1)

A worked slice: extracted code, the spec it feeds, and the bridge tying them together.

**Spec.** Committed under [`verification/CtVerification/Spec/`](verification/CtVerification/Spec/):
[`Curve.lean`](verification/CtVerification/Spec/Curve.lean) axiomatizes the Ristretto group; [`Pedersen.lean`](verification/CtVerification/Spec/Pedersen.lean) states
`commit(x,r) = x*G + r*H` and proves the additive homomorphism. `scripts/setup-verification.sh`
already built these (the default `lake build` target); open them to inspect the trust surface.

**Extraction + bridge.** From the repo root, translate the Pedersen types from the pinned
source and check they connect to the spec's curve interface:

```sh
python scripts/extract.py --scope zksdk-pedersen extractions
cd verification && lake build SolanaZkSdk.Bridge
```

The extracted `PedersenCommitment` is `curve25519_dalek::ristretto::RistrettoPoint`, an
opaque external. The hand-written bridge [`SolanaZkSdk/TypesExternal.lean`](verification/SolanaZkSdk/TypesExternal.lean) identifies
it with `CT.Curve.Point`, so [`SolanaZkSdk/Bridge.lean`](verification/SolanaZkSdk/Bridge.lean) can prove
`PedersenCommitment = CT.Curve.Point` by `rfl` - the extracted code is typed against the
trusted interface, not fresh axioms. (Generated `Types.lean`/`Funs.lean` are gitignored;
`TypesExternal.lean` and `Bridge.lean` are committed.)

Aeneas can't translate the `H` generator (`LazyLock` + hashing -> closure) or serde
`derive` impls, so extraction starts from the target types rather than the whole module;
see [`docs/m0.md`](docs/m0.md) for the extraction recipe and how this maps onto the M0 steps.

## Lean guardrails

CI runs `lake build` and rejects `native_decide` in the Lean sources, over the zk-sdk
scope only. Its Mathlib cache is keyed on the same import list `fetch-mathlib-cache.sh`
derives, so ordinary proof changes reuse the cache while import changes refresh it.
