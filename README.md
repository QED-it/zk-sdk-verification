# ct-verification
Lean 4 proofs of Confidential Transfer integrity for Solana Token-2022: no inflation, conservation, correct gating.

## Layout

- [`docs/`](docs/) — proposal and plans ([`docs/full-proposal.md`](docs/full-proposal.md), [`docs/m0.md`](docs/m0.md)).
- [`repos.lock`](repos.lock) + [`scripts/fetch-repos.sh`](scripts/fetch-repos.sh) — pinned, shallow checkouts of the source
  under verification (`zk-elgamal-proof`, `token-2022`) and the verification toolchain
  (`aeneas`, `charon`) into `vendor/` (gitignored).
- [`scripts/setup-toolchain.sh`](scripts/setup-toolchain.sh) — builds Charon + Aeneas from those pinned commits.
- [`verification/`](verification/) — the Lean 4 proof package ([`lakefile.toml`](verification/lakefile.toml), [`lean-toolchain`](verification/lean-toolchain)).

## Setup

Works on macOS and Linux. Prerequisites, installed once:

- `rustup` — provides Charon's pinned Rust nightly automatically.
- `elan` — Lean toolchain manager (installs Lean v4.31.0, pinned by `verification/lean-toolchain`).
- `opam` (2.5+) — OCaml package manager for Aeneas; uses an OCaml 5.3.0 switch.
- GNU `make` ≥ 4 — the default `make` on Linux; on macOS `brew install make` provides `gmake`.

System libraries (e.g. `gmp` for zarith) are installed automatically by opam through
your platform's package manager. Then build the toolchain from the pinned commits:

```sh
./scripts/setup-toolchain.sh
```

This fetches `vendor/`, installs Aeneas's opam deps, builds `vendor/charon/bin/charon`
and `vendor/aeneas/bin/aeneas`.

## Example: Pedersen commitment (A1.1)

A worked slice of the pipeline and the spec it feeds. Extract the Pedersen module from
the pinned `zk-elgamal-proof` source and translate it to Lean:

```sh
cd vendor/zk-elgamal-proof/zk-sdk
../../charon/bin/charon cargo --preset=aeneas --start-from crate::encryption::pedersen
../../aeneas/bin/aeneas -backend lean solana_zk_sdk.llbc -dest /tmp/out
```

This shows the type aliases (`PedersenCommitment := RistrettoPoint`,
`PedersenOpening := Scalar`) and the commitment homomorphism translating to opaque
`RistrettoPoint` addition. `Pedersen::with` comes out as an opaque axiom (its body uses
the `LazyLock` `H` static and `multiscalar_mul`, outside Aeneas's subset) — the
curve-arithmetic boundary the axiomatized interface exists to cover.

The corresponding spec is committed under [`verification/CtVerification/Spec/`](verification/CtVerification/Spec/):
[`Curve.lean`](verification/CtVerification/Spec/Curve.lean) axiomatizes the Ristretto group, and [`Pedersen.lean`](verification/CtVerification/Spec/Pedersen.lean) states
`commit(x,r) = x·G + r·H` and proves the additive homomorphism. Build and inspect the
trust surface:

```sh
cd verification
lake exe cache get   # first time only: fetch the Mathlib v4.31.0 olean cache
lake build
```

See [`docs/m0.md`](docs/m0.md) for how this maps onto the M0 steps.
