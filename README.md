# ct-verification
Lean 4 proofs of Confidential Transfer integrity for Solana Token-2022: no inflation, conservation, correct gating.

## Layout

- [`docs/`](docs/) - proposal and plans ([`docs/full-proposal.md`](docs/full-proposal.md), [`docs/m0.md`](docs/m0.md)).
- [`repos.lock`](repos.lock) + [`scripts/fetch-repos.sh`](scripts/fetch-repos.sh) - pinned, shallow checkouts of the source
  under verification (`zk-elgamal-proof`, `token-2022`) and the verification toolchain
  (`aeneas`, `charon`) into `vendor/` (gitignored); downloads are sha256-verified and the
  committed [`patches/`](patches/) (host-build fixes, rationale in `docs/m0.md`) are applied on checkout.
- [`scripts/setup-toolchain.sh`](scripts/setup-toolchain.sh) - builds Charon + Aeneas from those pinned commits.
- [`verification/`](verification/) - the Lean 4 proof package ([`lakefile.toml`](verification/lakefile.toml), [`lean-toolchain`](verification/lean-toolchain)).

## Setup

Works on macOS and Linux. Prerequisites, installed once:

- `rustup` - provides Charon's pinned Rust nightly automatically.
- `elan` - Lean toolchain manager (installs Lean v4.31.0, pinned by `verification/lean-toolchain`).
- `opam` (2.5+) - OCaml package manager for Aeneas; setup creates a dedicated
  `ct-verification` switch (OCaml 5.3.0) whose only repository is a pinned
  opam-repository commit, so the resolved package set cannot drift.
- GNU `make` >= 4 - the default `make` on Linux; on macOS `brew install make` provides `gmake`.

System libraries (e.g. `gmp` for zarith) are installed automatically by opam through
your platform's package manager. Then build the toolchain from the pinned commits:

```sh
./scripts/setup-toolchain.sh
```

This fetches `vendor/`, installs Aeneas's opam deps, builds `vendor/charon/bin/charon`
and `vendor/aeneas/bin/aeneas`.

## Example: Pedersen commitment (A1.1)

A worked slice: extracted code, the spec it feeds, and the bridge tying them together.

**Spec.** Committed under [`verification/CtVerification/Spec/`](verification/CtVerification/Spec/):
[`Curve.lean`](verification/CtVerification/Spec/Curve.lean) axiomatizes the Ristretto group; [`Pedersen.lean`](verification/CtVerification/Spec/Pedersen.lean) states
`commit(x,r) = x*G + r*H` and proves the additive homomorphism. Build and inspect the
trust surface:

```sh
cd verification
lake exe cache get   # first time only: fetch the Mathlib v4.31.0 olean cache
lake build           # builds the spec (default target)
```

**Extraction + bridge.** Translate the Pedersen types from the pinned source and check
they connect to the spec's curve interface:

```sh
./scripts/extract-pedersen.sh          # Charon + Aeneas -> verification/SolanaZkSdk/{Types,Funs}.lean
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

To run both full codebases through the pipeline and regenerate the translation-gap
inventory, use [`scripts/extract-full.sh`](scripts/extract-full.sh); the findings are
summarized under "Full-run gap inventory" in [`docs/m0.md`](docs/m0.md).
