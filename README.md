# ct-verification
Lean 4 proofs of Confidential Transfer integrity for Solana Token-2022: no inflation, conservation, correct gating.

## Layout

- `docs/` — proposal and plans (`docs/full-proposal.md`, `docs/m0-plan.md`).
- `repos.lock` + `scripts/fetch-repos.sh` — pinned, shallow checkouts of the source
  under verification (`zk-elgamal-proof`, `token-2022`) and the verification toolchain
  (`aeneas`, `charon`) into `vendor/` (gitignored).
- `scripts/setup-toolchain.sh` — builds Charon + Aeneas from those pinned commits.
- `verification/` — the Lean 4 proof package (`lakefile.toml`, `lean-toolchain`).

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
