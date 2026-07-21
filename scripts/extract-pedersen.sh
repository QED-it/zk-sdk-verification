#!/usr/bin/env bash
# Regenerate the Aeneas model of the zk-sdk Pedersen slice into verification/SolanaZkSdk/.
#
# Emits Types.lean, Funs.lean, TypesExternal_Template.lean (all gitignored). The
# hand-written bridge SolanaZkSdk/TypesExternal.lean (which fills the template against
# CtVerification.Spec.Curve), the entry SolanaZkSdk.lean, and Bridge.lean are NOT touched.
#
# We start only from the two Pedersen types (not the whole module): whole-module traversal
# force-enqueues the `H` LazyLock generator (a closure → "arrow type" Aeneas rejects) and
# the serde derive impls. Starting from the types reaches neither, so extraction is clean.
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
ZK="$ROOT/vendor/zk-elgamal-proof"
DEST="$ROOT/verification/SolanaZkSdk"
CHARON="$ROOT/vendor/charon/bin/charon"
AENEAS="$ROOT/vendor/aeneas/bin/aeneas"

export PATH="$HOME/.cargo/bin:$HOME/.elan/bin:$PATH"
[ "$(uname -s)" = Darwin ] && command -v brew >/dev/null 2>&1 && export PATH="$(brew --prefix)/bin:$PATH"
eval "$(opam env --switch=ct-verification 2>/dev/null)" || true

mkdir -p "$DEST"
cd "$ZK/zk-sdk"
# -- --locked: the crate graph must resolve exactly as the committed Cargo.lock
"$CHARON" cargo --preset=aeneas \
  --start-from 'crate::encryption::pedersen::PedersenCommitment' \
  --start-from 'crate::encryption::pedersen::PedersenOpening' \
  -- --locked
"$AENEAS" -backend lean -split-files "$ZK/solana_zk_sdk.llbc" -dest "$DEST"

echo "regenerated $DEST/{Types,Funs,TypesExternal_Template}.lean"
echo "hand-written bridge SolanaZkSdk/TypesExternal.lean is left untouched"
