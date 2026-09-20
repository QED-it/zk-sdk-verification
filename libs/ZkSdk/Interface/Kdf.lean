/-
`Interface/Kdf.lean` - the axiomatized HKDF-SHA512 key-derivation function (RFC 5869).

The HKDF half of the transcript interface of `docs/zk-sdk-scope.md` - not a sponge and not
sha3, but the same kind of trusted, differentially-tested hash. What the sdk derives with
it is `Spec/Derivation.lean` (A1.5).

The in-scope sha3 uses at pin `baecd1c` are elsewhere, and neither is modeled here:

* the Pedersen `H` generator (`Sha3_512` hash-to-point), which lives in
  `Interface/Curve.lean`;
* the Bulletproofs `GeneratorsChain` (`Shake256`, `range_proof/generators.rs`), reachable
  from `RangeProof::verify` through `RangeProofGens::new`. The `RangeProof` extraction
  currently axiomatizes it as raw `sha3`/`digest` externals (`sha3.Shake256Core`,
  `sha3.Shake256ReaderCore`, the `digest` API). Which trusted interface that chain belongs
  to is a Step-7 classification, deliberately not settled here.

(`elgamal.rs` also carries a `#[deprecated]` `Sha3_512` KDF, on the owner-side provisioning
path and unreachable from any `verify`.)
-/
import ZkSdk.Bytes

namespace ZkSdk.Kdf

/-- HKDF-SHA512 as `Extract(salt, ikm)` then `Expand(info, len)`, collapsed into the one
    deterministic function the sdk actually calls. That distinct inputs give distinct
    outputs is the PRF assumption on HKDF-SHA512, assumed rather than proven. -/
axiom hkdf : (salt ikm info : Bytes) → (len : Nat) → Bytes

end ZkSdk.Kdf
