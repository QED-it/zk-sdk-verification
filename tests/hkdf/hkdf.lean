-- HKDF differential test, Lean half: `Kdf.hkdf` (`Interface/Kdf.lean`) on the sdk's
-- derivations, with lean-crypto-hash's SHA-512 in place of the `sha512` axiom.
import ZkSdk.Spec.Derivation
import Crypto.SHA2.Core
set_option autoImplicit false
open ZkSdk ZkSdk.Kdf ZkSdk.Derivation Crypto.Hash.Internal

/-- lean-crypto-hash's SHA-512, as a `Hash`.
    `Crypto.Hash.digest .sha512` does not build on our newer Lean: it uses a deprecated lemma.
    So this uses `Crypto.SHA2.Core` directly. -/
def sha512Test : Hash := fun b =>
  -- Compute SHA-512 from the initial state `H0`: 8 words of 64 bits.
  let ws := (SHA512.hashWith ⟨b.toArray⟩ SHA512.H0).toList
  -- Convert each word to 8 bytes (big-endian).
  let d := ws.flatMap fun w => (List.range 8).reverse.map fun i => (w >>> (8 * i).toUInt64).toUInt8
  -- Return `d`, with a proof that it is 64 bytes.
  ⟨d, by simp [d, ws, sha512OutLen]⟩

def hex (b : Bytes) : String :=
  -- 256 + x has 3 hex digits; drop the leading 1 to zero-pad
  String.ofList (b.flatMap fun x => (Nat.toDigits 16 (256 + x.toNat)).tail)

/-- The ikms to test, each with a name to print. -/
def ikms : List (String × Bytes) :=
  -- `iota n` is `0x00, 0x01, ...` (mod 256) on `n` bytes.
  let iota n := (List.range n).map (·.toUInt8)
  -- `test_derive_confidential_keys_from_ikm_known_vector`: a 64-byte signature of 0x42.
  [("0x42*64", .replicate 64 0x42)] ++
  -- Bounds (`MINIMUM_IKM_LEN`, `MAXIMUM_IKM_LEN`), and 64: a signature or a BIP39 seed.
  [32, 64, 65535].map (fun n => (s!"iota {n}", iota n))

#eval show IO Unit from do
  for (name, ikm) in ikms do
    -- The sdk's two derivations under `HKDF_SALT`: the AE key and the wide ElGamal secret.
    -- Then Expand over 2 and 16 blocks, and past its 255-block bound (`none`).
    for (info, len) in [(aeInfo, aeKeyLen), (elgamalInfo, Curve.wideLen),
        (aeInfo, 65), (aeInfo, 1000), (aeInfo, 255 * 64 + 1)] do
      let out := match hkdf saltV1 ikm info len sha512Test with
        | some o => hex o.1
        | none => "none"
      IO.println s!"ikm={name} info={hex info} len={len}: {out}"
