/-
`Spec/Derivation.lean` - key derivation (A1.5). Target: `Derivation`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/encryption/derivation.rs`, on the HKDF-SHA512
interface of `Interface/Kdf.lean`.
-/
import ZkSdk.Interface.Kdf
import ZkSdk.Interface.Curve

/- Everything downstream of the `hkdf` axiom is noncomputable. -/
noncomputable section

namespace ZkSdk.Derivation

/-- `HKDF_SALT` - the protocol identifier, and the version domain separation of A1.5. -/
def salt : Bytes := b!"solana-conf-bal/v1"
/-- `AE_HKDF_INFO`. -/
def aeInfo : Bytes := b!"ae"
/-- `ELGAMAL_HKDF_INFO`. -/
def elgamalInfo : Bytes := b!"elgamal"
/-- `AE_KEY_LEN`. -/
def aeKeyLen : Nat := 16

/-- The ElGamal half of `derive_confidential_keys_from_ikm`: 64 bytes expanded, then
    reduced wide. -/
def elgamalSecret (ikm : Bytes) : Curve.Scalar :=
  Curve.ofBytesWide (Kdf.hkdf salt ikm elgamalInfo Curve.wideLen).1

/-- The AES half of `derive_confidential_keys_from_ikm`: 16 bytes, opaque to this
    development. -/
def aeKey (ikm : Bytes) : Bytes := (Kdf.hkdf salt ikm aeInfo aeKeyLen).1

/-- A1.5, the secret scalar: the 64 expanded bytes, little-endian, reduced mod `ℓ`.
    Definitional. -/
theorem elgamalSecret_spec (ikm : Bytes) :
    elgamalSecret ikm =
      (leNat (Kdf.hkdf salt ikm elgamalInfo Curve.wideLen).1 : ZMod Curve.ell) := rfl

end ZkSdk.Derivation
