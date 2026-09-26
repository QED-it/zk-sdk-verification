/-
`Spec/Derivation.lean` - key derivation (A1.5). Target: `Derivation`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/encryption/derivation.rs`, on the HKDF-SHA512
interface of `Interface/Kdf.lean`.

A1.5 splits into determinism (definitional: the keys are functions of the ikm), purpose
separation (distinct `info` strings) and version separation (the salt is the versioned
protocol tag, so a version bump changes every HKDF input).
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

/-- The ElGamal half of `derive_confidential_keys_from_ikm`: 64 bytes expanded, then
    reduced wide. -/
def elgamalSecret (ikm : Bytes) : Curve.Scalar :=
  Curve.ofBytesWide (Kdf.hkdf salt ikm elgamalInfo 64)

/-- The AES half of `derive_confidential_keys_from_ikm`: 16 bytes, opaque to this
    development beyond its length. -/
def aeKey (ikm : Bytes) : Bytes := Kdf.hkdf salt ikm aeInfo 16

/-- A1.5, the secret scalar: the 64 expanded bytes, little-endian, reduced mod `ℓ`.
    Definitional. -/
theorem elgamalSecret_spec (ikm : Bytes) :
    elgamalSecret ikm = (leNat (Kdf.hkdf salt ikm elgamalInfo 64) : ZMod Curve.ell) := rfl

/-- A1.5, determinism: the derived keys depend on the input key material alone. -/
theorem derive_deterministic {ikm₁ ikm₂ : Bytes} (h : ikm₁ = ikm₂) :
    elgamalSecret ikm₁ = elgamalSecret ikm₂ ∧ aeKey ikm₁ = aeKey ikm₂ := h ▸ ⟨rfl, rfl⟩

/-- A1.5, purpose separation: `ELGAMAL_HKDF_INFO ≠ AE_HKDF_INFO`. -/
theorem elgamalInfo_ne_aeInfo : elgamalInfo ≠ aeInfo := by decide

/-- The salt family over protocol versions. -/
def saltFor (version : Bytes) : Bytes := b!"solana-conf-bal/" ++ version

/-- `HKDF_SALT` is the family's `v1` member. -/
theorem salt_eq_saltFor_v1 : salt = saltFor b!"v1" := rfl

/-- A1.5, version separation: distinct versions give distinct salts. -/
theorem saltFor_injective : Function.Injective saltFor := fun _ _ h => List.append_cancel_left h

end ZkSdk.Derivation
