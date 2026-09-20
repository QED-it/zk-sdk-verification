/-
`Spec/Derivation.lean` - key derivation (theorem A1.5), on the `ZkSdk.Kdf` interface of
`Spec/Transcript.lean`. A1.5 splits into determinism (definitional: the keys are functions
of the ikm), purpose separation (distinct `info` strings) and version separation (the salt
is the versioned protocol tag, so a version bump changes every HKDF input). That distinct
inputs give distinct *outputs* is the PRF assumption on HKDF-SHA512, assumed rather than
proven here.
-/
import ZkSdk.Spec.Transcript

namespace ZkSdk.Kdf

/-- A1.5, determinism: the derived keys depend on the input key material alone. -/
theorem derive_deterministic {ikm₁ ikm₂ : Bytes} (h : ikm₁ = ikm₂) :
    elgamalSecret ikm₁ = elgamalSecret ikm₂ ∧ aeKey ikm₁ = aeKey ikm₂ := h ▸ ⟨rfl, rfl⟩

/-- A1.5, purpose separation: `ELGAMAL_HKDF_INFO ≠ AE_HKDF_INFO`. -/
theorem elgamalInfo_ne_aeInfo : elgamalInfo ≠ aeInfo := by decide

/-- The salt family over protocol versions; `HKDF_SALT` is its `b!"v1"` member. -/
def saltFor (version : Bytes) : Bytes := b!"solana-conf-bal/" ++ version

theorem salt_eq_saltFor_v1 : salt = saltFor b!"v1" := rfl

/-- A1.5, version separation: distinct versions give distinct salts. -/
theorem saltFor_injective : Function.Injective saltFor := fun _ _ h => List.append_cancel_left h

end ZkSdk.Kdf
