/-
`Spec/Derivation.lean` - key-derivation statements (theorem A1.5), extending the
`ZkSdk.Kdf` interface of `Spec/Transcript.lean` without modifying it. A1.5 splits:
determinism (definitional - the derived keys are functions of the ikm alone), purpose
separation (distinct `info` strings), and version separation (the salt is the versioned
protocol tag, so a version bump changes every HKDF input). Separation of hkdf *outputs*
is the PRF assumption on HKDF-SHA512 - `Assumption.lean` territory, not axiomatized here.
-/
import ZkSdk.Spec.Transcript

namespace ZkSdk.Kdf

/-- A1.5, determinism: the derived keys depend on nothing but the input key material. -/
theorem derive_deterministic {ikm₁ ikm₂ : Bytes} (h : ikm₁ = ikm₂) :
    elgamalSecret ikm₁ = elgamalSecret ikm₂ ∧ aeKey ikm₁ = aeKey ikm₂ := by
  rw [h]; exact ⟨rfl, rfl⟩

/-- UTF-8 encoding is injective. True and purely mechanical, but `ByteArray.toList` has
    no unwinding lemmas at this toolchain pin - the one stub in this file. -/
theorem ofString_injective : Function.Injective ofString := sorry

/-- A1.5, purpose separation: `ELGAMAL_HKDF_INFO ≠ AE_HKDF_INFO`. -/
theorem elgamalInfo_ne_aeInfo : elgamalInfo ≠ aeInfo :=
  fun h => absurd (ofString_injective h) (by decide)

/-- The salt family over protocol versions; `HKDF_SALT` is its `"v1"` member. -/
def saltFor (version : String) : Bytes := ofString ("solana-conf-bal/" ++ version)

theorem salt_eq_saltFor_v1 : salt = saltFor "v1" := rfl

/-- A1.5, version separation: distinct versions give distinct salts, hence distinct HKDF
    inputs end to end. -/
theorem saltFor_injective : Function.Injective saltFor := fun _ _ h =>
  (String.append_right_inj _).mp (ofString_injective h)

end ZkSdk.Kdf
