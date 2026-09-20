/-
`Spec/Challenge.lean` - challenge reduction (theorem A1.8), on `Spec/Transcript.lean`.
A1.6 is definitional there (`State` is the absorbed history) and A1.7 is
`validateAndAppendPoint_eq`. A1.8: merlin squeezes 64 bytes, `from_bytes_mod_order_wide`
reduces them mod `ℓ`, and every residue has `⌊2^512/ℓ⌋` or `⌈2^512/ℓ⌉` preimages, so over
uniform input the statistical distance from uniform is below `ℓ/2^512 < 2^-259`.
-/
import ZkSdk.Spec.Transcript
import Mathlib.Data.Int.CardIntervalMod

namespace ZkSdk.Transcript

/-- A1.8, the squeezed scalar: the 64 challenge bytes, little-endian, reduced mod `ℓ`.
    Definitional; that dalek's `from_bytes_mod_order_wide` computes this is a binding for
    the bridge that first needs it. -/
theorem challengeScalar_spec (t : State) (l : Label) :
    (challengeScalar t l).2 = (leNat (challengeOf t l) : ZMod Curve.ell) := rfl

/-- A1.8, equidistribution: every residue mod `ℓ` has `⌊2^512/ℓ⌋` or `⌊2^512/ℓ⌋ + 1`
    preimages among the `2^512` inputs of the wide reduction. -/
theorem wide_reduction_equidistributed (z : ZMod Curve.ell) :
    Nat.count (fun n => (n : ZMod Curve.ell) = z) (2 ^ 512) = 2 ^ 512 / Curve.ell ∨
    Nat.count (fun n => (n : ZMod Curve.ell) = z) (2 ^ 512) = 2 ^ 512 / Curve.ell + 1 := by
  have hp : (fun n : ℕ => (n : ZMod Curve.ell) = z) = (· ≡ z.val [MOD Curve.ell]) := by
    ext n; rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp only [hp, Nat.count_modEq_card (hr := Curve.ell_prime.pos)]
  by_cases h : z.val % Curve.ell < 2 ^ 512 % Curve.ell
  · exact Or.inr (by rw [if_pos h])
  · exact Or.inl (by rw [if_neg h, Nat.add_zero])

end ZkSdk.Transcript
