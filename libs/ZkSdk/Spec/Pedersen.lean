/-
`Spec/Pedersen.lean` - the Pedersen commitment specification (theorems A1.1, A1.2).

This is the *protocol-math* spec (derived from the design, not from the Rust), against
which the extracted code will be proven. In the Aeneas model of `zk-sdk/src/encryption/pedersen.rs`:
  * `PedersenCommitment := RistrettoPoint`   (here `ZkSdk.Curve.Point`)
  * `PedersenOpening    := Scalar`           (here `ZkSdk.Curve.Scalar`)
  * `Pedersen::with` translates to an *opaque axiom* - its body dereferences the
    `LazyLock` static `H` and calls `multiscalar_mul` over `G, H`, all outside Aeneas's
    subset. The refinement `with x r = commit x r` is thus a proof obligation against
    this spec (a curve-boundary assumption), not something the model gives us for free.

Depth (b): the spec is stated, and the algebraic content that does not depend on the
opaque body - the additive homomorphism, half of A1.1 - is *proven* here (no `sorry`).
-/
import ZkSdk.Spec.Curve
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace ZkSdk.Pedersen

open ZkSdk.Curve

/-- Pedersen commitment: `commit(x, r) = x·G + r·H`. -/
noncomputable def commit (x r : Scalar) : Point := x • G + r • H

/-- A1.1 acceptance predicate: `c` is the Pedersen commitment to value `x` with opening `r`. -/
def IsCommitment (c : Point) (x r : Scalar) : Prop := c = commit x r

/-- `commit` produces exactly `x·G + r·H` (the definitional half of `pedersen_correct`). -/
theorem commit_eq (x r : Scalar) : commit x r = x • G + r • H := rfl

/-- **Additive homomorphism** (part of A1.1): the commitment to a sum, under the summed
    openings, is the sum of the commitments. This is the property callers rely on to add
    encrypted balances, and it holds purely from the module laws of `Spec/Curve.lean`. -/
theorem commit_add (x₁ r₁ x₂ r₂ : Scalar) :
    commit x₁ r₁ + commit x₂ r₂ = commit (x₁ + x₂) (r₁ + r₂) := by
  simp only [commit, add_smul]
  abel

/-- Corollary in predicate form: summing two commitments yields a commitment to the
    summed value and opening. -/
theorem IsCommitment.add {c₁ c₂ : Point} {x₁ r₁ x₂ r₂ : Scalar}
    (h₁ : IsCommitment c₁ x₁ r₁) (h₂ : IsCommitment c₂ x₂ r₂) :
    IsCommitment (c₁ + c₂) (x₁ + x₂) (r₁ + r₂) := by
  simp only [IsCommitment] at *
  subst h₁ h₂
  exact commit_add x₁ r₁ x₂ r₂

/-- Subtractive counterpart of `commit_add`; what ciphertext subtraction (A1.4) rides on. -/
theorem commit_sub (x₁ r₁ x₂ r₂ : Scalar) :
    commit x₁ r₁ - commit x₂ r₂ = commit (x₁ - x₂) (r₁ - r₂) := by
  simp only [commit, sub_smul]
  abel

/-! ### A1.2 - binding

Two halves. `dlog_of_binding_break` is the literal reduction of the theorem's name,
axiom-free: whoever exhibits one commitment with two openings computes `log_G H` (or
shows `G = 0`, absurd for the real basepoint). `binding` is the usable form, resting on
the `Curve.G_H_independent` assumption. -/

/-- A1.2, the reduction: a binding break yields the discrete log of `H` base `G`. -/
theorem dlog_of_binding_break {x₁ r₁ x₂ r₂ : Scalar}
    (h : commit x₁ r₁ = commit x₂ r₂) (hne : (x₁, r₁) ≠ (x₂, r₂)) :
    (∃ d : Scalar, H = d • G) ∨ G = 0 := by
  simp only [commit] at h
  by_cases hr : r₁ = r₂
  · subst hr
    have hx : x₁ ≠ x₂ := fun hx => hne (by rw [hx])
    right
    have hG : (x₁ - x₂) • G = 0 := by linear_combination (norm := module) h
    rw [← inv_smul_smul₀ (sub_ne_zero.mpr hx) G, hG, smul_zero]
  · left
    have hH : (r₁ - r₂) • H = (x₂ - x₁) • G := by linear_combination (norm := module) h
    exact ⟨(r₁ - r₂)⁻¹ * (x₂ - x₁),
      by rw [← inv_smul_smul₀ (sub_ne_zero.mpr hr) H, hH, smul_smul]⟩

/-- **A1.2 binding**: under discrete-log independence of `G` and `H`, a commitment
    determines its value and opening. -/
theorem binding {c : Point} {x₁ r₁ x₂ r₂ : Scalar}
    (h₁ : IsCommitment c x₁ r₁) (h₂ : IsCommitment c x₂ r₂) : x₁ = x₂ ∧ r₁ = r₂ := by
  have e : commit x₁ r₁ = commit x₂ r₂ := h₁.symm.trans h₂
  simp only [commit] at e
  have h0 : (x₁ - x₂) • G + (r₁ - r₂) • H = 0 := by linear_combination (norm := module) e
  obtain ⟨hx, hr⟩ := G_H_independent _ _ h0
  exact ⟨sub_eq_zero.mp hx, sub_eq_zero.mp hr⟩

end ZkSdk.Pedersen
