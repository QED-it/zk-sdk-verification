/-
`Spec/Pedersen.lean` - Pedersen commitments (A1.1, A1.2). Target: `Pedersen`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/encryption/pedersen.rs`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code will be proven. In the Aeneas model of that source:

  * `PedersenCommitment := RistrettoPoint` (here `ZkSdk.Curve.Point`);
  * `PedersenOpening := Scalar` (here `ZkSdk.Curve.Scalar`);
  * `Pedersen::with` translates to an opaque axiom, its body dereferencing the `LazyLock`
    static `H` and calling `multiscalar_mul` over `G, H`, all outside Aeneas's subset. The
    refinement `with x r = commit x r` is therefore a proof obligation against this spec
    (a curve-boundary assumption), not something the model gives.

The algebraic content that does not depend on that opaque body - the additive
homomorphism, half of A1.1 - is proven here, no `sorry`.
-/
import ZkSdk.Interface.Curve
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

namespace ZkSdk.Pedersen

open ZkSdk.Curve

/-- Pedersen commitment: `commit(x, r) = x·G + r·H`. -/
noncomputable def commit (x r : Scalar) : Point := x • G + r • H

/-- A1.1, the acceptance predicate: `c` commits to value `x` with opening `r`. -/
def IsCommitment (c : Point) (x r : Scalar) : Prop := c = commit x r

/-- A1.1, correctness: `commit` produces exactly `x·G + r·H`. Definitional. -/
theorem commit_eq (x r : Scalar) : commit x r = x • G + r • H := rfl

/-- A1.1, additive homomorphism: the commitment to a sum, under the summed openings, is
    the sum of the commitments (balance arithmetic). Holds from the module laws of
    `Interface/Curve.lean` alone. -/
theorem commit_add (x₁ r₁ x₂ r₂ : Scalar) :
    commit x₁ r₁ + commit x₂ r₂ = commit (x₁ + x₂) (r₁ + r₂) := by
  simp only [commit, add_smul]
  abel

/-- `commit_add` in predicate form: summing two commitments commits to the summed value
    and opening. -/
theorem IsCommitment.add {c₁ c₂ : Point} {x₁ r₁ x₂ r₂ : Scalar}
    (h₁ : IsCommitment c₁ x₁ r₁) (h₂ : IsCommitment c₂ x₂ r₂) :
    IsCommitment (c₁ + c₂) (x₁ + x₂) (r₁ + r₂) := by
  simp only [IsCommitment] at *
  subst h₁ h₂
  exact commit_add x₁ r₁ x₂ r₂

/-- Subtractive counterpart of `commit_add`, for ciphertext subtraction (A1.4). -/
theorem commit_sub (x₁ r₁ x₂ r₂ : Scalar) :
    commit x₁ r₁ - commit x₂ r₂ = commit (x₁ - x₂) (r₁ - r₂) := by
  simp only [commit, sub_smul]
  abel

/-! ### A1.2 - binding

`dlog_of_binding_break` is the reduction, from `smulG_injective` alone: one commitment with
two openings yields `log_G H`. `binding` is the usable form, and the only place
`Curve.H_has_no_dlog` enters. -/

/-- A1.2, the reduction: a binding break yields the discrete log of `H` base `G`. -/
theorem dlog_of_binding_break {x₁ r₁ x₂ r₂ : Scalar}
    (h : commit x₁ r₁ = commit x₂ r₂) (hne : (x₁, r₁) ≠ (x₂, r₂)) : ∃ d : Scalar, H = d • G := by
  simp only [commit] at h
  by_cases hr : r₁ = r₂
  · subst hr
    have hG : (x₁ - x₂) • G = (0 : Scalar) • G := by
      rw [zero_smul]; linear_combination (norm := module) h
    exact (hne (by rw [sub_eq_zero.mp (smulG_injective hG)])).elim
  · have hH : (r₁ - r₂) • H = (x₂ - x₁) • G := by linear_combination (norm := module) h
    exact ⟨(r₁ - r₂)⁻¹ * (x₂ - x₁),
      by rw [← inv_smul_smul₀ (sub_ne_zero.mpr hr) H, hH, smul_smul]⟩

/-- A1.2, binding: with `H`'s discrete log unknown, a commitment determines its value and
    opening. -/
theorem binding {c : Point} {x₁ r₁ x₂ r₂ : Scalar}
    (h₁ : IsCommitment c x₁ r₁) (h₂ : IsCommitment c x₂ r₂) : x₁ = x₂ ∧ r₁ = r₂ := by
  by_contra hne
  obtain ⟨d, hd⟩ := dlog_of_binding_break (h₁.symm.trans h₂) (by simpa using hne)
  exact H_has_no_dlog d hd

end ZkSdk.Pedersen
