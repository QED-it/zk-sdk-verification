/-
`Spec/Pedersen.lean` - the Pedersen commitment specification (theorem A1.1).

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

end ZkSdk.Pedersen
