/-
`Spec/Pedersen.lean` - Pedersen commitments (A1.1, A1.2). Target: `Pedersen`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/encryption/pedersen.rs`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code will be proven. In the Aeneas model of that source:

  * `PedersenCommitment := RistrettoPoint` (here `ZkSdk.Curve.Point`);
  * `PedersenOpening := Scalar` (here `ZkSdk.Curve.Scalar`);
  * `Pedersen::with` translates to `multiscalar_mul [x, r] [G, *H]`. The refinement
    `with x r = commit x r` is `Bridge/Pedersen.lean`'s `with_eq_commit` (and `with_add` for
    `Add`), over the curve bindings: `G` and `*H` in `Model/CommonFunsExternal.lean`,
    `multiscalar_mul` in `Model/Pedersen/FunsExternal.lean`.

The algebraic content - the additive homomorphism, half of A1.1 - is proven here, no `sorry`.
A1.2, binding, is proven as a reduction: two openings of one commitment give `log_G H`.
-/
import ZkSdk.Interface.Curve
import Mathlib.Tactic.Abel

namespace ZkSdk.Pedersen

open ZkSdk.Curve

/-- Pedersen commitment: `commit(x, r) = x·G + r·H`. -/
noncomputable def commit (x r : Scalar) : Point := x • G + r • H

/-- A1.1, the acceptance predicate: `c` commits to value `x` with opening `r`. -/
def IsCommitment (c : Point) (x r : Scalar) : Prop := c = commit x r

/-- Definitional restatement of `commit`. -/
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

/-- A1.2, Pedersen binding reduces to discrete log between `G` and `H`.
    Two distinct openings of one commitment give `log_G H` explicitly. -/
theorem pedersen_binding_reduction {c : Point} {x r x' r' : Scalar}
    (h : IsCommitment c x r) (h' : IsCommitment c x' r') (hne : (x, r) ≠ (x', r')) :
    r ≠ r' ∧ H = ((x' - x) / (r - r')) • G := by
  -- `h` and `h'` open the same `c`: `x • G + r • H = x' • G + r' • H`.
  have hc : x • G + r • H = x' • G + r' • H := by
    simp only [IsCommitment, commit] at h h'
    rw [← h, ← h']
  -- Part 1, `r ≠ r'`: if `r = r'`, subtracting `r • H` from both sides of `hc` gives
  -- `x • G = x' • G`, so `x = x'` by `smulG_injective`: equal openings, contradicting `hne`.
  have hr : r ≠ r' := by
    intro hrr
    have hG : x • G = x' • G := by
      rw [hrr] at hc
      exact add_right_cancel hc
    have hxx : x = x' := smulG_injective hG
    exact hne (by rw [hxx, hrr])
  -- Part 2, `H = ((x' - x) / (r - r')) • G`: rearranging `hc` gives
  -- `(r - r') • H = (x' - x) • G`; apply `(r - r')⁻¹ •` to both sides, as `r - r' ≠ 0`
  -- by part 1.
  have hH : (r - r') • H = (x' - x) • G := by
    rw [sub_smul, sub_smul, sub_eq_sub_iff_add_eq_add, add_comm]
    exact hc
  have hdiv : (r - r')⁻¹ • (r - r') • H = (r - r')⁻¹ • (x' - x) • G := by
    rw [hH]
  rw [inv_smul_smul₀ (sub_ne_zero.mpr hr), smul_smul, ← div_eq_inv_mul] at hdiv
  exact ⟨hr, hdiv⟩

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.Pedersen.pedersen_binding_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 G_ne_zero,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Pedersen.pedersen_binding_reduction

end ZkSdk.Pedersen
