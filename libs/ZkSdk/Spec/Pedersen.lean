/-
`Spec/Pedersen.lean` - Pedersen commitments (A1.1, A1.2). Target: `Pedersen`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/encryption/pedersen.rs`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code is proven. In the Aeneas model of that source:

  * `PedersenCommitment := RistrettoPoint` (here `ZkSdk.Curve.Point`);
  * `PedersenOpening := Scalar` (here `ZkSdk.Curve.Scalar`);
  * `Pedersen::with` is `multiscalar_mul [x, r] [G, *H]`, with `G` and `*H` bound in
    `Model/CommonFunsExternal.lean` and `multiscalar_mul` in `Model/Pedersen/FunsExternal.lean`.

`Bridge/Pedersen.lean` proves the refinements to this spec: `Pedersen::with` and
`Pedersen::new` are `commit`, and the commitment operations are the point operations.

A1.1's algebraic content - the additive, subtractive and scalar homomorphisms - is proven
here, no `sorry`.
A1.2, binding, is proven as a reduction: two openings of one commitment to distinct values
give `log_G H`.
-/
import ZkSdk.Interface.Curve
import Mathlib.Tactic.Abel

namespace ZkSdk.Pedersen

open ZkSdk.Curve

/-- Pedersen commitment: `commit(x, r) = x·G + r·H`. -/
noncomputable def commit (x r : Scalar) : Point := x • G + r • H

/-- A1.1, the acceptance predicate: `c` commits to value `x` with opening `r`. -/
def IsCommitment (c : Point) (x r : Scalar) : Prop := c = commit x r

/-- A1.1, additive homomorphism: the commitment to a sum, under the summed openings, is
    the sum of the commitments (balance arithmetic). Holds from the module laws of
    `Interface/Curve.lean` alone. -/
theorem commit_add (x₁ r₁ x₂ r₂ : Scalar) :
    commit x₁ r₁ + commit x₂ r₂ = commit (x₁ + x₂) (r₁ + r₂) := by
  simp only [commit, add_smul]
  abel

/-- A1.1, subtractive homomorphism: the commitment to a difference, under the subtracted
    openings, is the difference of the commitments. -/
theorem commit_sub (x₁ r₁ x₂ r₂ : Scalar) :
    commit x₁ r₁ - commit x₂ r₂ = commit (x₁ - x₂) (r₁ - r₂) := by
  simp only [commit, sub_smul]
  abel

/-- A1.1, scalar homomorphism: `k` times a commitment is the commitment to `k·x` under the
    opening `k·r`. -/
theorem commit_smul (k x r : Scalar) : k • commit x r = commit (k * x) (k * r) := by
  simp only [commit, smul_add, smul_smul]

/-- A1.2, Pedersen binding reduces to discrete log between `G` and `H`.
    Two openings of one commitment to distinct values give `log_G H` explicitly. -/
theorem pedersen_binding_reduction {c : Point} {x r x' r' : Scalar}
    (h : IsCommitment c x r) (h' : IsCommitment c x' r') (hne : x ≠ x') :
    r ≠ r' ∧ H = ((x' - x) / (r - r')) • G := by
  -- `h` and `h'` open the same `c`: `x • G + r • H = x' • G + r' • H`.
  have hc : x • G + r • H = x' • G + r' • H := by
    simp only [IsCommitment, commit] at h h'
    rw [← h, ← h']
  -- Part 1, `r ≠ r'`: if `r = r'`, subtracting `r • H` from both sides of `hc` gives
  -- `x • G = x' • G`, so `x = x'` by `smulG_injective`, contradicting `hne`.
  have hr : r ≠ r' := by
    intro hrr
    have hG : x • G = x' • G := by
      rw [hrr] at hc
      exact add_right_cancel hc
    exact hne (smulG_injective hG)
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
info: 'ZkSdk.Pedersen.commit_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Pedersen.commit_add

/--
info: 'ZkSdk.Pedersen.commit_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Pedersen.commit_sub

/--
info: 'ZkSdk.Pedersen.commit_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Pedersen.commit_smul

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
