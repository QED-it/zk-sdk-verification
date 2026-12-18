/-
`Spec/RangeProof/Vector.lean` - the vector operations of the range proof and its inner-product
argument: the inner products `⟨a, b⟩` and `⟨a, G⟩`, and the halves of a vector of length `2^(k+1)`.
-/
import ZkSdk.Spec.Sigma.Protocol

/- `Point` is an axiom: everything on points is noncomputable. -/
noncomputable section

namespace ZkSdk.Vector

open ZkSdk.Curve
open ZkSdk.Sigma (PointVec ScalarVec)

/-- `⟨a, b⟩ = Σᵢ aᵢ·bᵢ`. -/
def ip {n : ℕ} (a b : ScalarVec n) : Scalar := ∑ i, a i * b i

/-- `⟨a, G⟩ = Σᵢ aᵢ·Gᵢ`. -/
def ipPoint {n : ℕ} (a : ScalarVec n) (G : PointVec n) : Point := ∑ i, a i • G i

/-- The low half of a vector of length `2^(k+1)`: `lo v i = v i`, for `i < 2^k`. -/
def lo {α : Type} {k : ℕ} (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v ⟨i, by have := i.2; rw [pow_succ]; omega⟩

/-- The high half of a vector of length `2^(k+1)`: `hi v i = v (i + 2^k)`, for `i < 2^k`. -/
def hi {α : Type} {k : ℕ} (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v ⟨i + 2 ^ k, by have := i.2; rw [pow_succ]; omega⟩

/-- `Σᵢ fᵢ = Σᵢ (lo f)ᵢ + Σᵢ (hi f)ᵢ`. -/
theorem sum_lo_hi {M : Type} [AddCommMonoid M] {k : ℕ} (f : Fin (2 ^ (k + 1)) → M) :
    ∑ i, f i = ∑ i, lo f i + ∑ i, hi f i := by
  have h : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
  rw [← (finCongr h).symm.sum_comp, Fin.sum_univ_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => congr_arg f (Fin.ext ?_)
  simp

/-- `⟨a, G⟩ = ⟨lo a, lo G⟩ + ⟨hi a, hi G⟩`. -/
theorem ipPoint_lo_hi {k : ℕ} (a : ScalarVec (2 ^ (k + 1))) (G : PointVec (2 ^ (k + 1))) :
    ipPoint a G = ipPoint (lo a) (lo G) + ipPoint (hi a) (hi G) := sum_lo_hi _

/-- `⟨a, b⟩ = ⟨lo a, lo b⟩ + ⟨hi a, hi b⟩`. -/
theorem ip_lo_hi {k : ℕ} (a b : ScalarVec (2 ^ (k + 1))) :
    ip a b = ip (lo a) (lo b) + ip (hi a) (hi b) := sum_lo_hi _

/-- `⟨u + v, G⟩ = ⟨u, G⟩ + ⟨v, G⟩`. -/
@[simp] theorem ipPoint_add {n : ℕ} (u v : ScalarVec n) (G : PointVec n) :
    ipPoint (u + v) G = ipPoint u G + ipPoint v G := by
  simp [ipPoint, add_smul, Finset.sum_add_distrib]

/-- `⟨u - v, G⟩ = ⟨u, G⟩ - ⟨v, G⟩`. -/
@[simp] theorem ipPoint_sub {n : ℕ} (u v : ScalarVec n) (G : PointVec n) :
    ipPoint (u - v) G = ipPoint u G - ipPoint v G := by
  simp [ipPoint, sub_smul, Finset.sum_sub_distrib]

/-- `⟨c·u, G⟩ = c·⟨u, G⟩`. -/
@[simp] theorem ipPoint_smul {n : ℕ} (c : Scalar) (u : ScalarVec n) (G : PointVec n) :
    ipPoint (c • u) G = c • ipPoint u G := by
  simp [ipPoint, Finset.smul_sum, smul_smul]

/-- `⟨c·u + d·v, G⟩ = c·⟨u, G⟩ + d·⟨v, G⟩`. -/
theorem ipPoint_linear_left {n : ℕ} (c d : Scalar) (u v : ScalarVec n) (G : PointVec n) :
    ipPoint (c • u + d • v) G = c • ipPoint u G + d • ipPoint v G := by
  simp

/-- `⟨a, c·G + d·G'⟩ = c·⟨a, G⟩ + d·⟨a, G'⟩`. -/
theorem ipPoint_linear_right {n : ℕ} (c d : Scalar) (a : ScalarVec n) (G G' : PointVec n) :
    ipPoint a (c • G + d • G') = c • ipPoint a G + d • ipPoint a G' := by
  simp [ipPoint, smul_add, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, mul_comm]

/-- `⟨c·u + d·v, b⟩ = c·⟨u, b⟩ + d·⟨v, b⟩`. -/
theorem ip_linear_left {n : ℕ} (c d : Scalar) (u v b : ScalarVec n) :
    ip (c • u + d • v) b = c * ip u b + d * ip v b := by
  simp [ip, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

/-- `⟨a, c·u + d·v⟩ = c·⟨a, u⟩ + d·⟨a, v⟩`. -/
theorem ip_linear_right {n : ℕ} (c d : Scalar) (a u v : ScalarVec n) :
    ip a (c • u + d • v) = c * ip a u + d * ip a v := by
  simp [ip, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_left_comm]

end ZkSdk.Vector
