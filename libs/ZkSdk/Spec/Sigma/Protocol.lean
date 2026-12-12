/-
`Spec/Sigma/Protocol.lean` - the sigma protocol shared by the A2 proofs.

Setting: `Scalar = ℤ/ℓℤ` with `ℓ` prime (`ell`), and `Point` the Ristretto group, of order `ℓ`,
written additively; `a·P` is the scalar multiplication of `P : Point` by `a : Scalar`.

A sigma protocol proves knowledge of a witness satisfying linear constraints:
- instance `X ∈ Pointⁿ`: points `X_0, ..., X_{n-1}`, public;
- witness `s ∈ Scalarᵏ`: scalars `s_0, ..., s_{k-1}`, known to the prover only;
- constraints: `lhs(X, s) = rhs(X)` in `Pointᵐ`, with `lhs(X, ·) : Scalarᵏ → Pointᵐ` linear and
  `rhs(X) ∈ Pointᵐ`. Both can also depend on fixed public points (e.g. `H`).

Interactive protocol:
1. The prover draws nonces `y ∈ Scalarᵏ` uniformly at random and sends the commitments
   `Y = lhs(X, y) ∈ Pointᵐ`.
2. The verifier draws a challenge `c ∈ Scalar` uniformly at random and sends it.
3. The prover sends the responses `z = c·s + y ∈ Scalarᵏ`.
4. The verifier checks `lhs(X, z) = c·rhs(X) + Y` in `Pointᵐ`. An honest proof passes since
   `lhs` is linear in its second argument: `lhs(X, z) = c·lhs(X, s) + lhs(X, y) = c·rhs(X) + Y`.

Batching: step 4 is replaced by one check. Let `E = lhs(X, z) - c·rhs(X) - Y ∈ Pointᵐ`, so that the
`m` constraints are `Eᵢ = 0`. The verifier draws a second challenge `w ∈ Scalar` uniformly at
random and checks their linear combination `Σᵢ wⁱ·Eᵢ = 0` in `Point`.

Non-interactive (Fiat-Shamir): the challenges are drawn from a transcript instead of by the
verifier. Points and scalars are absorbed as their 32-byte encodings (`compress` for points).
`prove` and `verify` start after the instance `X`: each spec first absorbs all of it
(`absorbContext`) through a `Context`, whose `absorbs_instance` checks every point is listed.
1. The transcript absorbs the protocol's domain separator, then its handle count if any
   (`handles`).
2. It absorbs the commitments `Y_0, ..., Y_{m-1}`, each under its label.
3. The challenge `c ∈ Scalar` is drawn from it.
4. It absorbs the responses `z_0, ..., z_{k-1}`, each under its label.
5. The challenge `w ∈ Scalar` is drawn from it.

Reference: Krenn-Orru, "Proposal: Sigma-protocols" (ZKProof), section 4.1, "Basic
Sigma-Protocols in Prime-Order Groups"
(https://docs.zkproof.org/pages/standards/accepted-workshop4/proposal-sigma.pdf).

`completeness`, `batch_complete` and `batch_correct` are the properties every A2 proof built on
`Protocol` inherits (A2.1-A2.5, A2.8; A2.6 through A2.4's and A2.5's). A2.8 skips steps 4-5: its
check still fits, as `batch` ignores `w` at `m = 1`, but its final transcript is not
`challengeCAndW`'s.
-/
import ZkSdk.Spec.Transcript
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Probability.Distributions.Uniform

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.Sigma

open ZkSdk.Curve ZkSdk.Transcript

/-- `n` points: `Pointⁿ`. -/
abbrev PointVec (n : ℕ) := Fin n → Point

/-- `k` scalars: `Scalarᵏ`. -/
abbrev ScalarVec (k : ℕ) := Fin k → Scalar

/-- Proves that an `lhs` written componentwise, e.g. `fun X s => ![s 0 • X 0, s 0 • X 2]`, is
    linear in `s`: the default proof of `Protocol.lhs_linear`. -/
macro "linear_lhs" : tactic => `(tactic| (
  intro X; constructor <;> intros <;> ext i <;> fin_cases i <;>
    simp [add_smul, mul_smul, smul_add] <;> module))

/-- What a transcript reads of a protocol with `k` responses and `m` commitments: its separator
    and labels. Apart from `Protocol`, which is not computable, so the difftests can run it. -/
structure Labels (k m : ℕ) where
  /-- The proof-type name of the domain separator, absorbed under `dom-sep` (`appendDomSep`). -/
  sep : Bytes
  /-- The handle count, absorbed under `handles` after `sep`: validity proofs only
      (`validitySep`). -/
  handles : Option Nat := none
  /-- Each commitment's label. -/
  commitmentLabels : Fin m → Label
  /-- Each response's label. -/
  responseLabels : Fin k → Label

/-- A sigma protocol with an instance of `n` points, a witness of `k` scalars and `m`
    constraints. -/
structure Protocol (n k m : ℕ) extends Labels k m where
  /-- The left-hand sides of the constraints, `lhs(X, s)`. -/
  lhs : PointVec n → ScalarVec k → PointVec m
  /-- `lhs(X, s)` is linear in `s`, required for `completeness`. -/
  lhs_linear : ∀ X, IsLinearMap Scalar (lhs X) := by linear_lhs
  /-- The right-hand sides of the constraints, `rhs(X)`. -/
  rhs : PointVec n → PointVec m

/-- A proof: the commitments `Y` and the responses `z`. -/
structure Proof (k m : ℕ) where
  /-- The commitments, one per constraint. -/
  Y : PointVec m
  /-- The responses, one per witness scalar. -/
  z : ScalarVec k

/-- A point as a transcript absorbs it: its 32-byte encoding. -/
def pointBytes (P : Point) : Bytes := cpBytes (compress P)

/-! ### Instance absorption -/

/-- A context: how a transcript absorbs the instance, one message per entry, its label, then the
    listed points' encodings concatenated. -/
structure Context (n : ℕ) where
  /-- The messages: each one's label and the instance points it concatenates. -/
  entries : List (Label × List (Fin n))
  /-- Every instance point is absorbed: it is listed in some entry, so the challenges depend on
      the whole instance. Proven by `decide` for a concrete context. -/
  absorbs_instance : ∀ i : Fin n, ∃ e ∈ entries, i ∈ e.2 := by decide

/-- The default absorption of the instance `X`, as the context lists it. -/
def absorbContext {n : ℕ} (context : Context n) (X : PointVec n) (t : State) : State :=
  context.entries.foldl (fun t e => absorb t e.1 (e.2.flatMap fun i => pointBytes (X i))) t

/-- The constraints `Eᵢ = 0` checked as one at the challenge `w`: `Σᵢ wⁱ·Eᵢ`. -/
def batch {m : ℕ} (w : Scalar) (E : PointVec m) : Point := ∑ i : Fin m, w ^ i.val • E i

namespace Protocol

variable {n k m : ℕ} (P : Protocol n k m)

/-! ### Transcript -/

/-- The challenge `c`, and the transcript after it, from a transcript that has absorbed the
    instance. -/
def challengeC (t : State) (Y : PointVec m) : Scalar × State :=
  -- Absorb the domain separator, then the handle count if any.
  let t := appendDomSep t P.sep
  let t := match P.handles with
    | none => t
    | some h => absorbU64 t handlesLabel h
  -- Absorb the commitments.
  let t := (List.finRange m).foldl
    (fun t i => appendPoint t (P.commitmentLabels i) (compress (Y i))) t
  -- Draw the challenge `c`.
  challengeScalar t b!"c"

/-- The challenges `c` and `w`, and the transcript after them. -/
def challengeCAndW (t : State) (Y : PointVec m) (z : ScalarVec k) :
    Scalar × Scalar × State :=
  -- Absorb the domain separator and the commitments, and draw `c`.
  let (c, t) := P.challengeC t Y
  -- Absorb the responses.
  let t := (List.finRange k).foldl (fun t j => appendScalar t (P.responseLabels j) (z j)) t
  -- Draw the challenge `w`.
  (c, challengeScalar t b!"w")

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witness `s` and the nonces `y`: commit to `Y = lhs(X, y)`,
    draw `c`, answer `z = c·s + y`. -/
def prove (t : State) (X : PointVec n) (s y : ScalarVec k) : Proof k m :=
  let Y := P.lhs X y
  ⟨Y, (P.challengeC t Y).1 • s + y⟩

/-- The verifier: draw `c`, then `w` after the responses, and check the batched constraints
    at `w`. -/
def verify (t : State) (X : PointVec n) (π : Proof k m) : Prop :=
  let (c, w, _) := P.challengeCAndW t π.Y π.z
  batch w (P.lhs X π.z - (c • P.rhs X + π.Y)) = 0

end Protocol

/-! ### Properties -/

/-- Batching completeness: when `lhs(X, z) = c·rhs(X) + Y`, the batched check passes for every
    `w`. -/
theorem batch_complete {n k m : ℕ} (P : Protocol n k m) (X : PointVec n) (Y : PointVec m)
    (c : Scalar) (z : ScalarVec k) (h : P.lhs X z = c • P.rhs X + Y) (w : Scalar) :
    batch w (P.lhs X z - (c • P.rhs X + Y)) = 0 := by
  simp [h, batch]

/-- Completeness: for a witness `s` of `X` (`lhs(X, s) = rhs(X)`), the honest proof verifies. -/
theorem completeness {n k m : ℕ} (P : Protocol n k m) (t : State) (X : PointVec n)
    (s y : ScalarVec k) (hs : P.lhs X s = P.rhs X) : P.verify t X (P.prove t X s y) := by
  have hl := P.lhs_linear X
  simp only [Protocol.verify, Protocol.challengeCAndW]
  exact batch_complete P X _ _ _ (by simp [Protocol.prove, hl.map_add, hl.map_smul, hs]) _

open Polynomial in
/-- For `E = (E_0, ..., E_{m-1}) ∈ Pointᵐ` not all zero, at most `m - 1` scalars `w` satisfy
    `Σᵢ wⁱ·Eᵢ = 0`: they are roots of the nonzero polynomial `Σᵢ Eᵢ·Tⁱ`, of degree at most
    `m - 1` (Schwartz-Zippel, one variable). -/
theorem schwartz_zippel_point {m : ℕ} (E : PointVec m) (hE : E ≠ 0) :
    (Finset.univ.filter fun w : Scalar => ∑ i : Fin m, w ^ i.val • E i = 0).card ≤ m - 1 := by
  -- Read `X` as the polynomial indeterminate here (`T` above), not an instance.
  -- Map points to scalars by a linear `f` with `f(Eⱼ) ≠ 0`, for some `Eⱼ ≠ 0`.
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hE
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero Scalar hj
  -- Define `p = Σᵢ f(Eᵢ)·Tⁱ`, nonzero since its coefficient `j` is `f(Eⱼ)`.
  let p : Scalar[X] := ∑ i : Fin m, C (f (E i)) * X ^ i.val
  have hp : p ≠ 0 := fun h0 => hf (by
    simpa [p, finsetSum_coeff, Fin.val_inj] using congrArg (·.coeff j) h0)
  -- Show each `w` with `Σᵢ wⁱ·Eᵢ = 0` is a root of `p`: `p(w) = f(Σᵢ wⁱ·Eᵢ) = f(0) = 0`.
  have hroots := card_le_degree_of_subset_roots (p := p)
    (Z := Finset.univ.filter fun w : Scalar => ∑ i : Fin m, w ^ i.val • E i = 0) fun w hw => by
      rw [Finset.filter_val, Multiset.mem_filter] at hw
      rw [mem_roots hp, IsRoot.def, ← map_zero f, ← hw.2]
      simp only [p, eval_finsetSum, map_sum, map_smul, eval_mul, eval_C, eval_pow, eval_X,
        smul_eq_mul, mul_comm]
  -- Conclude: `p` has degree below `m`, hence at most `m - 1` roots.
  have := (natDegree_lt_iff_degree_lt hp).mpr (degree_sum_fin_lt _)
  omega

/-- Batching correctness: when `lhs(X, z) ≠ c·rhs(X) + Y`, the batched check passes for at most
    `m - 1` of the `ℓ` values of `w`. In `verify`, `Y`, `c` and `z` are fixed before `w` is
    drawn. -/
theorem batch_correct {n k m : ℕ} (P : Protocol n k m) (X : PointVec n) (Y : PointVec m)
    (c : Scalar) (z : ScalarVec k) (h : P.lhs X z ≠ c • P.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar => batch w (P.lhs X z - (c • P.rhs X + Y)) = 0).card
      ≤ m - 1 :=
  schwartz_zippel_point _ fun h0 => h (sub_eq_zero.mp h0)

/-! ### Uniform nonces -/

/-- The scalars `y` drawn uniformly, nonces (A2.7: also its simulated challenge and responses):
    the uniform distribution on `n` scalars. The sdk's `random_nonces` and `Scalar::random` are
    assumed to draw from it, an idealization: each scalar is 64 `OsRng` bytes mod `ℓ`, within
    `2^-260` of uniform (A1.8; trusted base, `docs/zk-sdk-scope.md`). -/
noncomputable def uniformNonces (n : ℕ) : MeasureTheory.Measure (ScalarVec n) :=
  MeasureTheory.Measure.uniformOfFinset Finset.univ

/-- `uniformNonces n` is a probability distribution, so the bounds on it are not vacuous:
    `uniformOfFinset` alone does not ensure it (on an empty set it is the zero measure). -/
instance uniformNonces_isProbabilityMeasure (n : ℕ) :
    MeasureTheory.IsProbabilityMeasure (uniformNonces n) := by
  classical
  constructor
  rw [uniformNonces, MeasureTheory.Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true]
  exact ENNReal.div_self (by simp [ell_prime.ne_zero]) (by simp)

open scoped ENNReal in
/-- `j` points linear in uniform nonces `y` are each zero with probability `≤ 1/ℓ`, so one of
    them is with probability `≤ j/ℓ`. The points are `f(y)` at the indices `checked`, with `f`
    linear and each nonzero for some `y` (`h`). -/
theorem linear_zero_prob {k m j : ℕ} (f : ScalarVec k → PointVec m) (hf : IsLinearMap Scalar f)
    (checked : Fin j → Fin m) (h : ∀ i, ∃ y, f y (checked i) ≠ 0) :
    uniformNonces k {y | ∃ i, f y (checked i) = 0} ≤ j / (ell : ℝ≥0∞) := by
  classical
  -- Union bound over the `j` events `f(y)_{checked i} = 0`, of probability `≤ 1/ℓ` each.
  rw [Set.ofPred_exists]
  refine (MeasureTheory.measure_iUnion_fintype_le _ _).trans <|
    (Finset.sum_le_sum fun i _ => ?_).trans_eq
      (by simp [div_eq_mul_inv] : ∑ _i : Fin j, (ell : ℝ≥0∞)⁻¹ = _)
  -- With `Y = f(·)_{checked i}` and `Y(y₀) ≠ 0`, `(y, a) ↦ y + a·y₀` is injective on
  -- `{Y = 0} × Scalar`, as `Y(y + a·y₀) = a·Y(y₀)` gives `a`: `|{Y = 0}|·ℓ ≤ ℓᵏ`.
  obtain ⟨y₀, h₀⟩ := h i
  have hcard := Finset.card_le_card_of_injOn
    (s := (Finset.univ.filter fun y => f y (checked i) = 0) ×ˢ (Finset.univ : Finset Scalar))
    (t := (Finset.univ : Finset (ScalarVec k))) (fun p => p.1 + p.2 • y₀) (fun _ _ => by simp)
    fun ⟨y, a⟩ hy ⟨y', a'⟩ hy' he => by
      simp at hy hy'
      have ha := congrFun (congrArg f he) (checked i)
      simp only [hf.map_add, hf.map_smul, Pi.add_apply, Pi.smul_apply, hy, hy', zero_add] at ha
      obtain rfl := smul_left_injective Scalar h₀ ha
      simpa using he
  rw [Finset.card_product, Finset.card_univ, show Fintype.card Scalar = ell from ZMod.card ell]
    at hcard
  rw [uniformNonces, MeasureTheory.Measure.uniformOfFinset_apply, ENNReal.le_inv_iff_mul_le,
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul, ← Nat.cast_mul]; exact Nat.cast_le.mpr hcard)

open scoped ENNReal in
/-- The commitment guard rejects an honest proof with probability `≤ j/ℓ`, for uniform nonces.
    The guard checks `j` of the commitments `Y = lhs(X, y)`, at the indices `checked` (`id`: all).
    Each checked `Y` is linear in `y` and nonzero for some `y` (`h`), so zero with probability
    `≤ 1/ℓ` (`linear_zero_prob`); a union bound over the `j` gives `j/ℓ`. -/
theorem commitment_zero_prob {n k m j : ℕ} (P : Protocol n k m) (X : PointVec n)
    (checked : Fin j → Fin m) (h : ∀ i, ∃ y, P.lhs X y (checked i) ≠ 0) :
    uniformNonces k {y | ∃ i, P.lhs X y (checked i) = 0} ≤ j / (ell : ℝ≥0∞) :=
  linear_zero_prob (P.lhs X) (P.lhs_linear X) checked h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.Sigma.batch_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Sigma.batch_complete

/--
info: 'ZkSdk.Sigma.completeness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs in #print axioms ZkSdk.Sigma.completeness

/--
info: 'ZkSdk.Sigma.schwartz_zippel_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Sigma.schwartz_zippel_point

/--
info: 'ZkSdk.Sigma.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Sigma.batch_correct

/--
info: 'ZkSdk.Sigma.commitment_zero_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Sigma.commitment_zero_prob

/--
info: 'ZkSdk.Sigma.linear_zero_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.Sigma.linear_zero_prob

/--
info: 'ZkSdk.Sigma.uniformNonces_isProbabilityMeasure' depends on axioms: [propext,
 Classical.choice, Quot.sound, ell_prime]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Sigma.uniformNonces_isProbabilityMeasure

end ZkSdk.Sigma
