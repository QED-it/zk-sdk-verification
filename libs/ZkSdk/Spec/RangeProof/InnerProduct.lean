/-
`Spec/RangeProof/InnerProduct.lean` - the inner-product argument of the range proof, the
inner-product part of A3. Target: `RangeProof` (`targets.toml`).

Reference: Bünz, Bootle, Boneh, Poelstra, Wuille, Maxwell, "Bulletproofs: Short Proofs for
Confidential Transactions and More", IEEE S&P 2018 (https://eprint.iacr.org/2017/1066),
section 3: Protocol 2, and its verification as one multi-exponentiation (section 3.1).
Its notation, written additively here: its `gᵃ` is `a·G`, its `u` is `U`.

Statement: `P` commits to two vectors and to their inner product.
- instance: `n = 2^k`, the independent generators `G, H ∈ Pointⁿ` and `U ∈ Point` (no
  discrete-log relation between them is known), and `P ∈ Point`;
- witness: `a, b ∈ Scalarⁿ`;
- relation: `P = ⟨a, G⟩ + ⟨b, H⟩ + ⟨a, b⟩·U`, with `⟨a, G⟩ = Σᵢ aᵢ·Gᵢ` and `⟨a, b⟩ = Σᵢ aᵢ·bᵢ`.

Protocol (the paper's Protocol 2, section 3): `k` rounds, then two scalars. Round `j` runs on
the instance `(G⁽ʲ⁾, H⁽ʲ⁾, U, P⁽ʲ⁾)` and the witness `(a⁽ʲ⁾, b⁽ʲ⁾)`, of length `2m = 2^(k-j)`,
from `(G⁽⁰⁾, H⁽⁰⁾, P⁽⁰⁾, a⁽⁰⁾, b⁽⁰⁾) = (G, H, P, a, b)`. Each vector is split into halves `lo`
and `hi` of length `m`, e.g. `G⁽ʲ⁾_lo` and `G⁽ʲ⁾_hi`:
1. the prover sends `L_j = ⟨a⁽ʲ⁾_lo, G⁽ʲ⁾_hi⟩ + ⟨b⁽ʲ⁾_hi, H⁽ʲ⁾_lo⟩ + ⟨a⁽ʲ⁾_lo, b⁽ʲ⁾_hi⟩·U` and
   `R_j = ⟨a⁽ʲ⁾_hi, G⁽ʲ⁾_lo⟩ + ⟨b⁽ʲ⁾_lo, H⁽ʲ⁾_hi⟩ + ⟨a⁽ʲ⁾_hi, b⁽ʲ⁾_lo⟩·U`;
2. the verifier draws a challenge `x_j ∈ Scalar` uniformly at random and sends it;
3. both fold the instance into round `j+1`'s, of length `m`:
   `G⁽ʲ⁺¹⁾ = x_j⁻¹·G⁽ʲ⁾_lo + x_j·G⁽ʲ⁾_hi`, `H⁽ʲ⁺¹⁾ = x_j·H⁽ʲ⁾_lo + x_j⁻¹·H⁽ʲ⁾_hi`,
   `P⁽ʲ⁺¹⁾ = x_j²·L_j + P⁽ʲ⁾ + x_j⁻²·R_j`, `U` unchanged; the prover folds the witness into
   round `j+1`'s: `a⁽ʲ⁺¹⁾ = x_j·a⁽ʲ⁾_lo + x_j⁻¹·a⁽ʲ⁾_hi`, `b⁽ʲ⁺¹⁾ = x_j⁻¹·b⁽ʲ⁾_lo + x_j·b⁽ʲ⁾_hi`.
After the `k` rounds, the vectors have length 1: the prover sends the scalars `a⁽ᵏ⁾` and `b⁽ᵏ⁾`, and
the verifier checks `P⁽ᵏ⁾ = a⁽ᵏ⁾·G⁽ᵏ⁾ + b⁽ᵏ⁾·H⁽ᵏ⁾ + a⁽ᵏ⁾·b⁽ᵏ⁾·U`.

One multi-exponentiation (section 3.1, the sdk's `verification_scalars`): the verifier starts
from the final check above and writes each of its terms in the original `P`, `G` and `H`:
`P⁽ᵏ⁾ = P + Σ_j (x_j²·L_j + x_j⁻²·R_j)`, `G⁽ᵏ⁾ = Σᵢ sᵢ·Gᵢ` and `H⁽ᵏ⁾ = Σᵢ sᵢ⁻¹·Hᵢ`, where
`sᵢ = Π_j x_j^(±1)`, `+1` when bit `k-1-j` of `i` is 1 and `-1` otherwise (`s`). This gives
`check`: `P + Σ_j (x_j²·L_j + x_j⁻²·R_j) = Σᵢ a⁽ᵏ⁾·sᵢ·Gᵢ + Σᵢ b⁽ᵏ⁾·sᵢ⁻¹·Hᵢ + a⁽ᵏ⁾·b⁽ᵏ⁾·U`.

Non-interactive (Fiat-Shamir): the challenges are drawn from a transcript, which absorbs the
separator `inner-product` with `n` (`innerProductSep`), then per round `L_j` and `R_j`, and
draws `x_j`. The instance is not absorbed here: the range proof absorbed what determines it
before.

Differences from the paper:
- the sdk's verifier rejects an identity `L_j` or `R_j` (`validate_and_append_point`,
  `roundGuard`); the paper does not, and the sdk's prover does not check them, so an honest
  proof may be rejected, with negligible probability: a completeness failure;
- the sdk's challenges may be zero, with negligible probability (the paper draws them from
  `Scalar*`). If one is zero, the sdk sets the inverse of every challenge to zero
  (`Scalar::batch_invert`); `check` does the same (`batchInv`). An honest proof may then be
  rejected: a completeness failure.

Completeness: for nonzero challenges, the honest proof passes `verify` iff it passes
`roundGuard` (`completeness_iff`); it fails only on an identity `L_j` or `R_j` or a zero challenge
(`completeness_failure`).
-/
import ZkSdk.Spec.RangeProof.Vector

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.InnerProduct

open ZkSdk.Curve ZkSdk.Transcript
open ZkSdk.Sigma (PointVec ScalarVec)
open ZkSdk.Vector

/-! ### Instances, witnesses and proofs -/

/-- An instance of length `n = 2^k`: the generators `G`, `H` and `U`, and the commitment `P`. -/
structure Instance (k : ℕ) where
  /-- The generators of `a`. -/
  G : PointVec (2 ^ k)
  /-- The generators of `b`. -/
  H : PointVec (2 ^ k)
  /-- The generator of `⟨a, b⟩`. -/
  U : Point
  /-- The commitment. -/
  P : Point

/-- A witness of length `n = 2^k`: the vectors `a` and `b`. -/
structure Witness (k : ℕ) where
  a : ScalarVec (2 ^ k)
  b : ScalarVec (2 ^ k)

/-- The relation the argument shows: `P = ⟨a, G⟩ + ⟨b, H⟩ + ⟨a, b⟩·U`. -/
def IsInnerProductCommitment {k : ℕ} (X : Instance k) (w : Witness k) : Prop :=
  X.P = ipPoint w.a X.G + ipPoint w.b X.H + ip w.a w.b • X.U

/-- A proof of `k` rounds: `L_j` and `R_j` per round, then the final scalars `a` and `b`. -/
structure Proof (k : ℕ) where
  L : PointVec k
  R : PointVec k
  a : Scalar
  b : Scalar

/-! ### Folding -/

/-- One round's fold of the instance at the challenge `x`, with the round's `L` and `R`. -/
def foldInstance {k : ℕ} (X : Instance (k + 1)) (L R : Point) (x : Scalar) : Instance k where
  G := fun i => x⁻¹ • lo X.G i + x • hi X.G i
  H := fun i => x • lo X.H i + x⁻¹ • hi X.H i
  U := X.U
  P := x ^ 2 • L + X.P + x⁻¹ ^ 2 • R

/-- One round's fold of the witness at the challenge `x`. -/
def foldWitness {k : ℕ} (w : Witness (k + 1)) (x : Scalar) : Witness k where
  a := fun i => x * lo w.a i + x⁻¹ * hi w.a i
  b := fun i => x⁻¹ * lo w.b i + x * hi w.b i

/-- The prover's `L` of a round: `⟨a_lo, G_hi⟩ + ⟨b_hi, H_lo⟩ + ⟨a_lo, b_hi⟩·U`. -/
def roundL {k : ℕ} (X : Instance (k + 1)) (w : Witness (k + 1)) : Point :=
  ipPoint (lo w.a) (hi X.G) + ipPoint (hi w.b) (lo X.H) + ip (lo w.a) (hi w.b) • X.U

/-- The prover's `R` of a round: `⟨a_hi, G_lo⟩ + ⟨b_lo, H_hi⟩ + ⟨a_hi, b_lo⟩·U`. -/
def roundR {k : ℕ} (X : Instance (k + 1)) (w : Witness (k + 1)) : Point :=
  ipPoint (hi w.a) (lo X.G) + ipPoint (lo w.b) (hi X.H) + ip (hi w.a) (lo w.b) • X.U

/-! ### Transcript -/

/-- One round's transcript: absorb `L` and `R`, then draw the challenge `x` (label `u` in the
    sdk). -/
def challengeX (t : State) (L R : Point) : Scalar × State :=
  let t := appendPoint t b!"L" (compress L)
  let t := appendPoint t b!"R" (compress R)
  challengeScalar t b!"u"

/-- The challenges `x_0, ..., x_{k-1}` of a proof's rounds, in order, and the transcript after
    them. -/
def roundChallenges {k : ℕ} (t : State) (L R : PointVec k) : ScalarVec k × State :=
  match k, L, R with
  | 0, _, _ => (![], t)
  | _ + 1, L, R =>
    let (x, t) := challengeX t (L 0) (R 0)
    let (xs, t) := roundChallenges t (Fin.tail L) (Fin.tail R)
    (Fin.cons x xs, t)

/-- The challenges of the proof `π`, from the transcript before the separator. -/
def challenges {k : ℕ} (t : State) (π : Proof k) : ScalarVec k :=
  (roundChallenges (innerProductSep t (2 ^ k)) π.L π.R).1

/-! ### Prover -/

/-- The honest proof of `X` from the witness `w` (Protocol 2), and the transcript after it. -/
def proveRounds {k : ℕ} (t : State) (X : Instance k) (w : Witness k) : Proof k × State :=
  match k, X, w with
  | 0, _, w => (⟨![], ![], w.a 0, w.b 0⟩, t)
  | _ + 1, X, w =>
    let (L, R) := (roundL X w, roundR X w)
    let (x, t) := challengeX t L R
    let (π, t) := proveRounds t (foldInstance X L R x) (foldWitness w x)
    (⟨Fin.cons L π.L, Fin.cons R π.R, π.a, π.b⟩, t)

/-- The honest proof, from the transcript before the separator. -/
def prove {k : ℕ} (t : State) (X : Instance k) (w : Witness k) : Proof k :=
  (proveRounds (innerProductSep t (2 ^ k)) X w).1

/-! ### Verifier -/

/-- `sᵢ = Π_j x_j^(±1)`: `x_j` when bit `k-1-j` of `i` is 1, else `x_j⁻¹`. The coefficient of
    `Gᵢ` in the fully folded `G`. -/
def s {k : ℕ} (x : ScalarVec k) (i : Fin (2 ^ k)) : Scalar :=
  ∏ j : Fin k, if i.val.testBit (k - 1 - j.val) then x j else (x j)⁻¹

/-- On the low half, round 0 contributes `x_0⁻¹` to `sᵢ`: for all `i < 2^k`,
    `s (x_0, xs) i = x_0⁻¹ · s xs i`. -/
theorem s_lo {k : ℕ} (x : Scalar) (xs : ScalarVec k) (i : Fin (2 ^ k)) (h) :
    s (Fin.cons x xs) ⟨i.val, h⟩ = x⁻¹ * s xs i := by
  simp only [s, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  rw [Nat.testBit_lt_two_pow (by simp)]
  simp only [Bool.false_eq_true, ite_false]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show k + 1 - 1 - (j.val + 1) = k - 1 - j.val by omega]

/-- On the high half, round 0 contributes `x_0` to `sᵢ`: for all `i < 2^k`,
    `s (x_0, xs) (i + 2^k) = x_0 · s xs i`. -/
theorem s_hi {k : ℕ} (x : Scalar) (xs : ScalarVec k) (i : Fin (2 ^ k)) (h) :
    s (Fin.cons x xs) ⟨i.val + 2 ^ k, h⟩ = x * s xs i := by
  simp only [s, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ]
  rw [add_comm, show k + 1 - 1 - 0 = k by omega, Nat.testBit_two_pow_add_eq,
    Nat.testBit_lt_two_pow i.2]
  simp only [Bool.not_false, ite_true]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show k + 1 - 1 - (j.val + 1) = k - 1 - j.val by omega,
    Nat.testBit_two_pow_add_gt (by omega)]

/-- The sdk's `x_j⁻¹` (`Scalar::batch_invert`): `(Π_i x_i)⁻¹ · Π_{i ≠ j} x_i`. It is `x_j⁻¹` when
    every challenge is nonzero, as in the paper, whose challenges are drawn from `Scalar*`; once
    one is zero, it is zero for every `j` (`batchInv_of_eq_zero`). Not in the paper: it makes
    `check` match the sdk at a zero challenge. -/
def batchInv {k : ℕ} (x : ScalarVec k) (j : Fin k) : Scalar :=
  (∏ i, x i)⁻¹ * ∏ i ∈ Finset.univ.erase j, x i

/-- For nonzero challenges, as in the paper, `batchInv` is the inverse. -/
theorem batchInv_of_ne_zero {k : ℕ} {x : ScalarVec k} (hx : ∀ j, x j ≠ 0) (j : Fin k) :
    batchInv x j = (x j)⁻¹ := by
  have he : ∏ i ∈ Finset.univ.erase j, x i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hx i
  rw [batchInv, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_inv, mul_assoc,
    inv_mul_cancel₀ he, mul_one]

/-- At a zero challenge, which the paper excludes, `batchInv` is zero for every `j`, as in the
    sdk. -/
theorem batchInv_of_eq_zero {k : ℕ} {x : ScalarVec k} {j₀ : Fin k} (h : x j₀ = 0) (j : Fin k) :
    batchInv x j = 0 := by
  rw [batchInv, Finset.prod_eq_zero (Finset.mem_univ j₀) h, inv_zero, zero_mul]

/-- The verifier's check as one multi-exponentiation (section 3.1):
    `P + Σ_j (x_j²·L_j + x_j⁻²·R_j) = Σᵢ a·sᵢ·Gᵢ + Σᵢ b·sᵢ⁻¹·Hᵢ + a·b·U`, with `x_j⁻¹` as the
    sdk computes it (`batchInv`), to match the sdk at a zero challenge. -/
def check {k : ℕ} (X : Instance k) (π : Proof k) (x : ScalarVec k) : Prop :=
  X.P + ∑ j, (x j ^ 2 • π.L j + batchInv x j ^ 2 • π.R j) =
    ipPoint (fun i => π.a * s x i) X.G + ipPoint (fun i => π.b * (s x i)⁻¹) X.H +
      (π.a * π.b) • X.U

/-- `check` as one point: its left side minus its right side (`check_iff_residue`). The range
    proof batches it with its other check. -/
def residue {k : ℕ} (X : Instance k) (π : Proof k) (x : ScalarVec k) : Point :=
  X.P + ∑ j, (x j ^ 2 • π.L j + batchInv x j ^ 2 • π.R j) -
    (ipPoint (fun i => π.a * s x i) X.G + ipPoint (fun i => π.b * (s x i)⁻¹) X.H +
      (π.a * π.b) • X.U)

/-- `check` holds iff its `residue` is zero. -/
theorem check_iff_residue {k : ℕ} (X : Instance k) (π : Proof k) (x : ScalarVec k) :
    check X π x ↔ residue X π x = 0 :=
  sub_eq_zero.symm

/-- The guard: no `L_j` or `R_j` is the identity (`validate_and_append_point`). -/
def roundGuard {k : ℕ} (π : Proof k) : Prop := ∀ j, π.L j ≠ 0 ∧ π.R j ≠ 0

/-- The verifier, from the transcript before the separator: `roundGuard`, then `check` at the
    challenges. -/
def verify {k : ℕ} (t : State) (X : Instance k) (π : Proof k) : Prop :=
  roundGuard π ∧ check X π (challenges t π)

/-! ### Completeness -/

/-- Folding preserves the relation, at a nonzero challenge. -/
theorem isInnerProductCommitment_fold {k : ℕ} (X : Instance (k + 1)) (w : Witness (k + 1))
    (x : Scalar) (hx : x ≠ 0) (h : IsInnerProductCommitment X w) :
    IsInnerProductCommitment (foldInstance X (roundL X w) (roundR X w) x) (foldWitness w x) := by
  -- The folded vectors, as combinations of halves.
  have hG : (foldInstance X (roundL X w) (roundR X w) x).G = x⁻¹ • lo X.G + x • hi X.G := rfl
  have hH : (foldInstance X (roundL X w) (roundR X w) x).H = x • lo X.H + x⁻¹ • hi X.H := rfl
  have ha : (foldWitness w x).a = x • lo w.a + x⁻¹ • hi w.a := rfl
  have hb : (foldWitness w x).b = x⁻¹ • lo w.b + x • hi w.b := rfl
  unfold IsInnerProductCommitment at *
  rw [hG, hH, ha, hb]
  simp only [foldInstance, roundL, roundR]
  -- Split `P`'s inner products into halves, then expand by linearity.
  rw [h, ipPoint_lo_hi w.a, ipPoint_lo_hi w.b, ip_lo_hi w.a]
  simp only [ipPoint_linear_left, ipPoint_linear_right, ip_linear_left, ip_linear_right]
  -- Compare the coefficients; `x·x⁻¹ = 1` needs `x ≠ 0`.
  match_scalars <;> field_simp
  ring

/-- Checking a proof is checking its last rounds on the instance folded by its first round:
    `check` on `X` with `(L_0, ..., L_k)`, `(R_0, ..., R_k)` and `(x_0, ..., x_k)` is `check` on
    `foldInstance X L_0 R_0 x_0` with `(L_1, ..., L_k)`, `(R_1, ..., R_k)` and `(x_1, ..., x_k)`.
    The challenges are nonzero: `check` inverts them with `batchInv`, `foldInstance` with `x⁻¹`,
    and the two agree only then (`batchInv_of_ne_zero`). -/
theorem check_fold {k : ℕ} (X : Instance (k + 1)) (L R : Point) (x : Scalar) (π : Proof k)
    (xs : ScalarVec k) (hx : x ≠ 0) (hxs : ∀ j, xs j ≠ 0) :
    check (foldInstance X L R x) π xs ↔
      check X ⟨Fin.cons L π.L, Fin.cons R π.R, π.a, π.b⟩ (Fin.cons x xs) := by
  have hxs' : ∀ j, (Fin.cons x xs : ScalarVec (k + 1)) j ≠ 0 := Fin.cases hx hxs
  unfold check
  simp only [batchInv_of_ne_zero hxs, batchInv_of_ne_zero hxs']
  -- Split round 0 off the sum, and the generators into halves.
  rw [Fin.sum_univ_succ, ipPoint, ipPoint, ipPoint, ipPoint, sum_lo_hi (fun i => _ • X.G i),
    sum_lo_hi (fun i => _ • X.H i)]
  -- Round 0's factor in `sᵢ`: `x⁻¹` on the low half, `x` on the high half.
  simp only [foldInstance, lo, hi, s_lo, s_hi, Fin.cons_zero, Fin.cons_succ, smul_add,
    Finset.sum_add_distrib, smul_smul, mul_inv, inv_inv, mul_comm, mul_left_comm]
  -- The same terms on both sides, reordered.
  apply Iff.of_eq
  congr 1
  abel

/-- The honest proof passes `check` at its challenges, when they are nonzero. By induction on the
    rounds: the honest proof of the folded instance passes, and `check_fold` lifts it. -/
theorem check_proveRounds {k : ℕ} (t : State) (X : Instance k) (w : Witness k)
    (h : IsInnerProductCommitment X w)
    (hx : ∀ j, (roundChallenges t (proveRounds t X w).1.L (proveRounds t X w).1.R).1 j ≠ 0) :
    check X (proveRounds t X w).1
      (roundChallenges t (proveRounds t X w).1.L (proveRounds t X w).1.R).1 := by
  induction k generalizing t with
  | zero =>
    -- No round: `check` is the relation at length 1.
    simpa [check, proveRounds, roundChallenges, s, ipPoint, ip, IsInnerProductCommitment] using h
  | succ k ih =>
    simp only [proveRounds, roundChallenges, Fin.tail_cons] at hx ⊢
    -- `x_0 ≠ 0` keeps the folded witness valid; the later challenges are `hx` on `1, ..., k`.
    exact (check_fold _ _ _ _ _ _ (by simpa using hx 0) fun j => by simpa using hx j.succ).mp
      (ih _ _ _ (isInnerProductCommitment_fold X w _ (by simpa using hx 0) h)
        fun j => by simpa using hx j.succ)

/-- A3.2 (inner-product part), completeness: for the honest proof's challenges nonzero, it passes
    `verify` iff it passes `roundGuard`. -/
theorem completeness_iff {k : ℕ} (t : State) (X : Instance k) (w : Witness k)
    (h : IsInnerProductCommitment X w)
    -- Nonzero challenges: the paper draws them from `Scalar*`.
    (hx : ∀ j, challenges t (prove t X w) j ≠ 0) :
    verify t X (prove t X w) ↔ roundGuard (prove t X w) :=
  ⟨fun hv => hv.1, fun hg => ⟨hg, check_proveRounds _ X w h hx⟩⟩

/-- A3.2 (inner-product part), the failure cases: the honest proof fails `verify` only if it fails
    `roundGuard` or a challenge is zero. Not an iff: at a zero challenge it may still pass. -/
theorem completeness_failure {k : ℕ} (t : State) (X : Instance k) (w : Witness k)
    (h : IsInnerProductCommitment X w) :
    ¬ verify t X (prove t X w) →
      ¬ roundGuard (prove t X w) ∨ ∃ j, challenges t (prove t X w) j = 0 := by
  intro hv
  by_contra hc
  push Not at hc
  exact hv ((completeness_iff t X w h hc.2).mpr hc.1)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.InnerProduct.completeness_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.InnerProduct.completeness_iff

/--
info: 'ZkSdk.InnerProduct.completeness_failure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.InnerProduct.completeness_failure

end ZkSdk.InnerProduct
