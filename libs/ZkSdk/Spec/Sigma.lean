/-
`Spec/Sigma.lean` - the sigma protocol shared by the A2 proofs.

Setting: `Scalar = ℤ/ℓℤ` with `ℓ` prime (`ell`), and `Point` the Ristretto group, of order `ℓ`,
written additively; `a·P` is the scalar multiplication of `P : Point` by `a : Scalar`.

A sigma protocol proves knowledge of a witness satisfying linear equations:
- instance `X ∈ Pointⁿ`: points `X_0, ..., X_{n-1}`, public;
- witness `w ∈ Scalarᵏ`: scalars `w_0, ..., w_{k-1}`, known to the prover only;
- equations: `lhs(w) = rhs` in `Pointᵐ`, with `lhs : Scalarᵏ → Pointᵐ` linear and
  `rhs ∈ Pointᵐ`. Both depend on `X` and public points `H` and `G`, left implicit below.

Interactive protocol:
1. The prover draws nonces `y ∈ Scalarᵏ` uniformly at random and sends the commitments
   `Y = lhs(y) ∈ Pointᵐ`.
2. The verifier draws a challenge `c ∈ Scalar` uniformly at random and sends it.
3. The prover sends the responses `z = c·w + y ∈ Scalarᵏ`.
4. The verifier checks `lhs(z) = c·rhs + Y` in `Pointᵐ`. An honest proof passes since `lhs` is
   linear: `lhs(z) = c·lhs(w) + lhs(y) = c·rhs + Y`.

Batching: step 4 is replaced by one check. The verifier draws a second challenge `u ∈ Scalar`
uniformly at random and checks `Σᵢ uⁱ·Eᵢ = 0` in `Point`, a linear combination of the `m`
equations `Eᵢ = 0`, where `E = lhs(z) - c·rhs - Y ∈ Pointᵐ`.

Non-interactive (Fiat-Shamir): the challenges are drawn from a transcript instead of by the
verifier. Points are absorbed as their 32-byte encodings (`compress`), scalars as theirs.
1. The transcript absorbs the instance `X`, then the protocol's domain separator.
2. It absorbs the commitments `Y_0, ..., Y_{m-1}`.
3. The challenge `c ∈ Scalar` is drawn from it.
4. It absorbs the responses `z_0, ..., z_{k-1}`.
5. The challenge `u ∈ Scalar` is drawn from it.

Reference: Krenn-Orru, "Proposal: Sigma-protocols" (ZKProof), section 4.1, "Basic
Sigma-Protocols in Prime-Order Groups"
(https://docs.zkproof.org/pages/standards/accepted-workshop4/proposal-sigma.pdf).

`completeness` and `batchCorrect` are the properties every A2 proof inherits.
-/
import ZkSdk.Spec.Transcript
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.Sigma

open ZkSdk.Curve ZkSdk.Transcript

/-- Public inputs: `n` points. -/
abbrev Instance (n : ℕ) := Fin n → Point

/-- Private inputs: `k` scalars. -/
abbrev Witness (k : ℕ) := Fin k → Scalar

/-- A sigma protocol with an instance of `n` points, a witness of `k` scalars and `m`
    equations. -/
structure Protocol (n k m : ℕ) where
  /-- The left-hand sides of the equations, linear in the witness. -/
  lhs : Instance n → Witness k →ₗ[Scalar] (Fin m → Point)
  /-- The right-hand sides of the equations. -/
  rhs : Instance n → Fin m → Point
  /-- The proof's domain separator. -/
  sep : Bytes
  /-- The instance as the transcript absorbs it: one message per label, the encodings of the
      listed points concatenated. -/
  context : List (Label × List (Fin n))
  /-- Each commitment's label. -/
  commitmentLabels : Fin m → Label
  /-- Each response's label. -/
  responseLabels : Fin k → Label

/-- A proof: one commitment per equation, one response per witness scalar. -/
structure Proof (k m : ℕ) where
  Y : Fin m → Point
  z : Witness k

/-- A point as a transcript absorbs it: its 32-byte encoding. -/
def pointBytes (P : Point) : Bytes := cpBytes (compress P)

/-- The equations `Eᵢ = 0` checked as one at the challenge `u`: `Σᵢ uⁱ·Eᵢ`. -/
def batch {m : ℕ} (u : Scalar) (E : Fin m → Point) : Point := ∑ i : Fin m, u ^ i.val • E i

namespace Protocol

variable {n k m : ℕ} (P : Protocol n k m)

/-! ### Transcript -/

/-- The challenge `c`, and the transcript after it. -/
def challengeC (t : State) (X : Instance n) (Y : Fin m → Point) : Scalar × State :=
  -- Absorb the instance.
  let t := P.context.foldl (fun t b => absorb t b.1 (b.2.flatMap fun i => pointBytes (X i))) t
  -- Absorb the domain separator.
  let t := appendDomSep t P.sep
  -- Absorb the commitments.
  let t := (List.finRange m).foldl
    (fun t i => appendPoint t (P.commitmentLabels i) (compress (Y i))) t
  -- Draw the challenge `c`.
  challengeScalar t b!"c"

/-- The challenges `c` and `u`, and the transcript after them. -/
def challengeCAndU (t : State) (X : Instance n) (Y : Fin m → Point) (z : Witness k) :
    Scalar × Scalar × State :=
  -- Absorb the instance, the domain separator and the commitments, and draw `c`.
  let (c, t) := P.challengeC t X Y
  -- Absorb the responses.
  let t := (List.finRange k).foldl (fun t j => appendScalar t (P.responseLabels j) (z j)) t
  -- Draw the challenge `u`.
  (c, challengeScalar t b!"w")

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witness `w` and the nonce `y`: commit to `Y = lhs(y)`,
    draw `c`, answer `z = c·w + y`. -/
def prove (t : State) (X : Instance n) (w y : Witness k) : Proof k m :=
  let Y := P.lhs X y
  ⟨Y, (P.challengeC t X Y).1 • w + y⟩

/-- The verifier: draw `c`, then `u` after the responses, and check the batched equations
    at `u`. -/
def verify (t : State) (X : Instance n) (π : Proof k m) : Prop :=
  let (c, u, _) := P.challengeCAndU t X π.Y π.z
  batch u (P.lhs X π.z - (c • P.rhs X + π.Y)) = 0

end Protocol

/-! ### Properties -/

/-- Completeness: for a witness, the honest proof verifies. -/
theorem completeness {n k m : ℕ} (P : Protocol n k m) (t : State) (X : Instance n)
    (w y : Witness k) (hw : P.lhs X w = P.rhs X) : P.verify t X (P.prove t X w y) := by
  simp [Protocol.verify, Protocol.prove, Protocol.challengeCAndU, hw, batch]

/-- If some `Eᵢ ≠ 0`, the batch vanishes for at most `m - 1` values of `u`: through a linear
    form `f` with `f(Eⱼ) ≠ 0`, it is a root of the nonzero `Σᵢ f(Eᵢ)·Tⁱ`, of degree below `m`. -/
theorem batch_root_bound {m : ℕ} (E : Fin m → Point) (hE : E ≠ 0) :
    (Finset.univ.filter fun u : Scalar => batch u E = 0).card ≤ m - 1 := by
  obtain ⟨j, hj⟩ : ∃ j, E j ≠ 0 := by
    by_contra h
    push Not at h
    exact hE (funext h)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero Scalar hj
  set p : Polynomial Scalar := ∑ i : Fin m, Polynomial.C (f (E i)) * Polynomial.X ^ (i : ℕ)
    with hpdef
  have hp : p ≠ 0 := by
    intro h0
    have := congrArg (fun q => q.coeff j) h0
    simp [p, Polynomial.finsetSum_coeff, Fin.val_inj] at this
    exact hf this
  have hdeg : p.natDegree < m :=
    (Polynomial.natDegree_lt_iff_degree_lt hp).mpr (Polynomial.degree_sum_fin_lt _)
  have hroots : (Finset.univ.filter fun u : Scalar => batch u E = 0).val ⊆ p.roots := by
    intro u hu
    simp only [Finset.filter_val, Multiset.mem_filter] at hu
    have hf0 : f (batch u E) = 0 := by rw [hu.2, map_zero]
    rw [Polynomial.mem_roots hp, Polynomial.IsRoot.def, ← hf0, batch, map_sum, hpdef,
      Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      map_smul, smul_eq_mul, mul_comm]
  have := Polynomial.card_le_degree_of_subset_roots hroots
  omega

/-- Batching correctness: when the equations fail, the batched check passes for at most
    `m - 1` of the `ℓ` values of `u`. In `verify`, `Y`, `c` and `z` are fixed before `u` is
    drawn. -/
theorem batchCorrect {n k m : ℕ} (P : Protocol n k m) (X : Instance n) (Y : Fin m → Point)
    (c : Scalar) (z : Witness k) (h : P.lhs X z ≠ c • P.rhs X + Y) :
    (Finset.univ.filter fun u : Scalar => batch u (P.lhs X z - (c • P.rhs X + Y)) = 0).card
      ≤ m - 1 :=
  batch_root_bound _ fun h0 => h (sub_eq_zero.mp h0)

end ZkSdk.Sigma
