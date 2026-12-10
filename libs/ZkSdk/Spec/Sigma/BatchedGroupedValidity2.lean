/-
`Spec/Sigma/BatchedGroupedValidity2.lean` - A2.6, the batched grouped ciphertext validity proof
with two handles. Target: `Sigma` (`targets.toml`).

Statement: the grouped ciphertexts `lo = (C_lo, D₁_lo, D₂_lo)` and `hi = (C_hi, D₁_hi, D₂_hi)`
under the pubkeys `P₁`, `P₂` are both well-formed (`Spec/Sigma/GroupedValidity2.lean`), proven at
once: a challenge `t` batches them into `lo + t·hi`, proven well-formed by the grouped
ciphertext validity proof, for the witness `[r_lo + t·r_hi, x_lo + t·x_hi]`.
- instance `X = [P₁, P₂, C_lo, D₁_lo, D₂_lo, C_hi, D₁_hi, D₂_hi]`;
- batched instance `[P₁, P₂, C_lo + t·C_hi, D₁_lo + t·D₁_hi, D₂_lo + t·D₂_hi]` (`batchInstance`).

Transcript: the instance (`context`), the batched separator with the handle count, the challenge
`t` (`challengeT`); then the grouped ciphertext validity proof on the batched instance, without
its own instance absorption, from its separator on: the commitment guard, then
`GroupedValidity2.protocol.verify` (the sdk's `verify_direct`).

A2.6 against the spec verifier `verify`:
- correctness: the sdk's `BatchedGroupedCiphertext2HandlesValidityProof::verify` is equivalent to
  the spec's `verify` (`verify_eq_verify`, `Bridge/Sigma/BatchedGroupedValidity2.lean`);
  `batch_correct` relates its batched check on `batchInstance τ X` to the constraints on
  `lo + τ·hi`: a wrong proof passes it for at most two `w`;
- completeness, with high probability only: an honest proof passes `verify` iff it passes the
  commitment guard (`completeness_iff`), which fails with probability `≤ 2/ℓ` (`completeness_prob`).
-/
import ZkSdk.Spec.Sigma.GroupedValidity2

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.BatchedGroupedValidity2

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: both pubkeys, then each
    grouped ciphertext as one message, `C ‖ D₁ ‖ D₂`. -/
def context : Context 8 where
  entries := [(b!"first-pubkey", [0]), (b!"second-pubkey", [1]),
    (b!"grouped-ciphertext-lo", [2, 3, 4]), (b!"grouped-ciphertext-hi", [5, 6, 7])]

/-! ### Batching -/

/-- The challenge `t` that batches `lo` and `hi`, drawn after the instance (`context`) and the
    batched separator with the handle count, and the transcript after it. -/
def challengeT (t : State) (X : PointVec 8) : Scalar × State :=
  challengeScalar (batchedValiditySep (absorbContext context X t) 2) b!"t"

/-- The batched instance `[P₁, P₂, C_lo + τ·C_hi, D₁_lo + τ·D₁_hi, D₂_lo + τ·D₂_hi]`. -/
def batchInstance (τ : Scalar) (X : PointVec 8) : PointVec 5 :=
  ![X 0, X 1, X 2 + τ • X 5, X 3 + τ • X 6, X 4 + τ • X 7]

/-- The relation the proof shows, on the instance `X = [P₁, P₂, C_lo, D₁_lo, D₂_lo, C_hi, D₁_hi,
    D₂_hi]` and the witnesses `s_lo = [r_lo, x_lo]`,
    `s_hi = [r_hi, x_hi]`: `lo` and `hi` are both valid grouped ciphertexts (A2.4's relation). -/
def IsValidBatchedGroupedCiphertext2 (X : PointVec 8) (s_lo s_hi : ScalarVec 2) : Prop :=
  GroupedValidity2.IsValidGroupedCiphertext2 ![X 0, X 1, X 2, X 3, X 4] s_lo ∧
    GroupedValidity2.IsValidGroupedCiphertext2 ![X 0, X 1, X 5, X 6, X 7] s_hi

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witnesses `s_lo`, `s_hi` and the nonces `y`: draw `τ` (the
    sdk's `t`), then prove `batchInstance τ X` from `s_lo + τ·s_hi`. -/
def prove (t : State) (X : PointVec 8) (s_lo s_hi y : ScalarVec 2) : Proof 2 3 :=
  -- Absorb the instance, then the batched separator, and draw the challenge `t`.
  let (τ, t) := challengeT t X
  -- Batch the instances and the witnesses: `lo + t·hi`.
  let batched_instance := batchInstance τ X
  let batched_witness := s_lo + τ • s_hi
  -- Prove the batched instance with the grouped ciphertext validity proof. Skip its instance
  -- absorption: the transcript has already absorbed `lo` and `hi`.
  GroupedValidity2.protocol.prove t batched_instance batched_witness y

/-- The input guard: `P₁, C_lo, C_hi ≠ 0` (not `P₂`: Token-2022's auditor pubkey can be the
    identity; the unchecked handles: `m0.md`, A2 findings). -/
def inputGuard (X : PointVec 8) : Prop := X 0 ≠ 0 ∧ X 2 ≠ 0 ∧ X 5 ≠ 0

/-- The batched grouped ciphertext validity verifier: `inputGuard`, A2.4's `commitmentGuard`, then
    the grouped ciphertext validity checks on `batchInstance τ X`, on the transcript after `τ`. -/
def verify (t : State) (X : PointVec 8) (π : Proof 2 3) : Prop :=
  inputGuard X ∧ GroupedValidity2.commitmentGuard π ∧
    -- Absorb the instance, then the batched separator, and draw the challenge `t`.
    let (τ, t) := challengeT t X
    -- Batch the instances: `lo + t·hi`.
    let batched_instance := batchInstance τ X
    -- Verify the batched instance with the grouped ciphertext validity proof. Skip its instance
    -- absorption: the transcript has already absorbed `lo` and `hi`.
    GroupedValidity2.protocol.verify t batched_instance π

/-! ### Properties -/

/-- A2.6, completeness: for `X` passing the input guard, the honest proof passes `verify` iff it
    passes the commitment guard. Not perfect: `y = 0` gives `Y_0 = 0`. -/
theorem completeness_iff (t : State) (X : PointVec 8) (s_lo s_hi y : ScalarVec 2)
    (h : IsValidBatchedGroupedCiphertext2 X s_lo s_hi) (hX : inputGuard X) :
    verify t X (prove t X s_lo s_hi y) ↔
      GroupedValidity2.commitmentGuard (prove t X s_lo s_hi y) := by
  -- Check the constraints on `lo + τ·hi`: they are linear, and hold for `lo` and `hi`.
  have hs : ∀ τ, GroupedValidity2.protocol.lhs (batchInstance τ X) (s_lo + τ • s_hi) =
      GroupedValidity2.protocol.rhs (batchInstance τ X) := by
    simp [IsValidBatchedGroupedCiphertext2, GroupedValidity2.IsValidGroupedCiphertext2,
      encrypt, commit] at h
    intro τ
    ext i
    fin_cases i <;> simp [batchInstance, GroupedValidity2.protocol, ← h] <;> module
  exact ⟨fun hv => hv.2.1, fun hY =>
    ⟨hX, hY, Sigma.completeness GroupedValidity2.protocol _ _ _ _ (hs _)⟩⟩

open scoped ENNReal in
/-- A2.6, completeness with high probability: the honest proof fails `verify` with probability
    `≤ 2/ℓ` over uniform nonces. -/
theorem completeness_prob (t : State) (X : PointVec 8) (s_lo s_hi : ScalarVec 2)
    (h : IsValidBatchedGroupedCiphertext2 X s_lo s_hi) (hX : inputGuard X) :
    uniformNonces 2 {y | ¬ verify t X (prove t X s_lo s_hi y)} ≤ 2 / (ell : ℝ≥0∞) := by
  -- A failing proof has `Y_0` or `Y_1` zero (`completeness_iff`).
  refine (MeasureTheory.measure_mono fun y hv => ?_).trans (commitment_zero_prob
    GroupedValidity2.protocol (batchInstance (challengeT t X).1 X) ![0, 1] fun i => ?_)
  · by_contra hY
    exact hv ((completeness_iff t X s_lo s_hi y h hX).mpr (by
      simpa [GroupedValidity2.commitmentGuard, prove, Protocol.prove, Fin.forall_fin_succ]
        using hY))
  -- Neither is zero for every `y`: `Y_0` holds `y_x·G`; `Y_1 = y_r·P₁`, `P₁ ≠ 0`.
  fin_cases i
  · exact ⟨![0, 1], by simp [GroupedValidity2.protocol, G_ne_zero]⟩
  · exact ⟨![1, 0], by simpa [GroupedValidity2.protocol, batchInstance] using hX.1⟩

/-- A2.6, correctness (batching): when the constraints on the batched instance `lo + τ·hi`
    fail, the batched check passes for at most two of the `ℓ` values of `w` (A2.4's
    `batch_correct` on `batchInstance τ X`). -/
theorem batch_correct (τ : Scalar) (X : PointVec 8) (Y : PointVec 3) (c : Scalar)
    (z : ScalarVec 2)
    (h : GroupedValidity2.protocol.lhs (batchInstance τ X) z ≠
      c • GroupedValidity2.protocol.rhs (batchInstance τ X) + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (GroupedValidity2.protocol.lhs (batchInstance τ X) z -
        (c • GroupedValidity2.protocol.rhs (batchInstance τ X) + Y)) = 0).card ≤ 2 :=
  GroupedValidity2.batch_correct _ Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.BatchedGroupedValidity2.completeness_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.BatchedGroupedValidity2.completeness_iff

/--
info: 'ZkSdk.BatchedGroupedValidity2.completeness_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 G_ne_zero,
 H,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.BatchedGroupedValidity2.completeness_prob

/--
info: 'ZkSdk.BatchedGroupedValidity2.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.BatchedGroupedValidity2.batch_correct

end ZkSdk.BatchedGroupedValidity2
