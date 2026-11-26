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
its own instance absorption, from its separator on (the sdk's `verify_direct`).

A2.6 against the spec verifier `verify`:
- correctness: the sdk's `BatchedGroupedCiphertext2HandlesValidityProof::verify` is equivalent to
  the spec's `verify` (`verify_eq_verify`, `Bridge/Sigma/BatchedGroupedValidity2.lean`);
  `batch_correct` relates its batched check to the constraints on `lo + t·hi`: a wrong proof
  passes it for at most two `w`;
- completeness: an honest proof for two grouped encryptions passes `verify` (`completeness`).
-/
import ZkSdk.Spec.Sigma.GroupedValidity2

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.BatchedGroupedValidity2

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The grouped ciphertext validity proof with two handles, which the batched proof runs on
    `lo + t·hi`. -/
abbrev protocol : Protocol 5 2 3 := GroupedValidity2.protocol

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: both pubkeys, then each
    grouped ciphertext as one message, `C ‖ D₁ ‖ D₂`. -/
def context : Context 8 :=
  [(b!"first-pubkey", [0]), (b!"second-pubkey", [1]), (b!"grouped-ciphertext-lo", [2, 3, 4]),
    (b!"grouped-ciphertext-hi", [5, 6, 7])]

/-- The challenges depend on the whole instance: `context` lists every point. -/
theorem context_absorbs_instance : AbsorbsInstance context := by
  unfold AbsorbsInstance
  decide

/-- The batched proof's own absorption of the instance: `context`, then the batched separator
    with the handle count. -/
def absorbInstance (X : PointVec 8) (t : State) : State :=
  let t := absorbContext context X t
  let t := appendDomSep t batchedValidity
  absorbU64 t handlesLabel 2

/-! ### Batching -/

/-- The challenge `t` that batches `lo` and `hi`, and the transcript after it. -/
def challengeT (t : State) (X : PointVec 8) : Scalar × State :=
  challengeScalar (absorbInstance X t) b!"t"

/-- The batched instance `[P₁, P₂, C_lo + τ·C_hi, D₁_lo + τ·D₁_hi, D₂_lo + τ·D₂_hi]`. -/
def batchInstance (τ : Scalar) (X : PointVec 8) : PointVec 5 :=
  ![X 0, X 1, X 2 + τ • X 5, X 3 + τ • X 6, X 4 + τ • X 7]

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witnesses `s_lo`, `s_hi` and the nonces `y`: draw `t`, then
    prove `batchInstance t X` from `s_lo + t·s_hi`. -/
def prove (t : State) (X : PointVec 8) (s_lo s_hi y : ScalarVec 2) : Proof 2 3 :=
  -- Absorb the instance, then the batched separator, and draw the challenge `τ`.
  let (τ, t) := challengeT t X
  -- Batch the instances and the witnesses: `lo + t·hi`.
  let batched_instance := batchInstance τ X
  let batched_witness := s_lo + τ • s_hi
  -- Prove the batched instance with the grouped ciphertext validity proof. Skip its instance
  -- absorption: the transcript has already absorbed `lo` and `hi`.
  protocol.prove t batched_instance batched_witness y

/-- A2.6, correctness: the batched grouped ciphertext validity verifier the sdk's
    `BatchedGroupedCiphertext2HandlesValidityProof::verify` is proven equivalent to
    (`verify_eq_verify`, `Bridge/Sigma/BatchedGroupedValidity2.lean`). The input guard
    `P₁, C_lo, C_hi ≠ 0` (not `P₂`: Token-2022's auditor pubkey can be the identity), the
    commitment guard `Y_0, Y_1 ≠ 0` (not `Y_2`, the identity when `P₂` is), then
    `protocol.verify` on `batchInstance t X`, on the transcript after `t`. -/
def verify (t : State) (X : PointVec 8) (π : Proof 2 3) : Prop :=
  X 0 ≠ 0 ∧ X 2 ≠ 0 ∧ X 5 ≠ 0 ∧ π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0 ∧
    -- Absorb the instance, then the batched separator, and draw the challenge `t`.
    let (τ, t) := challengeT t X
    -- Batch the instances: `lo + t·hi`.
    let batched_instance := batchInstance τ X
    -- Verify the batched instance with the grouped ciphertext validity proof. Skip its instance
    -- absorption: the transcript has already absorbed `lo` and `hi`.
    protocol.verify t batched_instance π

/-! ### Properties -/

/-- A2.6, completeness: for grouped encryptions `lo` of `x_lo` and `hi` of `x_hi` under
    `P₁ ≠ 0` and `P₂`, with randomness `r_lo` and `r_hi`, the honest proof passes `verify`,
    provided neither `C_lo`, `C_hi` nor the commitments `Y_0`, `Y_1` is the identity (which
    `verify` rejects). -/
theorem completeness (t : State) (P₁ P₂ : Point) (x_lo r_lo x_hi r_hi y_r y_x : Scalar)
    -- The input guard: `P₁`, `C_lo = x_lo·G + r_lo·H` and `C_hi = x_hi·G + r_hi·H` are not the
    -- identity.
    (hP₁ : P₁ ≠ 0) (hC_lo : commit x_lo r_lo ≠ 0) (hC_hi : commit x_hi r_hi ≠ 0)
    -- The commitment guard: `Y_0 = y_r·H + y_x·G` is not the identity, nor is `Y_1 = y_r·P₁`,
    -- as `y_r ≠ 0` and `P₁ ≠ 0`.
    (hY₀ : y_r • H + y_x • G ≠ 0) (hy_r : y_r ≠ 0) :
    let lo₁ := encrypt P₁ x_lo r_lo
    let lo₂ := encrypt P₂ x_lo r_lo
    let hi₁ := encrypt P₁ x_hi r_hi
    let hi₂ := encrypt P₂ x_hi r_hi
    -- Name the instance `X = [P₁, P₂, C_lo, D₁_lo, D₂_lo, C_hi, D₁_hi, D₂_hi]`.
    let X := ![P₁, P₂, lo₁.commitment, lo₁.handle, lo₂.handle, hi₁.commitment, hi₁.handle,
      hi₂.handle]
    verify t X (prove t X ![r_lo, x_lo] ![r_hi, x_hi] ![y_r, y_x]) := by
  intro lo₁ lo₂ hi₁ hi₂ X
  -- Check the constraints on `lo + τ·hi`: they are linear, and hold for `lo` and `hi`.
  have hs : ∀ τ, protocol.lhs (batchInstance τ X) (![r_lo, x_lo] + τ • ![r_hi, x_hi]) =
      protocol.rhs (batchInstance τ X) := by
    intro τ
    ext i
    fin_cases i <;>
      simp [batchInstance, X, lo₁, lo₂, hi₁, hi₂, encrypt, commit, GroupedValidity2.protocol] <;>
      module
  refine ⟨hP₁, ?_, ?_, ?_, ?_, Sigma.completeness protocol _ _ _ _ (hs _)⟩
  all_goals simp [X, lo₁, lo₂, hi₁, hi₂, prove, Protocol.prove, batchInstance, encrypt,
    GroupedValidity2.protocol, hC_lo, hC_hi, hY₀, hy_r, hP₁]

/-- A2.6, correctness (batching): when the constraints on `lo + t·hi` fail, the batched check
    passes for at most two of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 5) (Y : PointVec 3) (c : Scalar) (z : ScalarVec 2)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 2 :=
  GroupedValidity2.batch_correct X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.BatchedGroupedValidity2.completeness' depends on axioms: [propext,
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
#guard_msgs in #print axioms ZkSdk.BatchedGroupedValidity2.completeness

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
