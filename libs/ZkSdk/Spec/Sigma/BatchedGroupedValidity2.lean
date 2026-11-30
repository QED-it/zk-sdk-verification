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
its own instance absorption, from its separator on (`GroupedValidity2.protocol.verify`, as in the
sdk's `verify_direct`).

A2.6 against the spec verifier `verify`:
- correctness: the sdk's `BatchedGroupedCiphertext2HandlesValidityProof::verify` is equivalent to
  the spec's `verify` (`verify_eq_verify`, `Bridge/Sigma/BatchedGroupedValidity2.lean`);
  `batch_correct` relates its batched check on `batchInstance τ X` to the constraints on
  `lo + τ·hi`: a wrong proof passes it for at most two `w`;
- completeness: an honest proof for two grouped encryptions passes `verify` (`completeness`).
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

/-- The batched proof's own absorption of the instance: `context`, then the batched separator
    with the handle count (`batchedValiditySep`). -/
def absorbInstance (X : PointVec 8) (t : State) : State :=
  batchedValiditySep (absorbContext context X t) 2

/-! ### Batching -/

/-- The challenge `t` that batches `lo` and `hi`, and the transcript after it. -/
def challengeT (t : State) (X : PointVec 8) : Scalar × State :=
  challengeScalar (absorbInstance X t) b!"t"

/-- The batched instance `[P₁, P₂, C_lo + τ·C_hi, D₁_lo + τ·D₁_hi, D₂_lo + τ·D₂_hi]`. -/
def batchInstance (τ : Scalar) (X : PointVec 8) : PointVec 5 :=
  ![X 0, X 1, X 2 + τ • X 5, X 3 + τ • X 6, X 4 + τ • X 7]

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
    identity). -/
def inputGuard (X : PointVec 8) : Prop := X 0 ≠ 0 ∧ X 2 ≠ 0 ∧ X 5 ≠ 0

/-- The commitment guard: `Y_0, Y_1 ≠ 0` (not `Y_2`, the identity when `P₂` is). -/
def commitmentGuard (π : Proof 2 3) : Prop := π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0

/-- A2.6, correctness: the batched grouped ciphertext validity verifier the sdk's
    `BatchedGroupedCiphertext2HandlesValidityProof::verify` is proven equivalent to
    (`verify_eq_verify`, `Bridge/Sigma/BatchedGroupedValidity2.lean`). `inputGuard`,
    `commitmentGuard`, then the grouped ciphertext validity checks on `batchInstance τ X`, on the
    transcript after `τ`. -/
def verify (t : State) (X : PointVec 8) (π : Proof 2 3) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧
    -- Absorb the instance, then the batched separator, and draw the challenge `t`.
    let (τ, t) := challengeT t X
    -- Batch the instances: `lo + t·hi`.
    let batched_instance := batchInstance τ X
    -- Verify the batched instance with the grouped ciphertext validity proof. Skip its instance
    -- absorption: the transcript has already absorbed `lo` and `hi`.
    GroupedValidity2.protocol.verify t batched_instance π

/-! ### Properties -/

/-- The instance `[P₁, P₂, C_lo, D₁_lo, D₂_lo, C_hi, D₁_hi, D₂_hi]` of grouped encryptions `lo`
    of `x_lo` and `hi` of `x_hi` under `P₁` and `P₂`, with randomness `r_lo` and `r_hi`. -/
def encryptionInstance (P₁ P₂ : Point) (x_lo r_lo x_hi r_hi : Scalar) : PointVec 8 :=
  ![P₁, P₂, (encrypt P₁ x_lo r_lo).commitment, (encrypt P₁ x_lo r_lo).handle,
    (encrypt P₂ x_lo r_lo).handle, (encrypt P₁ x_hi r_hi).commitment,
    (encrypt P₁ x_hi r_hi).handle, (encrypt P₂ x_hi r_hi).handle]

/-- A2.6, completeness: for grouped encryptions `X` of `x_lo` with randomness `r_lo` and of `x_hi`
    with randomness `r_hi`, the honest proof passes `verify`, provided it passes the input and
    commitment guards. -/
theorem completeness (t : State) (P₁ P₂ : Point) (x_lo r_lo x_hi r_hi : Scalar)
    (y : ScalarVec 2) (X : PointVec 8)
    -- `X` is a grouped encryption of `x_lo` with `r_lo`, then of `x_hi` with `r_hi`.
    (h : X = encryptionInstance P₁ P₂ x_lo r_lo x_hi r_hi)
    -- The input and commitment guards.
    (hX : inputGuard X) (hY : commitmentGuard (prove t X ![r_lo, x_lo] ![r_hi, x_hi] y)) :
    verify t X (prove t X ![r_lo, x_lo] ![r_hi, x_hi] y) := by
  -- Check the constraints on `lo + τ·hi`: they are linear, and hold for `lo` and `hi`.
  have hs : ∀ τ,
      GroupedValidity2.protocol.lhs (batchInstance τ X) (![r_lo, x_lo] + τ • ![r_hi, x_hi]) =
        GroupedValidity2.protocol.rhs (batchInstance τ X) := by
    intro τ
    subst h
    ext i
    fin_cases i <;>
      simp [batchInstance, encryptionInstance, encrypt, commit, GroupedValidity2.protocol] <;>
      module
  exact ⟨hX, hY, Sigma.completeness GroupedValidity2.protocol _ _ _ _ (hs _)⟩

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
