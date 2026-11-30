/-
`Spec/Sigma/BatchedGroupedValidity3.lean` - A2.6, the batched grouped ciphertext validity proof
with three handles. Target: `Sigma` (`targets.toml`).

Statement: the grouped ciphertexts `lo = (C_lo, D₁_lo, D₂_lo, D₃_lo)` and
`hi = (C_hi, D₁_hi, D₂_hi, D₃_hi)` under the pubkeys `P₁`, `P₂`, `P₃` are both well-formed
(`Spec/Sigma/GroupedValidity3.lean`), proven at once: a challenge `t` batches them into
`lo + t·hi`, proven well-formed by the grouped ciphertext validity proof, for the witness
`[r_lo + t·r_hi, x_lo + t·x_hi]`.
- instance `X = [P₁, P₂, P₃, C_lo, D₁_lo, D₂_lo, D₃_lo, C_hi, D₁_hi, D₂_hi, D₃_hi]`;
- batched instance `[P₁, P₂, P₃, C_lo + t·C_hi, D₁_lo + t·D₁_hi, D₂_lo + t·D₂_hi,
  D₃_lo + t·D₃_hi]` (`batchInstance`).

Transcript: the instance (`context`), the batched separator with the handle count, the challenge
`t` (`challengeT`); then the grouped ciphertext validity proof on the batched instance, without
its own instance absorption, from its separator on (`GroupedValidity3.protocol.verify`, as in the
sdk's `verify_direct`).

A2.6 against the spec verifier `verify`:
- correctness: the sdk's `BatchedGroupedCiphertext3HandlesValidityProof::verify` is equivalent to
  the spec's `verify` (`verify_eq_verify`, `Bridge/Sigma/BatchedGroupedValidity3.lean`);
  `batch_correct` relates its batched check on `batchInstance τ X` to the constraints on
  `lo + τ·hi`: a wrong proof passes it for at most three `w`;
- completeness: an honest proof for two grouped encryptions passes `verify` (`completeness`).
-/
import ZkSdk.Spec.Sigma.GroupedValidity3

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.BatchedGroupedValidity3

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: the three pubkeys, then
    each grouped ciphertext as one message, `C ‖ D₁ ‖ D₂ ‖ D₃`. -/
def context : Context 11 where
  entries := [(b!"first-pubkey", [0]), (b!"second-pubkey", [1]), (b!"third-pubkey", [2]),
    (b!"grouped-ciphertext-lo", [3, 4, 5, 6]), (b!"grouped-ciphertext-hi", [7, 8, 9, 10])]

/-- The batched proof's own absorption of the instance: `context`, then the batched separator
    with the handle count (`batchedValiditySep`). -/
def absorbInstance (X : PointVec 11) (t : State) : State :=
  batchedValiditySep (absorbContext context X t) 3

/-! ### Batching -/

/-- The challenge `t` that batches `lo` and `hi`, and the transcript after it. -/
def challengeT (t : State) (X : PointVec 11) : Scalar × State :=
  challengeScalar (absorbInstance X t) b!"t"

/-- The batched instance
    `[P₁, P₂, P₃, C_lo + τ·C_hi, D₁_lo + τ·D₁_hi, D₂_lo + τ·D₂_hi, D₃_lo + τ·D₃_hi]`. -/
def batchInstance (τ : Scalar) (X : PointVec 11) : PointVec 7 :=
  ![X 0, X 1, X 2, X 3 + τ • X 7, X 4 + τ • X 8, X 5 + τ • X 9, X 6 + τ • X 10]

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witnesses `s_lo`, `s_hi` and the nonces `y`: draw `τ` (the
    sdk's `t`), then prove `batchInstance τ X` from `s_lo + τ·s_hi`. -/
def prove (t : State) (X : PointVec 11) (s_lo s_hi y : ScalarVec 2) : Proof 2 4 :=
  -- Absorb the instance, then the batched separator, and draw the challenge `t`.
  let (τ, t) := challengeT t X
  -- Batch the instances and the witnesses: `lo + t·hi`.
  let batched_instance := batchInstance τ X
  let batched_witness := s_lo + τ • s_hi
  -- Prove the batched instance with the grouped ciphertext validity proof. Skip its instance
  -- absorption: the transcript has already absorbed `lo` and `hi`.
  GroupedValidity3.protocol.prove t batched_instance batched_witness y

/-- The input guard: `P₁, P₂, C_lo, C_hi ≠ 0` (not `P₃`: Token-2022's auditor pubkey can be the
    identity). -/
def inputGuard (X : PointVec 11) : Prop := X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 3 ≠ 0 ∧ X 7 ≠ 0

/-- The commitment guard: `Y_0, Y_1, Y_2 ≠ 0` (not `Y_3`, the identity when `P₃` is). -/
def commitmentGuard (π : Proof 2 4) : Prop := π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0 ∧ π.Y 2 ≠ 0

/-- A2.6, correctness: the batched grouped ciphertext validity verifier the sdk's
    `BatchedGroupedCiphertext3HandlesValidityProof::verify` is proven equivalent to
    (`verify_eq_verify`, `Bridge/Sigma/BatchedGroupedValidity3.lean`). `inputGuard`,
    `commitmentGuard`, then the grouped ciphertext validity checks on `batchInstance τ X`, on the
    transcript after `τ`. -/
def verify (t : State) (X : PointVec 11) (π : Proof 2 4) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧
    -- Absorb the instance, then the batched separator, and draw the challenge `t`.
    let (τ, t) := challengeT t X
    -- Batch the instances: `lo + t·hi`.
    let batched_instance := batchInstance τ X
    -- Verify the batched instance with the grouped ciphertext validity proof. Skip its instance
    -- absorption: the transcript has already absorbed `lo` and `hi`.
    GroupedValidity3.protocol.verify t batched_instance π

/-! ### Properties -/

/-- The instance `[P₁, P₂, P₃, C_lo, D₁_lo, D₂_lo, D₃_lo, C_hi, D₁_hi, D₂_hi, D₃_hi]` of grouped
    encryptions `lo` of `x_lo` and `hi` of `x_hi` under `P₁`, `P₂` and `P₃`, with randomness
    `r_lo` and `r_hi`. -/
def encryptionInstance (P₁ P₂ P₃ : Point) (x_lo r_lo x_hi r_hi : Scalar) : PointVec 11 :=
  ![P₁, P₂, P₃, (encrypt P₁ x_lo r_lo).commitment, (encrypt P₁ x_lo r_lo).handle,
    (encrypt P₂ x_lo r_lo).handle, (encrypt P₃ x_lo r_lo).handle,
    (encrypt P₁ x_hi r_hi).commitment, (encrypt P₁ x_hi r_hi).handle,
    (encrypt P₂ x_hi r_hi).handle, (encrypt P₃ x_hi r_hi).handle]

/-- A2.6, completeness: for grouped encryptions `X` of `x_lo` with randomness `r_lo` and of `x_hi`
    with randomness `r_hi`, the honest proof passes `verify`, provided it passes the input and
    commitment guards. -/
theorem completeness (t : State) (P₁ P₂ P₃ : Point) (x_lo r_lo x_hi r_hi : Scalar)
    (y : ScalarVec 2) (X : PointVec 11)
    -- `X` is a grouped encryption of `x_lo` with `r_lo`, then of `x_hi` with `r_hi`.
    (h : X = encryptionInstance P₁ P₂ P₃ x_lo r_lo x_hi r_hi)
    -- The input and commitment guards.
    (hX : inputGuard X) (hY : commitmentGuard (prove t X ![r_lo, x_lo] ![r_hi, x_hi] y)) :
    verify t X (prove t X ![r_lo, x_lo] ![r_hi, x_hi] y) := by
  -- Check the constraints on `lo + τ·hi`: they are linear, and hold for `lo` and `hi`.
  have hs : ∀ τ,
      GroupedValidity3.protocol.lhs (batchInstance τ X) (![r_lo, x_lo] + τ • ![r_hi, x_hi]) =
        GroupedValidity3.protocol.rhs (batchInstance τ X) := by
    intro τ
    subst h
    ext i
    fin_cases i <;>
      simp [batchInstance, encryptionInstance, encrypt, commit, GroupedValidity3.protocol] <;>
      module
  exact ⟨hX, hY, Sigma.completeness GroupedValidity3.protocol _ _ _ _ (hs _)⟩

/-- A2.6, correctness (batching): when the constraints on the batched instance `lo + τ·hi`
    fail, the batched check passes for at most three of the `ℓ` values of `w` (A2.5's
    `batch_correct` on `batchInstance τ X`). -/
theorem batch_correct (τ : Scalar) (X : PointVec 11) (Y : PointVec 4) (c : Scalar)
    (z : ScalarVec 2)
    (h : GroupedValidity3.protocol.lhs (batchInstance τ X) z ≠
      c • GroupedValidity3.protocol.rhs (batchInstance τ X) + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (GroupedValidity3.protocol.lhs (batchInstance τ X) z -
        (c • GroupedValidity3.protocol.rhs (batchInstance τ X) + Y)) = 0).card ≤ 3 :=
  GroupedValidity3.batch_correct _ Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.BatchedGroupedValidity3.completeness' depends on axioms: [propext,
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
#guard_msgs in #print axioms ZkSdk.BatchedGroupedValidity3.completeness

/--
info: 'ZkSdk.BatchedGroupedValidity3.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.BatchedGroupedValidity3.batch_correct

end ZkSdk.BatchedGroupedValidity3
