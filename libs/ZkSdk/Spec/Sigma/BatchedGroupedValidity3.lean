/-
`Spec/Sigma/BatchedGroupedValidity3.lean` - A2.6, the batched grouped ciphertext validity proof
with three handles. Target: `Sigma` (`targets.toml`).

Statement: the grouped ciphertexts `lo = (C_lo, D₁_lo, D₂_lo, D₃_lo)` and
`hi = (C_hi, D₁_hi, D₂_hi, D₃_hi)` under the pubkeys `P₁`, `P₂`, `P₃` are both well-formed
(`Spec/Sigma/GroupedValidity3.lean`), proven at once: a challenge `t` batches them into
`lo + t·hi`, proven well-formed by the grouped ciphertext validity proof, for the witness
`[r_lo + t·r_hi, x_lo + t·x_hi]`. The relation (`IsValidBatchedGroupedCiphertext3`) is on the
batch: a batch well-formed for a random `t` makes `lo` and `hi` well-formed with high probability
(batching soundness, assumed).
- instance `X = [P₁, P₂, P₃, C_lo, D₁_lo, D₂_lo, D₃_lo, C_hi, D₁_hi, D₂_hi, D₃_hi]`;
- batched instance `[P₁, P₂, P₃, C_lo + t·C_hi, D₁_lo + t·D₁_hi, D₂_lo + t·D₂_hi,
  D₃_lo + t·D₃_hi]` (`batchInstance`).

Transcript: the instance (`context`), the batched separator with the handle count, the challenge
`t` (`challengeT`); then the grouped ciphertext validity proof on the batched instance, without
its own instance absorption, from its separator on: the commitment guard, then
`GroupedValidity3.protocol.verify` (the sdk's `verify_direct`).

A2.6 against the spec verifier `verify`:
- correctness: the sdk's `BatchedGroupedCiphertext3HandlesValidityProof::verify` is equivalent to
  the spec's `verify` (`verify_eq_verify`, `Bridge/Sigma/BatchedGroupedValidity3.lean`);
  `batch_correct` relates its batched check on `batchInstance τ X` to the constraints on
  `lo + τ·hi`: a wrong proof passes it for at most three `w`;
- completeness holds with high probability only: an honest proof for a well-formed batch
  passes `verify` if it passes the commitment guard (`completeness_of_commitmentGuard`), which
  fails for some nonces (`not_perfect_completeness`) with probability `≤ 2/ℓ` (`completeness_whp`).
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

/-! ### Batching -/

/-- The challenge `t` that batches `lo` and `hi`, drawn after the instance (`context`) and the
    batched separator with the handle count, and the transcript after it. -/
def challengeT (t : State) (X : PointVec 11) : Scalar × State :=
  challengeScalar (batchedValiditySep (absorbContext context X t) 3) b!"t"

/-- The batched instance
    `[P₁, P₂, P₃, C_lo + τ·C_hi, D₁_lo + τ·D₁_hi, D₂_lo + τ·D₂_hi, D₃_lo + τ·D₃_hi]`. -/
def batchInstance (τ : Scalar) (X : PointVec 11) : PointVec 7 :=
  ![X 0, X 1, X 2, X 3 + τ • X 7, X 4 + τ • X 8, X 5 + τ • X 9, X 6 + τ • X 10]

/-- The relation the proof shows, on the challenge `τ`, the instance `X = [P₁, P₂, P₃, C_lo,
    D₁_lo, D₂_lo, D₃_lo, C_hi, D₁_hi, D₂_hi, D₃_hi]` and the witnesses `s_lo = [r_lo, x_lo]`,
    `s_hi = [r_hi, x_hi]`: the batch `lo + τ·hi` is a valid grouped ciphertext for the witness
    `s_lo + τ·s_hi` (A2.5's relation on `batchInstance τ X`). -/
def IsValidBatchedGroupedCiphertext3 (τ : Scalar) (X : PointVec 11) (s_lo s_hi : ScalarVec 2) :
    Prop :=
  GroupedValidity3.IsValidGroupedCiphertext3 (batchInstance τ X) (s_lo + τ • s_hi)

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
    identity). Risk: the handles are not checked, as in A2.5's input guard. -/
def inputGuard (X : PointVec 11) : Prop := X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 3 ≠ 0 ∧ X 7 ≠ 0

/-- The batched grouped ciphertext validity verifier: `inputGuard`, A2.5's `commitmentGuard`,
    then the grouped ciphertext validity checks on `batchInstance τ X`, on the transcript after
    `τ`. -/
def verify (t : State) (X : PointVec 11) (π : Proof 2 4) : Prop :=
  inputGuard X ∧ GroupedValidity3.commitmentGuard π ∧
    -- Absorb the instance, then the batched separator, and draw the challenge `t`.
    let (τ, t) := challengeT t X
    -- Batch the instances: `lo + t·hi`.
    let batched_instance := batchInstance τ X
    -- Verify the batched instance with the grouped ciphertext validity proof. Skip its instance
    -- absorption: the transcript has already absorbed `lo` and `hi`.
    GroupedValidity3.protocol.verify t batched_instance π

/-! ### Properties -/

/-- A2.6, completeness under the commitment guard: for an instance `X` and witnesses `s_lo`,
    `s_hi` in the relation at the challenge `τ` that `challengeT` draws, that pass the input
    guard, the honest proof passes `verify` if it passes the commitment guard. -/
theorem completeness_of_commitmentGuard (t : State) (X : PointVec 11) (s_lo s_hi y : ScalarVec 2)
    -- `s_lo + τ·s_hi` is a witness for the batch `lo + τ·hi`, at the challenge `τ`.
    (h : IsValidBatchedGroupedCiphertext3 (challengeT t X).1 X s_lo s_hi)
    -- The input and commitment guards.
    (hX : inputGuard X) (hY : GroupedValidity3.commitmentGuard (prove t X s_lo s_hi y)) :
    verify t X (prove t X s_lo s_hi y) := by
  -- Check the constraints on the batch: `C = r·H + x·G` and `Dᵢ = r·Pᵢ`.
  generalize hτ : (challengeT t X).1 = τ at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only [encrypt, commit, Prod.mk.injEq] at h₁ h₂ h₃
  have hs : GroupedValidity3.protocol.lhs (batchInstance τ X) (s_lo + τ • s_hi) =
      GroupedValidity3.protocol.rhs (batchInstance τ X) := by
    ext i
    fin_cases i <;> simp_all [GroupedValidity3.protocol, add_comm]
  subst hτ
  exact ⟨hX, hY, Sigma.completeness GroupedValidity3.protocol _ _ _ _ hs⟩

/-- A2.6, completeness is not perfect: for an instance `X` and witnesses `s_lo`, `s_hi` in the
    relation at the challenge `τ`, that pass the input guard, the nonces `y = 0` make the honest
    proof fail `verify`. -/
theorem not_perfect_completeness (t : State) (X : PointVec 11) (s_lo s_hi : ScalarVec 2)
    -- The witnesses satisfy the constraints, and the input guard holds (unused in the proof).
    (_h : IsValidBatchedGroupedCiphertext3 (challengeT t X).1 X s_lo s_hi) (_hX : inputGuard X) :
    ¬ verify t X (prove t X s_lo s_hi 0) := by
  -- The nonces `y = 0` give `Y_0 = 0·H + 0·G = 0`, which the commitment guard rejects.
  refine fun hv => hv.2.1.1 ?_
  simp [prove, Protocol.prove, GroupedValidity3.protocol]

open Classical in
/-- A2.6, completeness with high probability: for an instance `X` and witnesses `s_lo`, `s_hi`
    in the relation at the challenge `τ`, that pass the input guard, the honest proof fails
    `verify` for at most `2·ℓ` of the `ℓ²` nonces, a probability `≤ 2/ℓ` for uniform nonces. -/
theorem completeness_whp (t : State) (X : PointVec 11) (s_lo s_hi : ScalarVec 2)
    (h : IsValidBatchedGroupedCiphertext3 (challengeT t X).1 X s_lo s_hi) (hX : inputGuard X) :
    (Finset.univ.filter fun y : ScalarVec 2 => ¬ verify t X (prove t X s_lo s_hi y)).card ≤
      2 * ell := by
  -- By `completeness_of_commitmentGuard`, the proof fails `verify` only if it fails the
  -- commitment guard.
  have mono : ∀ {α : Type} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q],
      (∀ a, p a → q a) → (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
    fun p q _ _ hpq => Finset.card_le_card fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact hpq a ha
  refine le_trans (mono _ (fun y => ¬ GroupedValidity3.commitmentGuard (prove t X s_lo s_hi y))
    fun y hv hY => hv (completeness_of_commitmentGuard t X s_lo s_hi y h hX hY)) ?_
  -- With `y = [y_r, y_x]`, the guard fails iff `y` is in `A₀ = {y_r·H + y_x·G = 0}` or
  -- `A₁ = {y_r = 0}` (`Y_1 = y_r·P₁` and `Y_2 = y_r·P₂`, `P₁, P₂ ≠ 0`).
  have hY : ∀ y : ScalarVec 2, ¬ GroupedValidity3.commitmentGuard (prove t X s_lo s_hi y) ↔
      y 0 • H + y 1 • G = 0 ∨ y 0 = 0 := by
    intro y
    simp [GroupedValidity3.commitmentGuard, prove, Protocol.prove, GroupedValidity3.protocol,
      batchInstance, hX.1, hX.2.1]
    tauto
  -- Each `Aᵢ` has at most `ℓ` nonces: on it, one of `y_r, y_x` determines the other.
  have hcard : ∀ (p : ScalarVec 2 → Prop) {_ : DecidablePred p}
      (f : ScalarVec 2 → Scalar), (∀ y y', p y → p y' → f y = f y' → y = y') →
      (Finset.univ.filter p).card ≤ ell := by
    intro p _ f hf
    have key : ∀ {α β : Type} [Fintype α] [Fintype β] (q : α → Prop) [DecidablePred q]
        (g : α → β), (∀ a b, q a → q b → g a = g b → a = b) →
        (Finset.univ.filter q).card ≤ Fintype.card β :=
      fun q _ g hg => Finset.card_le_card_of_injOn g (fun _ _ => Finset.mem_univ _)
        fun a ha b hb => by
          simp only [Finset.coe_filter, Finset.mem_univ, true_and] at ha hb
          exact hg a b ha hb
    have hc : Fintype.card Scalar = ell := ZMod.card ell
    have := key p f hf
    rwa [hc] at this
  -- `y = y'` when `y_r = y'_r` and `y_x = y'_x`.
  have ext2 : ∀ y y' : ScalarVec 2, y 0 = y' 0 → y 1 = y' 1 → y = y' := by
    intro y y' h0 h1; ext i; fin_cases i <;> assumption
  -- `|A₀ ∪ A₁| ≤ |A₀| + |A₁|`, with `|Aᵢ| ≤ ℓ` each.
  simp_rw [hY, Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  refine le_trans (Nat.add_le_add ?_ ?_) (show ell + ell ≤ 2 * ell by omega)
  -- `A₀`: `y_r` gives `y`, as `y_x·G = -(y_r·H)` gives `y_x` (`smulG_injective`).
  · refine hcard _ (fun y => y 0) fun y y' hy hy' he => ?_
    refine ext2 y y' he (smulG_injective ?_)
    simp only at he ⊢
    rw [eq_neg_of_add_eq_zero_right hy, eq_neg_of_add_eq_zero_right hy', he]
  -- `A₁`: `y_x` gives `y`, as `y_r = 0`.
  · exact hcard _ (fun y => y 1) fun y y' hy hy' he => ext2 y y' (hy.trans hy'.symm) he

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
info: 'ZkSdk.BatchedGroupedValidity3.completeness_of_commitmentGuard' depends on axioms:
 [propext,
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
#print axioms ZkSdk.BatchedGroupedValidity3.completeness_of_commitmentGuard

/--
info: 'ZkSdk.BatchedGroupedValidity3.not_perfect_completeness' depends on axioms:
 [propext,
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
#print axioms ZkSdk.BatchedGroupedValidity3.not_perfect_completeness

/--
info: 'ZkSdk.BatchedGroupedValidity3.completeness_whp' depends on axioms:
 [propext,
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
#print axioms ZkSdk.BatchedGroupedValidity3.completeness_whp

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
