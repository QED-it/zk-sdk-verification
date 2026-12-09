/-
`Spec/Sigma/CiphertextCommitmentEquality.lean` - A2.1, the ciphertext-commitment equality proof.
Target: `Sigma` (`targets.toml`).

Statement: the ciphertext `(C, D)` under the pubkey `P` and the Pedersen commitment `C'` hold the
same amount `x`.
- instance `X = [P, C, D, C']`;
- witness `[s, x, r]`: the secret key of `P`, the amount and the opening of `C'`;
- constraints `[s·P, x·G + s·D, x·G + r·H] = [H, C, C']`.
Why: `s·P = H` makes `s` the key of `P`, then `x·G + s·D = C` makes the decryption
`C - s·D = x·G` (`ElGamal.decrypt`), and `x·G + r·H = C'` makes `C'` commit to `x`
(`Pedersen.commit`).

A2.1 against the spec verifier `verify`:
- correctness: the sdk's `CiphertextCommitmentEqualityProof::verify` is equivalent to the spec's
  `verify` (`verify_eq_verify`, `Bridge/Sigma/CiphertextCommitmentEquality.lean`); `batch_correct`
  relates its batched check to the constraints: a wrong proof passes it for at most two `w`;
- completeness holds with high probability only: an honest proof for an encryption and a
  commitment of the same amount passes `verify` if it passes the commitment guard
  (`completeness_of_commitmentGuard`), which fails for some nonces (`not_perfect_completeness`),
  but for at most `3·ℓ²` of the `ℓ³` (`completeness_whp`): with probability `≤ 3/ℓ` for uniform
  nonces (`completeness_prob`).
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.CiphertextCommitmentEquality

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The ciphertext-commitment equality proof: instance `[P, C, D, C']`, witness `[s, x, r]`,
    constraints `[s·P, x·G + s·D, x·G + r·H] = [H, C, C']`. -/
def protocol : Protocol 4 3 3 where
  -- Write `[s·P, x·G + s·D, x·G + r·H]`, with `X = [P, C, D, C']` and `s = [s, x, r]`.
  lhs := fun X s => ![s 0 • X 0, s 1 • G + s 0 • X 2, s 1 • G + s 2 • H]
  -- Write `[H, C, C']`.
  rhs := fun X => ![H, X 1, X 3]
  sep := Transcript.ciphertextCommitmentEquality
  commitmentLabels := ![b!"Y_0", b!"Y_1", b!"Y_2"]
  responseLabels := ![b!"z_s", b!"z_x", b!"z_r"]

/-- The relation the proof shows, on the instance `X = [P, C, D, C']` and the witness
    `s = [s, x, r]`: `s` is the key of `P`, `(C, D)` decrypts to `x·G` under `s`, and `C'`
    commits to `x` with opening `r`. -/
def IsCiphertextCommitmentEqual (X : PointVec 4) (s : ScalarVec 3) : Prop :=
  IsKeypair ⟨X 0, s 0⟩ ∧ decrypt (s 0) (X 1, X 2) = s 1 • G ∧ IsCommitment (X 3) (s 1) (s 2)

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: `C` and `D` as one message,
    their concatenation `C ‖ D`. -/
def context : Context 4 where
  entries := [(b!"pubkey", [0]), (b!"ciphertext", [1, 2]), (b!"commitment", [3])]

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witness `s = [s, x, r]` and the nonces `y = [y_s, y_x, y_r]`,
    on the transcript after the instance absorption. -/
def prove (t : State) (X : PointVec 4) (s y : ScalarVec 3) : Proof 3 3 :=
  protocol.prove (absorbContext context X t) X s y

/-- The input guard: `P, C, D, C' ≠ 0`. -/
def inputGuard (X : PointVec 4) : Prop := X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 2 ≠ 0 ∧ X 3 ≠ 0

/-- The commitment guard: `Y_0, Y_1, Y_2 ≠ 0`. -/
def commitmentGuard (π : Proof 3 3) : Prop := π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0 ∧ π.Y 2 ≠ 0

/-- The ciphertext-commitment equality verifier: `inputGuard`, `commitmentGuard`, then
    `protocol.verify` on the transcript after the instance absorption (`context`). -/
def verify (t : State) (X : PointVec 4) (π : Proof 3 3) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧ protocol.verify (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.1, completeness under the commitment guard: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof passes `verify` if it passes the
    commitment guard. -/
theorem completeness_of_commitmentGuard (t : State) (X : PointVec 4) (s y : ScalarVec 3)
    -- `s` is a witness for `X`.
    (h : IsCiphertextCommitmentEqual X s)
    -- The input and commitment guards.
    (hX : inputGuard X) (hY : commitmentGuard (prove t X s y)) :
    verify t X (prove t X s y) := by
  refine ⟨hX, hY, Sigma.completeness protocol _ X s y ?_⟩
  -- Check the constraints: `s·P = H`, `C = x·G + s·D` (decryption) and `C' = x·G + r·H`.
  obtain ⟨⟨-, hP⟩, hD, hC'⟩ := h
  rw [decrypt, sub_eq_iff_eq_add] at hD
  ext i
  fin_cases i <;> simp_all [protocol, IsCommitment, commit]

/-- A2.1, completeness is not perfect: for an instance `X` and a witness `s` in the relation that
    pass the input guard, the nonces `y = 0` make the honest proof fail `verify`. -/
theorem not_perfect_completeness (t : State) (X : PointVec 4) (s : ScalarVec 3)
    -- The witness satisfies the constraints, and the input guard holds (unused in the proof).
    (_h : IsCiphertextCommitmentEqual X s) (_hX : inputGuard X) :
    ¬ verify t X (prove t X s 0) := by
  -- The nonces `y = 0` give `Y_0 = 0·P = 0`, which the commitment guard rejects.
  refine fun hv => hv.2.1.1 ?_
  simp [prove, Protocol.prove, protocol]

open Classical in
/-- A2.1, completeness with high probability: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof fails `verify` for at most `3·ℓ²` of the
    `ℓ³` nonces, a probability `≤ 3/ℓ` for uniform nonces. -/
theorem completeness_whp (t : State) (X : PointVec 4) (s : ScalarVec 3)
    (h : IsCiphertextCommitmentEqual X s) (hX : inputGuard X) :
    (Finset.univ.filter fun y : ScalarVec 3 => ¬ verify t X (prove t X s y)).card ≤
      3 * ell ^ 2 := by
  -- By `completeness_of_commitmentGuard`, the proof fails `verify` only if it fails the
  -- commitment guard.
  refine le_trans (card_filter_le_of_imp _ (fun y => ¬ commitmentGuard (prove t X s y))
    fun y hv hY => hv (completeness_of_commitmentGuard t X s y h hX hY)) ?_
  -- With `y = [y_s, y_x, y_r]`, the guard fails iff `y` is in `A₀ = {y_s = 0}` (`Y_0 = y_s·P`,
  -- `P ≠ 0`), `A₁ = {y_x·G + y_s·D = 0}` or `A₂ = {y_x·G + y_r·H = 0}`.
  have hY : ∀ y : ScalarVec 3, ¬ commitmentGuard (prove t X s y) ↔
      (y 0 = 0 ∨ y 1 • G + y 0 • X 2 = 0) ∨ y 1 • G + y 2 • H = 0 := by
    intro y
    simp [commitmentGuard, prove, Protocol.prove, protocol, hX.1]
    tauto
  -- `|A₀ ∪ A₁ ∪ A₂| ≤ |A₀| + |A₁| + |A₂|`, with `|Aᵢ| ≤ ℓ²` each.
  simp_rw [hY, Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_)
    (show ell ^ 2 + ell ^ 2 + ell ^ 2 ≤ 3 * ell ^ 2 by omega)
  -- `A₀`: `(y_x, y_r)` gives `y`, as `y_s = 0`.
  -- So, `|A₀| ≤ ℓ²`.
  · refine card_filter_le_ell_sq _ (fun y => (y 1, y 2)) fun y y' hy hy' he => ?_
    simp only [Prod.mk.injEq] at he
    exact scalarVec_ext3 y y' (hy.trans hy'.symm) he.1 he.2
  -- `A₁`: `(y_s, y_r)` gives `y`, as `y_x·G = -(y_s·D)` gives `y_x` (`smulG_injective`).
  -- So, `|A₁| ≤ ℓ²`.
  · refine card_filter_le_ell_sq _ (fun y => (y 0, y 2)) fun y y' hy hy' he => ?_
    simp only [Prod.mk.injEq] at he
    refine scalarVec_ext3 y y' he.1 (smulG_injective ?_) he.2
    simp only
    rw [eq_neg_of_add_eq_zero_left hy, eq_neg_of_add_eq_zero_left hy', he.1]
  -- `A₂`: `(y_s, y_r)` gives `y`, as `y_x·G = -(y_r·H)` gives `y_x`.
  -- So, `|A₂| ≤ ℓ²`.
  · refine card_filter_le_ell_sq _ (fun y => (y 0, y 2)) fun y y' hy hy' he => ?_
    simp only [Prod.mk.injEq] at he
    refine scalarVec_ext3 y y' he.1 (smulG_injective ?_) he.2
    simp only
    rw [eq_neg_of_add_eq_zero_left hy, eq_neg_of_add_eq_zero_left hy', he.2]

open Classical in
open scoped ENNReal in
/-- A2.1, completeness with high probability: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof fails `verify` with probability `≤ 3/ℓ`
    for uniform nonces. -/
theorem completeness_prob (t : State) (X : PointVec 4) (s : ScalarVec 3)
    (h : IsCiphertextCommitmentEqual X s) (hX : inputGuard X) :
    -- `Pr_{y uniform} [¬ verify (prove y)] ≤ 3/ℓ`.
    uniformNonces 3 {y | ¬ verify t X (prove t X s y)} ≤ 3 / (ell : ℝ≥0∞) := by
  -- The probability is the share of failing nonces among the `ℓ³`.
  rw [uniformNonces_apply, show Fintype.card (ScalarVec 3) = ell ^ 3 by simp [ZMod.card]]
  -- At most `3·ℓ²` of them fail (`completeness_whp`), and `3·ℓ²/ℓ³ = 3/ℓ`.
  have hℓ : (ell : ℝ≥0∞) ^ 2 ≠ 0 := by simp [ell_prime.ne_zero]
  calc _ ≤ ((3 * ell ^ 2 : ℕ) : ℝ≥0∞) / ((ell ^ 3 : ℕ) : ℝ≥0∞) := by
        gcongr
        convert completeness_whp t X s h hX using 3
        exact Iff.rfl
    _ = 3 / (ell : ℝ≥0∞) := by
        push_cast
        rw [show (ell : ℝ≥0∞) ^ 3 = ell * ell ^ 2 by ring,
          ENNReal.mul_div_mul_right _ _ hℓ (by simp)]

/-- A2.1, correctness (batching): when the constraints fail, the batched check passes for at
    most two of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 4) (Y : PointVec 3) (c : Scalar) (z : ScalarVec 3)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 2 :=
  Sigma.batch_correct protocol X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.CiphertextCommitmentEquality.completeness_of_commitmentGuard' depends on axioms:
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
#print axioms ZkSdk.CiphertextCommitmentEquality.completeness_of_commitmentGuard

/--
info: 'ZkSdk.CiphertextCommitmentEquality.not_perfect_completeness' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCommitmentEquality.not_perfect_completeness

/--
info: 'ZkSdk.CiphertextCommitmentEquality.completeness_whp' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCommitmentEquality.completeness_whp

/--
info: 'ZkSdk.CiphertextCommitmentEquality.completeness_prob' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCommitmentEquality.completeness_prob

/--
info: 'ZkSdk.CiphertextCommitmentEquality.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.CiphertextCommitmentEquality.batch_correct

end ZkSdk.CiphertextCommitmentEquality
