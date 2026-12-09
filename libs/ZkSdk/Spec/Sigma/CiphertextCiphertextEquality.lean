/-
`Spec/Sigma/CiphertextCiphertextEquality.lean` - A2.2, the ciphertext-ciphertext equality proof.
Target: `Sigma` (`targets.toml`).

Statement: the ciphertext `(C₁, D₁)` under the pubkey `P₁` and the ciphertext `(C₂, D₂)` under
the pubkey `P₂` hold the same amount `x`.
- instance `X = [P₁, C₁, D₁, P₂, C₂, D₂]`;
- witness `[s, x, r]`: the secret key of `P₁`, the amount and the randomness of `(C₂, D₂)`;
- constraints `[s·P₁, x·G + s·D₁, x·G + r·H, r·P₂] = [H, C₁, C₂, D₂]`.
Why: `s·P₁ = H` makes `s` the key of `P₁`, then `x·G + s·D₁ = C₁` makes the decryption
`C₁ - s·D₁ = x·G` (`ElGamal.decrypt`), and `x·G + r·H = C₂`, `r·P₂ = D₂` make `(C₂, D₂)` the
encryption of `x` under `P₂` with randomness `r` (`ElGamal.encrypt`).

A2.2 against the spec verifier `verify`:
- correctness: the sdk's `CiphertextCiphertextEqualityProof::verify` is equivalent to the spec's
  `verify` (`verify_eq_verify`, `Bridge/Sigma/CiphertextCiphertextEquality.lean`); `batch_correct`
  relates its batched check to the constraints: a wrong proof passes it for at most three `w`;
- completeness holds with high probability only: an honest proof for two encryptions of the
  same amount passes `verify` if it passes the commitment guard
  (`completeness_of_commitmentGuard`), which fails for some nonces (`not_perfect_completeness`),
  but for at most `4·ℓ²` of the `ℓ³` (`completeness_whp`): with probability `≤ 4/ℓ` for uniform
  nonces (`completeness_prob`).
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.CiphertextCiphertextEquality

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The ciphertext-ciphertext equality proof: instance `[P₁, C₁, D₁, P₂, C₂, D₂]`, witness
    `[s, x, r]`, constraints `[s·P₁, x·G + s·D₁, x·G + r·H, r·P₂] = [H, C₁, C₂, D₂]`. -/
def protocol : Protocol 6 3 4 where
  -- Write `[s·P₁, x·G + s·D₁, x·G + r·H, r·P₂]`, with `X = [P₁, C₁, D₁, P₂, C₂, D₂]` and
  -- `s = [s, x, r]`.
  lhs := fun X s => ![s 0 • X 0, s 1 • G + s 0 • X 2, s 1 • G + s 2 • H, s 2 • X 3]
  -- Write `[H, C₁, C₂, D₂]`.
  rhs := fun X => ![H, X 1, X 4, X 5]
  sep := Transcript.ciphertextCiphertextEquality
  commitmentLabels := ![b!"Y_0", b!"Y_1", b!"Y_2", b!"Y_3"]
  responseLabels := ![b!"z_s", b!"z_x", b!"z_r"]

/-- The relation the proof shows, on the instance `X = [P₁, C₁, D₁, P₂, C₂, D₂]` and the witness
    `s = [s, x, r]`: `s` is the key of `P₁`, `(C₁, D₁)` decrypts to `x·G` under `s`, and
    `(C₂, D₂)` encrypts `x` under `P₂` with randomness `r`. -/
def IsCiphertextCiphertextEqual (X : PointVec 6) (s : ScalarVec 3) : Prop :=
  IsKeypair ⟨X 0, s 0⟩ ∧ decrypt (s 0) (X 1, X 2) = s 1 • G ∧
    encrypt (X 3) (s 1) (s 2) = (X 4, X 5)

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: both pubkeys, then each
    ciphertext as one message, its concatenation `C ‖ D`. -/
def context : Context 6 where
  entries := [(b!"first-pubkey", [0]), (b!"second-pubkey", [3]), (b!"first-ciphertext", [1, 2]),
    (b!"second-ciphertext", [4, 5])]

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witness `s = [s, x, r]` and the nonces `y = [y_s, y_x, y_r]`,
    on the transcript after the instance absorption. -/
def prove (t : State) (X : PointVec 6) (s y : ScalarVec 3) : Proof 3 4 :=
  protocol.prove (absorbContext context X t) X s y

/-- The input guard: `P₁, C₁, D₁, P₂ ≠ 0`, not `C₂`, `D₂`: Token-2022's zero-initialized
    ciphertext is `(0, 0)`. Risk: `D₂` is not checked even when `C₂ ≠ 0`. As `P₂ ≠ 0`, `D₂ = 0`
    means `r = 0`, so `C₂ = x·G`: `x` is hidden only by the discrete logarithm of `C₂`, and a
    small `x`, or one in a known set, is found by trying candidates. -/
def inputGuard (X : PointVec 6) : Prop := X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 2 ≠ 0 ∧ X 3 ≠ 0

/-- The commitment guard: `Y_0, Y_1, Y_2, Y_3 ≠ 0`. -/
def commitmentGuard (π : Proof 3 4) : Prop := π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0 ∧ π.Y 2 ≠ 0 ∧ π.Y 3 ≠ 0

/-- The ciphertext-ciphertext equality verifier: `inputGuard`, `commitmentGuard`, then
    `protocol.verify` on the transcript after the instance absorption (`context`). -/
def verify (t : State) (X : PointVec 6) (π : Proof 3 4) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧ protocol.verify (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.2, completeness under the commitment guard: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof passes `verify` if it passes the
    commitment guard. -/
theorem completeness_of_commitmentGuard (t : State) (X : PointVec 6) (s y : ScalarVec 3)
    -- `s` is a witness for `X`.
    (h : IsCiphertextCiphertextEqual X s)
    -- The input and commitment guards.
    (hX : inputGuard X) (hY : commitmentGuard (prove t X s y)) :
    verify t X (prove t X s y) := by
  refine ⟨hX, hY, Sigma.completeness protocol _ X s y ?_⟩
  -- Check the constraints: `s·P₁ = H`, `C₁ = x·G + s·D₁` (decryption), `C₂ = x·G + r·H` and
  -- `D₂ = r·P₂`.
  obtain ⟨⟨-, hP⟩, hD₁, hE₂⟩ := h
  rw [decrypt, sub_eq_iff_eq_add] at hD₁
  simp only [encrypt, commit, Prod.mk.injEq] at hE₂
  ext i
  fin_cases i <;> simp_all [protocol]

/-- A2.2, completeness is not perfect: for an instance `X` and a witness `s` in the relation that
    pass the input guard, the nonces `y = 0` make the honest proof fail `verify`. -/
theorem not_perfect_completeness (t : State) (X : PointVec 6) (s : ScalarVec 3)
    -- The witness satisfies the constraints, and the input guard holds (unused in the proof).
    (_h : IsCiphertextCiphertextEqual X s) (_hX : inputGuard X) :
    ¬ verify t X (prove t X s 0) := by
  -- The nonces `y = 0` give `Y_0 = 0·P₁ = 0`, which the commitment guard rejects.
  refine fun hv => hv.2.1.1 ?_
  simp [prove, Protocol.prove, protocol]

open Classical in
/-- A2.2, completeness with high probability: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof fails `verify` for at most `4·ℓ²` of the
    `ℓ³` nonces, a probability `≤ 4/ℓ` for uniform nonces. -/
theorem completeness_whp (t : State) (X : PointVec 6) (s : ScalarVec 3)
    (h : IsCiphertextCiphertextEqual X s) (hX : inputGuard X) :
    (Finset.univ.filter fun y : ScalarVec 3 => ¬ verify t X (prove t X s y)).card ≤
      4 * ell ^ 2 := by
  -- By `completeness_of_commitmentGuard`, the proof fails `verify` only if it fails the
  -- commitment guard.
  refine le_trans (card_filter_le_of_imp _ (fun y => ¬ commitmentGuard (prove t X s y))
    fun y hv hY => hv (completeness_of_commitmentGuard t X s y h hX hY)) ?_
  -- With `y = [y_s, y_x, y_r]`, the guard fails iff `y` is in `A₀ = {y_s = 0}` (`Y_0 = y_s·P₁`,
  -- `P₁ ≠ 0`), `A₁ = {y_x·G + y_s·D₁ = 0}`, `A₂ = {y_x·G + y_r·H = 0}` or `A₃ = {y_r = 0}`
  -- (`Y_3 = y_r·P₂`, `P₂ ≠ 0`).
  have hY : ∀ y : ScalarVec 3, ¬ commitmentGuard (prove t X s y) ↔
      ((y 0 = 0 ∨ y 1 • G + y 0 • X 2 = 0) ∨ y 1 • G + y 2 • H = 0) ∨ y 2 = 0 := by
    intro y
    simp [commitmentGuard, prove, Protocol.prove, protocol, hX.1, hX.2.2.2]
    tauto
  -- `|A₀ ∪ A₁ ∪ A₂ ∪ A₃| ≤ |A₀| + |A₁| + |A₂| + |A₃|`, with `|Aᵢ| ≤ ℓ²` each.
  simp_rw [hY, Finset.filter_or]
  refine (Finset.card_union_le _ _).trans ?_
  refine (Nat.add_le_add_right (Finset.card_union_le _ _) _).trans ?_
  refine (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _).trans ?_
  refine le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_)
    (show ell ^ 2 + ell ^ 2 + ell ^ 2 + ell ^ 2 ≤ 4 * ell ^ 2 by omega)
  -- `A₀`: `(y_x, y_r)` gives `y`, as `y_s = 0`.
  -- So, `|A₀| ≤ ℓ²`.
  · refine card_filter_le_ell_sq _ (fun y => (y 1, y 2)) fun y y' hy hy' he => ?_
    simp only [Prod.mk.injEq] at he
    exact scalarVec_ext3 y y' (hy.trans hy'.symm) he.1 he.2
  -- `A₁`: `(y_s, y_r)` gives `y`, as `y_x·G = -(y_s·D₁)` gives `y_x` (`smulG_injective`).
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
  -- `A₃`: `(y_s, y_x)` gives `y`, as `y_r = 0`.
  -- So, `|A₃| ≤ ℓ²`.
  · refine card_filter_le_ell_sq _ (fun y => (y 0, y 1)) fun y y' hy hy' he => ?_
    simp only [Prod.mk.injEq] at he
    exact scalarVec_ext3 y y' he.1 he.2 (hy.trans hy'.symm)

open Classical in
open scoped ENNReal in
/-- A2.2, completeness with high probability: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof fails `verify` with probability `≤ 4/ℓ`
    for uniform nonces. -/
theorem completeness_prob (t : State) (X : PointVec 6) (s : ScalarVec 3)
    (h : IsCiphertextCiphertextEqual X s) (hX : inputGuard X) :
    -- `Pr_{y uniform} [¬ verify (prove y)] ≤ 4/ℓ`.
    uniformNonces 3 {y | ¬ verify t X (prove t X s y)} ≤ 4 / (ell : ℝ≥0∞) := by
  -- The probability is the share of failing nonces among the `ℓ³`.
  rw [uniformNonces_apply, show Fintype.card (ScalarVec 3) = ell ^ 3 by simp [ZMod.card]]
  -- At most `4·ℓ²` of them fail (`completeness_whp`), and `4·ℓ²/ℓ³ = 4/ℓ`.
  have hℓ : (ell : ℝ≥0∞) ^ 2 ≠ 0 := by simp [ell_prime.ne_zero]
  calc _ ≤ ((4 * ell ^ 2 : ℕ) : ℝ≥0∞) / ((ell ^ 3 : ℕ) : ℝ≥0∞) := by
        gcongr
        convert completeness_whp t X s h hX using 3
        exact Iff.rfl
    _ = 4 / (ell : ℝ≥0∞) := by
        push_cast
        rw [show (ell : ℝ≥0∞) ^ 3 = ell * ell ^ 2 by ring,
          ENNReal.mul_div_mul_right _ _ hℓ (by simp)]

/-- A2.2, correctness (batching): when the constraints fail, the batched check passes for at
    most three of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 6) (Y : PointVec 4) (c : Scalar) (z : ScalarVec 3)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 3 :=
  Sigma.batch_correct protocol X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.CiphertextCiphertextEquality.completeness_of_commitmentGuard' depends on axioms:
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
#print axioms ZkSdk.CiphertextCiphertextEquality.completeness_of_commitmentGuard

/--
info: 'ZkSdk.CiphertextCiphertextEquality.not_perfect_completeness' depends on axioms:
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
#print axioms ZkSdk.CiphertextCiphertextEquality.not_perfect_completeness

/--
info: 'ZkSdk.CiphertextCiphertextEquality.completeness_whp' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCiphertextEquality.completeness_whp

/--
info: 'ZkSdk.CiphertextCiphertextEquality.completeness_prob' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCiphertextEquality.completeness_prob

/--
info: 'ZkSdk.CiphertextCiphertextEquality.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.CiphertextCiphertextEquality.batch_correct

end ZkSdk.CiphertextCiphertextEquality
