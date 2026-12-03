/-
`Spec/Sigma/GroupedValidity3.lean` - A2.5, the grouped ciphertext validity proof with three
handles. Target: `Sigma` (`targets.toml`).

Statement: the grouped ciphertext `(C, D₁, D₂, D₃)` under the pubkeys `P₁`, `P₂`, `P₃` is
well-formed: it holds some amount `x` with one randomness `r` for all three handles.
- instance `X = [P₁, P₂, P₃, C, D₁, D₂, D₃]`;
- witness `[r, x]`: the randomness and the amount;
- constraints `[r·H + x·G, r·P₁, r·P₂, r·P₃] = [C, D₁, D₂, D₃]`.
Why: `C = x·G + r·H` and `Dᵢ = r·Pᵢ` make `(C, Dᵢ)` the encryption of `x` under `Pᵢ` with
randomness `r` (`ElGamal.encrypt`), for each `i`.

A2.5 against the spec verifier `verify`:
- correctness: the sdk's `GroupedCiphertext3HandlesValidityProof::verify` is equivalent to the
  spec's `verify` (`verify_eq_verify`, `Bridge/Sigma/GroupedValidity3.lean`); `batch_correct`
  relates its batched check to the constraints: a wrong proof passes it for at most three `w`;
- completeness holds with high probability only: an honest proof for a grouped encryption passes
  `verify` if it passes the commitment guard (`completeness_of_commitmentGuard`), which fails for
  some nonces (`not_perfect_completeness`) with probability `≤ 2/ℓ` (`completeness_whp`).
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.GroupedValidity3

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The grouped ciphertext validity proof with three handles: instance
    `[P₁, P₂, P₃, C, D₁, D₂, D₃]`, witness `[r, x]`, constraints
    `[r·H + x·G, r·P₁, r·P₂, r·P₃] = [C, D₁, D₂, D₃]`. -/
def protocol : Protocol 7 2 4 where
  -- Write `[r·H + x·G, r·P₁, r·P₂, r·P₃]`, with `X = [P₁, P₂, P₃, C, D₁, D₂, D₃]` and
  -- `s = [r, x]`.
  lhs := fun X s => ![s 0 • H + s 1 • G, s 0 • X 0, s 0 • X 1, s 0 • X 2]
  -- Write `[C, D₁, D₂, D₃]`.
  rhs := fun X => ![X 3, X 4, X 5, X 6]
  sep := Transcript.validity
  handles := some 3
  commitmentLabels := ![b!"Y_0", b!"Y_1", b!"Y_2", b!"Y_3"]
  responseLabels := ![b!"z_r", b!"z_x"]

/-- The relation the proof shows, on the instance `X = [P₁, P₂, P₃, C, D₁, D₂, D₃]` and the
    witness `s = [r, x]`: `(C, Dᵢ)` encrypts `x` under `Pᵢ` with randomness `r`, for each `i`. -/
def IsValidGroupedCiphertext3 (X : PointVec 7) (s : ScalarVec 2) : Prop :=
  encrypt (X 0) (s 1) (s 0) = (X 3, X 4) ∧ encrypt (X 1) (s 1) (s 0) = (X 3, X 5) ∧
    encrypt (X 2) (s 1) (s 0) = (X 3, X 6)

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: the three pubkeys, then the
    grouped ciphertext as one message, `C ‖ D₁ ‖ D₂ ‖ D₃`. -/
def context : Context 7 where
  entries := [(b!"first-pubkey", [0]), (b!"second-pubkey", [1]), (b!"third-pubkey", [2]),
    (b!"grouped-ciphertext", [3, 4, 5, 6])]

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witness `s = [r, x]` and the nonces `y = [y_r, y_x]`, on the
    transcript after the instance absorption. -/
def prove (t : State) (X : PointVec 7) (s y : ScalarVec 2) : Proof 2 4 :=
  protocol.prove (absorbContext context X t) X s y

/-- The input guard: `P₁, P₂, C ≠ 0` (not `P₃`: Token-2022's auditor pubkey can be the
    identity).
    Risk: the handles are not checked, so a ciphertext with `Dᵢ = 0` and `Pᵢ ≠ 0` passes; then
    `r = 0` and `C = x·G`, so `x` is hidden only by the discrete logarithm of `C`: a small `x`, or
    one in a known set, is found by computing `x·G` for each candidate until it equals `C`. -/
def inputGuard (X : PointVec 7) : Prop := X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 3 ≠ 0

/-- The commitment guard: `Y_0, Y_1, Y_2 ≠ 0`. `Y_3 = y_r·P₃` cannot be checked: if `P₃ = 0`,
    then `Y_3 = 0`. Nor is it needed: if `P₃ ≠ 0`, the honest proof has `Y_3 ≠ 0`, as `y_r ≠ 0`
    (`Y_1 = y_r·P₁ ≠ 0`). -/
def commitmentGuard (π : Proof 2 4) : Prop := π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0 ∧ π.Y 2 ≠ 0

/-- The grouped ciphertext validity verifier: `inputGuard`, `commitmentGuard`, then
    `protocol.verify` on the transcript after the instance absorption (`context`). -/
def verify (t : State) (X : PointVec 7) (π : Proof 2 4) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧ protocol.verify (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.5, completeness under the commitment guard: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof passes `verify` if it passes the
    commitment guard. -/
theorem completeness_of_commitmentGuard (t : State) (X : PointVec 7) (s y : ScalarVec 2)
    -- `s` is a witness for `X`.
    (h : IsValidGroupedCiphertext3 X s)
    -- The input and commitment guards.
    (hX : inputGuard X) (hY : commitmentGuard (prove t X s y)) :
    verify t X (prove t X s y) := by
  refine ⟨hX, hY, Sigma.completeness protocol _ X s y ?_⟩
  -- Check the constraints: `C = r·H + x·G`, `D₁ = r·P₁`, `D₂ = r·P₂` and `D₃ = r·P₃`.
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only [encrypt, commit, Prod.mk.injEq] at h₁ h₂ h₃
  ext i
  fin_cases i <;> simp_all [protocol, add_comm]

/-- A2.5, completeness is not perfect: for an instance `X` and a witness `s` in the relation that
    pass the input guard, the nonces `y = 0` make the honest proof fail `verify`. -/
theorem not_perfect_completeness (t : State) (X : PointVec 7) (s : ScalarVec 2)
    -- The witness satisfies the constraints, and the input guard holds (unused in the proof).
    (_h : IsValidGroupedCiphertext3 X s) (_hX : inputGuard X) :
    ¬ verify t X (prove t X s 0) := by
  -- The nonces `y = 0` give `Y_0 = 0·H + 0·G = 0`, which the commitment guard rejects.
  refine fun hv => hv.2.1.1 ?_
  simp [prove, Protocol.prove, protocol]

open Classical in
/-- A2.5, completeness with high probability: for an instance `X` and a witness `s` in the
    relation that pass the input guard, the honest proof fails `verify` for at most `2·ℓ` of the
    `ℓ²` nonces, a probability `≤ 2/ℓ` for uniform nonces. -/
theorem completeness_whp (t : State) (X : PointVec 7) (s : ScalarVec 2)
    (h : IsValidGroupedCiphertext3 X s) (hX : inputGuard X) :
    (Finset.univ.filter fun y : ScalarVec 2 => ¬ verify t X (prove t X s y)).card ≤ 2 * ell := by
  -- By `completeness_of_commitmentGuard`, the proof fails `verify` only if it fails the
  -- commitment guard.
  have mono : ∀ {α : Type} [Fintype α] (p q : α → Prop) [DecidablePred p] [DecidablePred q],
      (∀ a, p a → q a) → (Finset.univ.filter p).card ≤ (Finset.univ.filter q).card :=
    fun p q _ _ hpq => Finset.card_le_card fun a ha => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact hpq a ha
  refine le_trans (mono _ (fun y => ¬ commitmentGuard (prove t X s y))
    fun y hv hY => hv (completeness_of_commitmentGuard t X s y h hX hY)) ?_
  -- With `y = [y_r, y_x]`, the guard fails iff `y` is in `A₀ = {y_r·H + y_x·G = 0}` or
  -- `A₁ = {y_r = 0}` (`Y_1 = y_r·P₁` and `Y_2 = y_r·P₂`, `P₁, P₂ ≠ 0`).
  have hY : ∀ y : ScalarVec 2, ¬ commitmentGuard (prove t X s y) ↔
      y 0 • H + y 1 • G = 0 ∨ y 0 = 0 := by
    intro y
    simp [commitmentGuard, prove, Protocol.prove, protocol, hX.1, hX.2.1]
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

/-- A2.5, correctness (batching): when the constraints fail, the batched check passes for at
    most three of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 7) (Y : PointVec 4) (c : Scalar) (z : ScalarVec 2)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 3 :=
  Sigma.batch_correct protocol X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.GroupedValidity3.completeness_of_commitmentGuard' depends on axioms:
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
#print axioms ZkSdk.GroupedValidity3.completeness_of_commitmentGuard

/--
info: 'ZkSdk.GroupedValidity3.not_perfect_completeness' depends on axioms:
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
#print axioms ZkSdk.GroupedValidity3.not_perfect_completeness

/--
info: 'ZkSdk.GroupedValidity3.completeness_whp' depends on axioms:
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
#print axioms ZkSdk.GroupedValidity3.completeness_whp

/--
info: 'ZkSdk.GroupedValidity3.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.GroupedValidity3.batch_correct

end ZkSdk.GroupedValidity3
