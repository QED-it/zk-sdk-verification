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
- completeness, with high probability only: an honest proof passes `verify` iff it passes the
  commitment guard (`completeness_iff`), which fails with probability `≤ 2/ℓ` (`completeness_prob`).
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.GroupedValidity3

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The transcript's separator and labels. -/
def labels : Labels 2 4 where
  sep := Transcript.validity
  handles := some 3
  commitmentLabels := ![b!"Y_0", b!"Y_1", b!"Y_2", b!"Y_3"]
  responseLabels := ![b!"z_r", b!"z_x"]

/-- The grouped ciphertext validity proof with three handles: instance
    `[P₁, P₂, P₃, C, D₁, D₂, D₃]`, witness `[r, x]`, constraints
    `[r·H + x·G, r·P₁, r·P₂, r·P₃] = [C, D₁, D₂, D₃]`. -/
def protocol : Protocol 7 2 4 where
  toLabels := labels
  -- Write `[r·H + x·G, r·P₁, r·P₂, r·P₃]`, with `X = [P₁, P₂, P₃, C, D₁, D₂, D₃]` and
  -- `s = [r, x]`.
  lhs := fun X s => ![s 0 • H + s 1 • G, s 0 • X 0, s 0 • X 1, s 0 • X 2]
  -- Write `[C, D₁, D₂, D₃]`.
  rhs := fun X => ![X 3, X 4, X 5, X 6]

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
    identity; the unchecked handles: `m0.md`, A2 findings). -/
def inputGuard (X : PointVec 7) : Prop := X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 3 ≠ 0

/-- The commitment guard: `Y_0, Y_1, Y_2 ≠ 0` (not `Y_3`, the identity when `P₃` is). Nor needed:
    if `P₃ ≠ 0`, the honest `Y_3 = y_r·P₃ ≠ 0`, as `Y_1 = y_r·P₁ ≠ 0` gives `y_r ≠ 0`. -/
def commitmentGuard (π : Proof 2 4) : Prop := π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0 ∧ π.Y 2 ≠ 0

/-- The grouped ciphertext validity verifier: `inputGuard`, `commitmentGuard`, then
    `protocol.verify` on the transcript after the instance absorption (`context`). -/
def verify (t : State) (X : PointVec 7) (π : Proof 2 4) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧ protocol.verify (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.5, completeness: for `X` passing the input guard, the honest proof passes `verify` iff it
    passes the commitment guard. Not perfect: `y = 0` gives `Y_0 = 0`. -/
theorem completeness_iff (t : State) (X : PointVec 7) (s y : ScalarVec 2)
    (h : IsValidGroupedCiphertext3 X s) (hX : inputGuard X) :
    verify t X (prove t X s y) ↔ commitmentGuard (prove t X s y) := by
  refine ⟨fun hv => hv.2.1, fun hY => ⟨hX, hY, Sigma.completeness protocol _ X s y ?_⟩⟩
  -- Check the constraints: `C = x·G + r·H` and `Dᵢ = r·Pᵢ`.
  simp only [IsValidGroupedCiphertext3, encrypt, commit, Prod.mk.injEq] at h
  ext i
  fin_cases i <;> simp [protocol, ← h, add_comm]

open scoped ENNReal in
/-- A2.5, completeness with high probability: the honest proof fails `verify` with probability
    `≤ 2/ℓ` over uniform nonces. -/
theorem completeness_prob (t : State) (X : PointVec 7) (s : ScalarVec 2)
    (h : IsValidGroupedCiphertext3 X s) (hX : inputGuard X) :
    uniformNonces 2 {y | ¬ verify t X (prove t X s y)} ≤ 2 / (ell : ℝ≥0∞) := by
  -- A failing proof has `Y_0` or `Y_1` zero (`completeness_iff`): `Y_2 = y_r·P₂ = 0`, `P₂ ≠ 0`,
  -- gives `y_r = 0`.
  refine (MeasureTheory.measure_mono fun y hv => ?_).trans
    (commitment_zero_prob protocol X ![0, 1] fun i => ?_)
  · by_contra hY
    exact hv ((completeness_iff t X s y h hX).mpr (by
      simpa [commitmentGuard, prove, Protocol.prove, protocol, Fin.forall_fin_succ, hX.1, hX.2.1]
        using hY))
  -- Neither is zero for every `y`: `Y_0` holds `y_x·G`; `Y_1 = y_r·P₁`, `P₁ ≠ 0`.
  fin_cases i
  · exact ⟨![0, 1], by simp [protocol, G_ne_zero]⟩
  · exact ⟨![1, 0], by simpa [protocol] using hX.1⟩

/-- A2.5, correctness (batching): when the constraints fail, the batched check passes for at
    most three of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 7) (Y : PointVec 4) (c : Scalar) (z : ScalarVec 2)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 3 :=
  Sigma.batch_correct protocol X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.GroupedValidity3.completeness_iff' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity3.completeness_iff

/--
info: 'ZkSdk.GroupedValidity3.completeness_prob' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity3.completeness_prob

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
