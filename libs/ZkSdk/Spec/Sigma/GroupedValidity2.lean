/-
`Spec/Sigma/GroupedValidity2.lean` - A2.4, the grouped ciphertext validity proof with two
handles. Target: `Sigma` (`targets.toml`).

Statement: the grouped ciphertext `(C, D₁, D₂)` under the pubkeys `P₁`, `P₂` is well-formed: it
holds some amount `x` with one randomness `r` for both handles.
- instance `X = [P₁, P₂, C, D₁, D₂]`;
- witness `[r, x]`: the randomness and the amount;
- constraints `[r·H + x·G, r·P₁, r·P₂] = [C, D₁, D₂]`.
Why: `C = x·G + r·H` and `Dᵢ = r·Pᵢ` make `(C, Dᵢ)` the encryption of `x` under `Pᵢ` with
randomness `r` (`ElGamal.encrypt`), for each `i`.

A2.4 against the spec verifier `verify`:
- correctness: the sdk's `GroupedCiphertext2HandlesValidityProof::verify` is equivalent to the
  spec's `verify` (`verify_eq_verify`, `Bridge/Sigma/GroupedValidity2.lean`); `batch_correct`
  relates its batched check to the constraints: a wrong proof passes it for at most two `w`;
- completeness, with high probability only: an honest proof passes `verify` iff it passes the
  commitment guard (`completeness_iff`), which fails with probability `≤ 2/ℓ` (`completeness_prob`).
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.GroupedValidity2

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The transcript's separator and labels. -/
def labels : Labels 2 3 where
  sep := Transcript.validity
  handles := some 2
  commitmentLabels := ![b!"Y_0", b!"Y_1", b!"Y_2"]
  responseLabels := ![b!"z_r", b!"z_x"]

/-- The grouped ciphertext validity proof with two handles: instance `[P₁, P₂, C, D₁, D₂]`,
    witness `[r, x]`, constraints `[r·H + x·G, r·P₁, r·P₂] = [C, D₁, D₂]`. -/
def protocol : Protocol 5 2 3 where
  toLabels := labels
  -- Write `[r·H + x·G, r·P₁, r·P₂]`, with `X = [P₁, P₂, C, D₁, D₂]` and `s = [r, x]`.
  lhs := fun X s => ![s 0 • H + s 1 • G, s 0 • X 0, s 0 • X 1]
  -- Write `[C, D₁, D₂]`.
  rhs := fun X => ![X 2, X 3, X 4]

/-- The relation the proof shows, on the instance `X = [P₁, P₂, C, D₁, D₂]` and the witness
    `s = [r, x]`: `(C, Dᵢ)` encrypts `x` under `Pᵢ` with randomness `r`, for each `i`. -/
def IsValidGroupedCiphertext2 (X : PointVec 5) (s : ScalarVec 2) : Prop :=
  encrypt (X 0) (s 1) (s 0) = (X 2, X 3) ∧ encrypt (X 1) (s 1) (s 0) = (X 2, X 4)

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: both pubkeys, then the
    grouped ciphertext as one message, `C ‖ D₁ ‖ D₂`. -/
def context : Context 5 where
  entries := [(b!"first-pubkey", [0]), (b!"second-pubkey", [1]),
    (b!"grouped-ciphertext", [2, 3, 4])]

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witness `s = [r, x]` and the nonces `y = [y_r, y_x]`, on the
    transcript after the instance absorption. -/
def prove (t : State) (X : PointVec 5) (s y : ScalarVec 2) : Proof 2 3 :=
  protocol.prove (absorbContext context X t) X s y

/-- The input guard: `P₁, C ≠ 0` (not `P₂`: Token-2022's auditor pubkey can be the identity; the
    unchecked handles: `m0.md`, A2 findings). -/
def inputGuard (X : PointVec 5) : Prop := X 0 ≠ 0 ∧ X 2 ≠ 0

/-- The commitment guard: `Y_0, Y_1 ≠ 0` (not `Y_2`, the identity when `P₂` is). Nor needed: if
    `P₂ ≠ 0`, the honest `Y_2 = y_r·P₂ ≠ 0`, as `Y_1 = y_r·P₁ ≠ 0` gives `y_r ≠ 0`. -/
def commitmentGuard (π : Proof 2 3) : Prop := π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0

/-- The grouped ciphertext validity verifier: `inputGuard`, `commitmentGuard`, then
    `protocol.verify` on the transcript after the instance absorption (`context`). -/
def verify (t : State) (X : PointVec 5) (π : Proof 2 3) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧ protocol.verify (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.4, completeness: for `X` passing the input guard, the honest proof passes `verify` iff it
    passes the commitment guard. Not perfect: `y = 0` gives `Y_0 = 0`. -/
theorem completeness_iff (t : State) (X : PointVec 5) (s y : ScalarVec 2)
    (h : IsValidGroupedCiphertext2 X s) (hX : inputGuard X) :
    verify t X (prove t X s y) ↔ commitmentGuard (prove t X s y) := by
  refine ⟨fun hv => hv.2.1, fun hY => ⟨hX, hY, Sigma.completeness protocol _ X s y ?_⟩⟩
  -- Check the constraints: `C = x·G + r·H` and `Dᵢ = r·Pᵢ`.
  simp only [IsValidGroupedCiphertext2, encrypt, commit, Prod.mk.injEq] at h
  ext i
  fin_cases i <;> simp [protocol, ← h, add_comm]

open scoped ENNReal in
/-- A2.4, completeness with high probability: the honest proof fails `verify` with probability
    `≤ 2/ℓ` over uniform nonces. -/
theorem completeness_prob (t : State) (X : PointVec 5) (s : ScalarVec 2)
    (h : IsValidGroupedCiphertext2 X s) (hX : inputGuard X) :
    uniformNonces 2 {y | ¬ verify t X (prove t X s y)} ≤ 2 / (ell : ℝ≥0∞) := by
  -- A failing proof has `Y_0` or `Y_1` zero (`completeness_iff`).
  refine (MeasureTheory.measure_mono fun y hv => ?_).trans
    (commitment_zero_prob protocol X ![0, 1] fun i => ?_)
  · by_contra hY
    exact hv ((completeness_iff t X s y h hX).mpr
      (by simpa [commitmentGuard, prove, Protocol.prove, Fin.forall_fin_succ] using hY))
  -- Neither is zero for every `y`: `Y_0` holds `y_x·G`; `Y_1 = y_r·P₁`, `P₁ ≠ 0`.
  fin_cases i
  · exact ⟨![0, 1], by simp [protocol, G_ne_zero]⟩
  · exact ⟨![1, 0], by simpa [protocol] using hX.1⟩

/-- A2.4, correctness (batching): when the constraints fail, the batched check passes for at
    most two of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 5) (Y : PointVec 3) (c : Scalar) (z : ScalarVec 2)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 2 :=
  Sigma.batch_correct protocol X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.GroupedValidity2.completeness_iff' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity2.completeness_iff

/--
info: 'ZkSdk.GroupedValidity2.completeness_prob' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity2.completeness_prob

/--
info: 'ZkSdk.GroupedValidity2.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.GroupedValidity2.batch_correct

end ZkSdk.GroupedValidity2
