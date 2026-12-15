/-
`Spec/Sigma/ZeroCiphertext.lean` - A2.3, the zero-ciphertext proof.
Target: `Sigma` (`targets.toml`).

Statement: the ciphertext `(C, D)` under the pubkey `P` encrypts `0`.
- instance `X = [P, C, D]`;
- witness `[s]`: the secret key of `P`;
- constraints `[s·P, s·D] = [H, C]`.
Why: `s·P = H` makes `s` the key of `P`, and then `s·D = C` makes the decryption
`C - s·D = 0·G` (`ElGamal.decrypt`).

A2.3 against the spec verifier `verify`:
- correctness: the sdk's `ZeroCiphertextProof::verify` is equivalent to the spec's `verify`
  (`verify_eq_verify`, `Bridge/Sigma/ZeroCiphertext.lean`); `batch_correct` relates its batched
  check to the constraints: a wrong proof passes it for at most one `w`;
- completeness, with high probability only: an honest proof passes `verify` iff it passes the
  commitment guard (`completeness_iff`), which fails with probability `≤ 1/ℓ` (`completeness_prob`).
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.ZeroCiphertext

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The transcript's separator and labels. -/
def labels : Labels 1 2 where
  sep := Transcript.zeroCiphertext
  commitmentLabels := ![b!"Y_P", b!"Y_D"]
  responseLabels := ![b!"z"]

/-- The zero-ciphertext proof: instance `[P, C, D]`, witness `[s]`, constraints
    `[s·P, s·D] = [H, C]`. -/
def protocol : Protocol 3 1 2 where
  toLabels := labels
  -- Write `[s·P, s·D]`, with `X = [P, C, D]`.
  lhs := fun X s => ![s 0 • X 0, s 0 • X 2]
  -- Write `[H, C]`.
  rhs := fun X => ![H, X 1]

/-- The relation the proof shows, on the instance `X = [P, C, D]` and the witness `s = [s]`: `s`
    is the key of `P`, and `(C, D)` decrypts to `0` under `s`. -/
def IsZeroCiphertext (X : PointVec 3) (s : ScalarVec 1) : Prop :=
  IsKeypair ⟨X 0, s 0⟩ ∧ decrypt (s 0) (X 1, X 2) = 0

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: `C` and `D` as one message,
    their concatenation `C ‖ D`. -/
def context : Context 3 where
  entries := [(b!"pubkey", [0]), (b!"ciphertext", [1, 2])]

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witness `s = [s]` and the nonce `y = [y]`, on the transcript
    after the instance absorption. -/
def prove (t : State) (X : PointVec 3) (s y : ScalarVec 1) : Proof 1 2 :=
  protocol.prove (absorbContext context X t) X s y

/-- The input guard: `P, C, D ≠ 0` (the checked `D`: `findings.md`, A2). -/
def inputGuard (X : PointVec 3) : Prop := X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 2 ≠ 0

/-- The commitment guard: `Y_P ≠ 0` (not `Y_D`: for an honest proof, `Y_D = y·D` is nonzero iff
    `Y_P = y·P` is, as `P, D ≠ 0`). -/
def commitmentGuard (π : Proof 1 2) : Prop := π.Y 0 ≠ 0

/-- The zero-ciphertext verifier: `inputGuard`, `commitmentGuard`, then `protocol.verify` on the
    transcript after the instance absorption (`context`). -/
def verify (t : State) (X : PointVec 3) (π : Proof 1 2) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧ protocol.verify (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.3, completeness: for `X` passing the input guard, the honest proof passes `verify` iff it
    passes the commitment guard. Not perfect: `y = 0` gives `Y_P = 0`. -/
theorem completeness_iff (t : State) (X : PointVec 3) (s y : ScalarVec 1)
    (h : IsZeroCiphertext X s) (hX : inputGuard X) :
    verify t X (prove t X s y) ↔ commitmentGuard (prove t X s y) := by
  refine ⟨fun hv => hv.2.1, fun hY => ⟨hX, hY, Sigma.completeness protocol _ X s y ?_⟩⟩
  -- Check the constraints: `s·P = H` and `C = s·D` (decryption).
  obtain ⟨⟨-, hP⟩, hD⟩ := h
  rw [decrypt, sub_eq_zero] at hD
  ext i
  fin_cases i <;> simp_all [protocol]

open scoped ENNReal in
/-- A2.3, completeness with high probability: the honest proof fails `verify` with probability
    `≤ 1/ℓ` over a uniform nonce. -/
theorem completeness_prob (t : State) (X : PointVec 3) (s : ScalarVec 1)
    (h : IsZeroCiphertext X s) (hX : inputGuard X) :
    uniformNonces 1 {y | ¬ verify t X (prove t X s y)} ≤ 1 / (ell : ℝ≥0∞) := by
  -- A failing proof has `Y_P = 0` (`completeness_iff`).
  refine (MeasureTheory.measure_mono fun y hv => ?_).trans
    ((commitment_zero_prob protocol X ![0] fun i => ?_).trans_eq (by simp))
  · by_contra hY
    exact hv ((completeness_iff t X s y h hX).mpr
      (by simpa [commitmentGuard, prove, Protocol.prove] using hY))
  -- `Y_P = y·P` is not zero for every `y`: `P ≠ 0`.
  fin_cases i
  exact ⟨![1], by simpa [protocol] using hX.1⟩

/-- A2.3, correctness (batching): when the constraints fail, the batched check passes for at
    most one of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 3) (Y : PointVec 2) (c : Scalar) (z : ScalarVec 1)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 1 :=
  Sigma.batch_correct protocol X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.ZeroCiphertext.completeness_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.ZeroCiphertext.completeness_iff

/--
info: 'ZkSdk.ZeroCiphertext.completeness_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.ZeroCiphertext.completeness_prob

/--
info: 'ZkSdk.ZeroCiphertext.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ZeroCiphertext.batch_correct

end ZkSdk.ZeroCiphertext
