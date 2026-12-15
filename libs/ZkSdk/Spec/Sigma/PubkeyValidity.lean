/-
`Spec/Sigma/PubkeyValidity.lean` - A2.8, the pubkey validity proof.
Target: `Sigma` (`targets.toml`).

Statement: the prover knows the secret key `s` of the pubkey `P`.
- instance `X = [P]`;
- witness `[s⁻¹]`: the inverse of the secret key of `P`;
- constraint `[s⁻¹·H] = [P]`.
Why: `s⁻¹·H = P` is `s·P = H` (`ElGamal.IsKeypair`) for `s ≠ 0`.

A2.8 against the spec verifier `verify`:
- correctness: the sdk's `PubkeyValidityProof::verify` is equivalent to the spec's `verify`
  (`verify_eq_verify`, `Bridge/Sigma/PubkeyValidity.lean`); `batch_correct` relates its check to the
  constraint: with one constraint there is no batching, so a wrong proof never passes it;
- completeness, with high probability only: an honest proof passes `verify` iff it passes the
  commitment guard (`completeness_iff`), which fails with probability `≤ 1/ℓ` (`completeness_prob`).

The sdk neither absorbs `z` nor draws `w` (`Spec/Sigma/Protocol.lean`): `protocol.verify` still
decides as it does, since `batch` ignores `w` at `m = 1`.
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.PubkeyValidity

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The transcript's separator and labels. -/
def labels : Labels 1 1 where
  sep := Transcript.pubkey
  commitmentLabels := ![b!"Y"]
  -- Label `z`, which the sdk never absorbs.
  responseLabels := ![b!"z"]

/-- The pubkey validity proof: instance `[P]`, witness `[s⁻¹]`, constraint `[s⁻¹·H] = [P]`. -/
def protocol : Protocol 1 1 1 where
  toLabels := labels
  -- Write `[s⁻¹·H]`, with `s = [s⁻¹]`.
  lhs := fun _ s => ![s 0 • H]
  -- Write `[P]`, with `X = [P]`.
  rhs := fun X => ![X 0]

/-- The relation the proof shows, on the instance `X = [P]` and the witness `s = [s⁻¹]`: `s` is
    the key of `P`. -/
def IsValidPubkey (X : PointVec 1) (s : ScalarVec 1) : Prop :=
  IsKeypair ⟨X 0, (s 0)⁻¹⟩

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it. -/
def context : Context 1 where
  entries := [(b!"pubkey", [0])]

/-! ### Prover and verifier -/

/-- The honest proof of `X` from the witness `s = [s⁻¹]` and the nonce `y = [y]`, on the
    transcript after the instance absorption. -/
def prove (t : State) (X : PointVec 1) (s y : ScalarVec 1) : Proof 1 1 :=
  protocol.prove (absorbContext context X t) X s y

/-- The input guard: `P ≠ 0`. -/
def inputGuard (X : PointVec 1) : Prop := X 0 ≠ 0

/-- The commitment guard: `Y ≠ 0`. -/
def commitmentGuard (π : Proof 1 1) : Prop := π.Y 0 ≠ 0

/-- The pubkey validity verifier: `inputGuard`, `commitmentGuard`, then `protocol.verify` on the
    transcript after the instance absorption (`context`). -/
def verify (t : State) (X : PointVec 1) (π : Proof 1 1) : Prop :=
  inputGuard X ∧ commitmentGuard π ∧ protocol.verify (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.8, completeness: for `X` passing the input guard, the honest proof passes `verify` iff it
    passes the commitment guard. Not perfect: `y = 0` gives `Y = 0`. -/
theorem completeness_iff (t : State) (X : PointVec 1) (s y : ScalarVec 1)
    -- `hX` follows from `h` (`IsKeypair.publicKey_ne_zero`): kept as in the other sigma proofs.
    (h : IsValidPubkey X s) (hX : inputGuard X) :
    verify t X (prove t X s y) ↔ commitmentGuard (prove t X s y) := by
  refine ⟨fun hv => hv.2.1, fun hY => ⟨hX, hY, Sigma.completeness protocol _ X s y ?_⟩⟩
  -- Check the constraint: `s⁻¹·H = s⁻¹·(s·P) = P`.
  have hs : s 0 ≠ 0 := by simpa using h.1
  ext i
  fin_cases i
  simp [protocol, ← h.2, smul_smul, mul_inv_cancel₀ hs]

open scoped ENNReal in
/-- A2.8, completeness with high probability: the honest proof fails `verify` with probability
    `≤ 1/ℓ` over a uniform nonce. -/
theorem completeness_prob (t : State) (X : PointVec 1) (s : ScalarVec 1)
    (h : IsValidPubkey X s) (hX : inputGuard X) :
    uniformNonces 1 {y | ¬ verify t X (prove t X s y)} ≤ 1 / (ell : ℝ≥0∞) := by
  -- A failing proof has `Y = 0` (`completeness_iff`).
  refine (MeasureTheory.measure_mono fun y hv => ?_).trans
    ((commitment_zero_prob protocol X id fun i => ?_).trans_eq (by simp))
  · by_contra hY
    exact hv ((completeness_iff t X s y h hX).mpr
      (by simpa [commitmentGuard, prove, Protocol.prove] using hY))
  -- `Y = y·H` is not zero for every `y`: `H ≠ 0`.
  fin_cases i
  exact ⟨![1], by simp [protocol, H_ne_zero]⟩

/-- A2.8, correctness (batching): when the constraint fails, the check passes for no `w`: with
    one constraint, `batch` is the constraint itself. -/
theorem batch_correct (X : PointVec 1) (Y : PointVec 1) (c : Scalar) (z : ScalarVec 1)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card = 0 :=
  Nat.le_zero.mp (Sigma.batch_correct protocol X Y c z h)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.PubkeyValidity.completeness_iff' depends on axioms: [propext,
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
#print axioms ZkSdk.PubkeyValidity.completeness_iff

/--
info: 'ZkSdk.PubkeyValidity.completeness_prob' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 H_ne_zero,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.PubkeyValidity.completeness_prob

/--
info: 'ZkSdk.PubkeyValidity.batch_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.PubkeyValidity.batch_correct

end ZkSdk.PubkeyValidity
