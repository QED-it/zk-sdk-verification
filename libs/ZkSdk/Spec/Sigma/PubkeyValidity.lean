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
- completeness: an honest proof for a well-formed keypair passes `verify` (`completeness`).

The sdk neither absorbs `z` nor draws `w` (`Spec/Sigma/Protocol.lean`): `protocol.verify` still
decides as it does, since `batch` ignores `w` at `m = 1`.
-/
import ZkSdk.Spec.Sigma.Protocol
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.PubkeyValidity

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The pubkey validity proof: instance `[P]`, witness `[s⁻¹]`, constraint `[s⁻¹·H] = [P]`. -/
def protocol : Protocol 1 1 1 where
  -- Write `[s⁻¹·H]`, with `s = [s⁻¹]`.
  lhs := fun _ s => ![s 0 • H]
  -- Write `[P]`, with `X = [P]`.
  rhs := fun X => ![X 0]
  sep := Transcript.pubkey
  commitmentLabels := ![b!"Y"]
  -- Label `z`, which the sdk never absorbs.
  responseLabels := ![b!"z"]

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it. -/
def context : Context 1 :=
  [(b!"pubkey", [0])]

/-- The challenges depend on the whole instance: `context` lists every point. -/
theorem context_absorbs_instance : AbsorbsInstance context := by
  unfold AbsorbsInstance
  decide

/-! ### Prover and verifier -/

/-- The honest proof of `X`, on the transcript after the instance. -/
def prove (t : State) (X : PointVec 1) (s y : ScalarVec 1) : Proof 1 1 :=
  protocol.prove (absorbContext context X t) X s y

/-- A2.8, correctness: the pubkey validity verifier the sdk's `PubkeyValidityProof::verify` is
    proven equivalent to (`verify_eq_verify`, `Bridge/Sigma/PubkeyValidity.lean`). The input
    guard `P ≠ 0`, the commitment guard `Y ≠ 0`, then `protocol.verify` on the transcript after
    the instance (`context`). -/
def verify (t : State) (X : PointVec 1) (π : Proof 1 1) : Prop :=
  X 0 ≠ 0 ∧ π.Y 0 ≠ 0 ∧ protocol.verify (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.8, completeness: for a well-formed keypair `(P, s)`, the honest proof passes `verify`,
    provided the nonce `y` is nonzero (else `Y = y·H` is the identity, which `verify`
    rejects). -/
theorem completeness (t : State) (kp : Keypair) (y : Scalar)
    -- `P ≠ 0` follows from `IsKeypair` (`s·P = H ≠ 0`).
    (hkp : IsKeypair kp)
    -- The commitment guard: `Y = y·H` is not the identity, as `y ≠ 0` and `H ≠ 0`.
    (hy : y ≠ 0) :
    -- Name the instance `X = [P]`.
    let X := ![kp.publicKey]
    verify t X (prove t X ![kp.privateKey⁻¹] ![y]) := by
  intro X
  refine ⟨hkp.publicKey_ne_zero, ?_,
    Sigma.completeness protocol (absorbContext context X t) X ![kp.privateKey⁻¹] ![y] ?_⟩
  · simp [protocol, prove, Protocol.prove, hy, H_ne_zero]
  -- Check the constraint: `s⁻¹·H = s⁻¹·(s·P) = P`.
  simp [X, protocol, ← hkp.2, smul_smul, inv_mul_cancel₀ hkp.1]

/-- A2.8, correctness (batching): when the constraint fails, the check passes for no `w`: with
    one constraint, `batch` is the constraint itself. -/
theorem batch_correct (X : PointVec 1) (Y : PointVec 1) (c : Scalar) (z : ScalarVec 1)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card = 0 :=
  Nat.le_zero.mp (Sigma.batch_correct protocol X Y c z h)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.PubkeyValidity.completeness' depends on axioms: [propext,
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
#guard_msgs in #print axioms ZkSdk.PubkeyValidity.completeness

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
