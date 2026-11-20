/-
`Spec/Sigma/CiphertextCommitmentEquality.lean` - A2.1, the ciphertext-commitment equality proof.
Target: `CiphertextCommitmentEquality` (`targets.toml`).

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
- completeness: an honest proof for an encryption and a commitment of the same amount passes
  `verify` (`completeness`).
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
  domSep := Transcript.ciphertextCommitmentEquality
  handles := none
  -- Absorb `C` and `D` as one message, their concatenation `C ‖ D`.
  context := [(b!"pubkey", [0]), (b!"ciphertext", [1, 2]), (b!"commitment", [3])]
  commitmentLabels := ![b!"Y_0", b!"Y_1", b!"Y_2"]
  responseLabels := ![b!"z_s", b!"z_x", b!"z_r"]

/-! ### A2.1 -/

/-- A2.1, correctness: the ciphertext-commitment equality verifier the sdk's
    `CiphertextCommitmentEqualityProof::verify` is proven equivalent to (`verify_eq_verify`,
    `Bridge/Sigma/CiphertextCommitmentEquality.lean`). The input guard `P, C, D, C' ≠ 0`, the
    commitment guard `Y_0, Y_1, Y_2 ≠ 0`, then `protocol.verify`. -/
def verify (t : State) (X : PointVec 4) (π : Proof 3 3) : Prop :=
  X 0 ≠ 0 ∧ X 1 ≠ 0 ∧ X 2 ≠ 0 ∧ X 3 ≠ 0 ∧ π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0 ∧ π.Y 2 ≠ 0 ∧
    protocol.verify t X π

/-- A2.1, completeness: for a well-formed keypair `(P, s)`, an encryption `(C, D)` of `x` under
    `P` with randomness `r_enc` and a commitment `C'` to `x` with opening `r`, the honest proof
    passes `verify`, provided none of `C`, `D`, `C'` and the commitments `Y` is the identity
    (which `verify` rejects). -/
theorem completeness (t : State) (kp : Keypair) (x r_enc r y_s y_x y_r : Scalar)
    -- `P ≠ 0` follows from `IsKeypair` (`s·P = H ≠ 0`).
    (hkp : IsKeypair kp)
    -- The input guard: `C = x·G + r_enc·H` and `C' = x·G + r·H` are not the identity, nor is
    -- `D = r_enc·P`, as `r_enc ≠ 0` and `P ≠ 0`.
    (hC : commit x r_enc ≠ 0) (hr_enc : r_enc ≠ 0) (hC' : commit x r ≠ 0)
    -- The commitment guard: `Y_1 = y_x·G + y_s·D` and `Y_2 = y_x·G + y_r·H` are not the
    -- identity, nor is `Y_0 = y_s·P`, as `y_s ≠ 0` and `P ≠ 0`.
    (hy_s : y_s ≠ 0) (hY₁ : y_x • G + y_s • r_enc • kp.publicKey ≠ 0)
    (hY₂ : y_x • G + y_r • H ≠ 0) :
    let ct := encrypt kp.publicKey x r_enc
    -- Name the instance `X = [P, C, D, C']`.
    let X := ![kp.publicKey, ct.commitment, ct.handle, commit x r]
    verify t X (protocol.prove t X ![kp.privateKey, x, r] ![y_s, y_x, y_r]) := by
  intro ct X
  -- Show `P ≠ 0`: else `H = s·P = 0`.
  have hP : kp.publicKey ≠ 0 := fun h => H_ne_zero (by rw [← hkp.2, h, smul_zero])
  refine ⟨hP, ?_, ?_, ?_, ?_, ?_, ?_,
    Sigma.completeness protocol t X ![kp.privateKey, x, r] ![y_s, y_x, y_r] ?_⟩
  all_goals simp [X, ct, protocol, Protocol.prove, encrypt, hC, hr_enc, hC', hy_s, hY₁, hY₂, hP]
  -- Check the constraints: `s·D = r_enc·(s·P) = r_enc·H`.
  simp [hkp.2, commit, smul_comm kp.privateKey r_enc]

/-- A2.1, correctness (batching): when the constraints fail, the batched check passes for at
    most two of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 4) (Y : PointVec 3) (c : Scalar) (z : ScalarVec 3)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 2 :=
  Sigma.batch_correct protocol X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.CiphertextCommitmentEquality.completeness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 H_ne_zero,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs in #print axioms ZkSdk.CiphertextCommitmentEquality.completeness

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
