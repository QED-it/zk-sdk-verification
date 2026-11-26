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
- completeness: an honest proof for two encryptions of the same amount passes `verify`
  (`completeness`).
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

/-! ### Instance absorption -/

/-- The instance as the sdk's `hash_context_into_transcript` absorbs it: both pubkeys, then each
    ciphertext as one message, its concatenation `C ‖ D`. -/
def context : Context 6 :=
  [(b!"first-pubkey", [0]), (b!"second-pubkey", [3]), (b!"first-ciphertext", [1, 2]),
    (b!"second-ciphertext", [4, 5])]

/-- The challenges depend on the whole instance: `context` lists every point. -/
theorem context_absorbs_instance : AbsorbsInstance context := by
  unfold AbsorbsInstance
  decide

/-! ### Prover and verifier -/

/-- The honest proof of `X`, on the transcript after the instance. -/
def prove (t : State) (X : PointVec 6) (s y : ScalarVec 3) : Proof 3 4 :=
  protocol.prove (absorbContext context X t) X s y

/-- A2.2, correctness: the ciphertext-ciphertext equality verifier the sdk's
    `CiphertextCiphertextEqualityProof::verify` is proven equivalent to (`verify_eq_verify`,
    `Bridge/Sigma/CiphertextCiphertextEquality.lean`). The input guard `P₁, P₂, C₁, D₁ ≠ 0` (not
    `C₂`, `D₂`: Token-2022's zero-initialized ciphertext is `(0, 0)`), the commitment guard
    `Y_0, Y_1, Y_2, Y_3 ≠ 0`, then `protocol.verify` on the transcript after the instance
    (`context`). -/
def verify (t : State) (X : PointVec 6) (π : Proof 3 4) : Prop :=
  X 0 ≠ 0 ∧ X 3 ≠ 0 ∧ X 1 ≠ 0 ∧ X 2 ≠ 0 ∧ π.Y 0 ≠ 0 ∧ π.Y 1 ≠ 0 ∧ π.Y 2 ≠ 0 ∧ π.Y 3 ≠ 0 ∧
    protocol.verify (absorbContext context X t) X π

/-! ### Properties -/

/-- A2.2, completeness: for a well-formed keypair `(P₁, s)`, an encryption `(C₁, D₁)` of `x`
    under `P₁` with randomness `r_enc`, and an encryption `(C₂, D₂)` of `x` under `P₂ ≠ 0` with
    randomness `r`, the honest proof passes `verify`, provided none of `C₁`, `D₁` and the
    commitments `Y` is the identity (which `verify` rejects). -/
theorem completeness (t : State) (kp : Keypair) (P₂ : Point) (x r_enc r y_s y_x y_r : Scalar)
    -- `P₁ ≠ 0` follows from `IsKeypair` (`s·P₁ = H ≠ 0`).
    (hkp : IsKeypair kp)
    -- The input guard: `P₂`, `C₁ = x·G + r_enc·H` and `D₁ = r_enc·P₁` are not the identity.
    (hP₂ : P₂ ≠ 0) (hC₁ : commit x r_enc ≠ 0) (hD₁ : r_enc ≠ 0)
    -- The commitment guard: `Y_1 = y_x·G + y_s·D₁` and `Y_2 = y_x·G + y_r·H` are not the
    -- identity, nor are `Y_0 = y_s·P₁` and `Y_3 = y_r·P₂`, as `y_s, y_r ≠ 0` and `P₁, P₂ ≠ 0`.
    (hy_s : y_s ≠ 0) (hY₁ : y_x • G + y_s • r_enc • kp.publicKey ≠ 0)
    (hY₂ : y_x • G + y_r • H ≠ 0) (hy_r : y_r ≠ 0) :
    let ct₁ := encrypt kp.publicKey x r_enc
    let ct₂ := encrypt P₂ x r
    -- Name the instance `X = [P₁, C₁, D₁, P₂, C₂, D₂]`.
    let X := ![kp.publicKey, ct₁.commitment, ct₁.handle, P₂, ct₂.commitment, ct₂.handle]
    verify t X (prove t X ![kp.privateKey, x, r] ![y_s, y_x, y_r]) := by
  intro ct₁ ct₂ X
  have hP₁ := hkp.publicKey_ne_zero
  refine ⟨hP₁, hP₂, ?_, ?_, ?_, ?_, ?_, ?_,
    Sigma.completeness protocol (absorbContext context X t) X ![kp.privateKey, x, r]
      ![y_s, y_x, y_r] ?_⟩
  all_goals simp [X, ct₁, ct₂, protocol, prove, Protocol.prove, encrypt, hC₁, hD₁, hy_s, hY₁,
    hY₂, hy_r, hP₁, hP₂]
  -- Check the constraints: `s·D₁ = r_enc·(s·P₁) = r_enc·H`.
  simp [hkp.2, commit, smul_comm kp.privateKey r_enc]

/-- A2.2, correctness (batching): when the constraints fail, the batched check passes for at
    most three of the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 6) (Y : PointVec 4) (c : Scalar) (z : ScalarVec 3)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 3 :=
  Sigma.batch_correct protocol X Y c z h

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.CiphertextCiphertextEquality.completeness' depends on axioms: [propext,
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
#guard_msgs in #print axioms ZkSdk.CiphertextCiphertextEquality.completeness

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
