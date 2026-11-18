/-
`Spec/ZeroCiphertext.lean` - A2.3, the zero-ciphertext proof. Target: `ZeroCiphertext`
(`scopes/ZkSdk.toml`).

Statement: the ciphertext `(C, D)` under the pubkey `P` encrypts `0`.
- instance `X = [P, C, D]`;
- witness `[s]`, the secret key of `P`;
- constraints `[s·P, s·D] = [H, C]`.
Why: `s·P = H` makes `s` the key of `P`, and then `s·D = C` makes the decryption
`C - s·D = 0·G` (`ElGamal.decrypt`).

A2.3 is `completeness` (an encryption of `0` under a well-formed keypair is proven) and
`batch_correct` (the batched check fails a wrong proof but for at most one `w`), instances of
`Sigma.completeness` and `Sigma.batch_correct`.
-/
import ZkSdk.Spec.Sigma
import ZkSdk.Spec.ElGamal

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.ZeroCiphertext

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- The zero-ciphertext proof: instance `[P, C, D]`, witness `[s]`, constraints
    `[s·P, s·D] = [H, C]`. -/
def protocol : Protocol 3 1 2 where
  lhs := fun X s => ![s 0 • X 0, s 0 • X 2]
  lhs_linear := fun X => ⟨fun a b => by ext i; fin_cases i <;> simp [add_smul],
    fun c a => by ext i; fin_cases i <;> simp [mul_smul]⟩
  rhs := fun X => ![H, X 1]
  sep := Transcript.zeroCiphertext
  context := [(b!"pubkey", [0]), (b!"ciphertext", [1, 2])]
  commitmentLabels := ![b!"Y_P", b!"Y_D"]
  responseLabels := ![b!"z"]

@[simp] theorem lhs_apply (P C D : Point) (s : Scalar) :
    protocol.lhs ![P, C, D] ![s] = ![s • P, s • D] := rfl

@[simp] theorem rhs_apply (P C D : Point) : protocol.rhs ![P, C, D] = ![H, C] := rfl

/-- The transcript absorbs all of `[P, C, D]`. -/
theorem absorbsInstance : protocol.AbsorbsInstance := by decide

/-! ### A2.3 -/

/-- A2.3, completeness: for a well-formed keypair `(P, s)` and an encryption `(C, D)` of `0`
    under `P`, the honest proof verifies. -/
theorem completeness (t : State) (kp : Keypair) (r y : Scalar) (hkp : IsKeypair kp) :
    let ct := encrypt kp.publicKey 0 r
    let X := ![kp.publicKey, ct.commitment, ct.handle]
    protocol.verify t X (protocol.prove t X ![kp.privateKey] ![y]) := by
  intro ct X
  refine Sigma.completeness protocol t X ![kp.privateKey] ![y] ?_
  simp [X, ct, encrypt, commit, smul_comm kp.privateKey r, hkp.2]

/-- A2.3, batching: when the constraints fail, the batched check passes for at most one of
    the `ℓ` values of `w`. -/
theorem batch_correct (X : PointVec 3) (Y : PointVec 2) (c : Scalar) (z : ScalarVec 1)
    (h : protocol.lhs X z ≠ c • protocol.rhs X + Y) :
    (Finset.univ.filter fun w : Scalar =>
      batch w (protocol.lhs X z - (c • protocol.rhs X + Y)) = 0).card ≤ 1 :=
  Sigma.batch_correct protocol X Y c z h

end ZkSdk.ZeroCiphertext
