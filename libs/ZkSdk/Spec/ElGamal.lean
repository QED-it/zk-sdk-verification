/-
`Spec/ElGamal.lean` - twisted ElGamal (theorems A1.3, A1.4), per the zk-token design:
secret a nonzero scalar (asserted by `ElGamalPubkey::new`), pubkey `P = s⁻¹·H`,
ciphertext `(C, D) = (x·G + r·H, r·P)`, decryption `C - s·D = x·G`. Amount recovery
from `x·G` is `discrete_log.rs`, excluded by scope, so A1.4 is stated at the
group-element level. All proven; no `sorry`.
-/
import ZkSdk.Spec.Pedersen

noncomputable section

namespace ZkSdk.ElGamal

open ZkSdk.Curve

/-! ### Keypairs (A1.3) -/

/-- `ElGamalPubkey::new`: `P = s⁻¹ • H`. -/
def pubkeyOf (s : Scalar) : Point := s⁻¹ • H

/-- A1.3 predicate, in the inverse-free form decryption consumes. -/
def IsKeypair (P : Point) (s : Scalar) : Prop := s ≠ 0 ∧ s • P = H

/-- A1.3: keygen from any nonzero scalar yields a well-formed keypair. -/
theorem isKeypair_pubkeyOf {s : Scalar} (hs : s ≠ 0) : IsKeypair (pubkeyOf s) s :=
  ⟨hs, by rw [pubkeyOf, smul_smul, mul_inv_cancel₀ hs, one_smul]⟩

/-- A1.3, why zero is rejected: its would-be pubkey is the identity point. -/
theorem pubkeyOf_zero : pubkeyOf 0 = 0 := by rw [pubkeyOf, inv_zero, zero_smul]

/-- A well-formed pubkey is never the identity, so it survives A1.7's guard. -/
theorem IsKeypair.pubkey_ne_zero {P : Point} {s : Scalar} (h : IsKeypair P s) : P ≠ 0 :=
  fun hP => H_ne_zero (by rw [← h.2, hP, smul_zero])

/-- The converse of `isKeypair_pubkeyOf`: a well-formed keypair's pubkey *is* `pubkeyOf` of
    its secret. What the sigma verifiers over `s⁻¹·H` (A2.8) need to use `IsKeypair`. -/
theorem IsKeypair.pubkey_eq {P : Point} {s : Scalar} (h : IsKeypair P s) : P = pubkeyOf s := by
  rw [pubkeyOf, ← h.2, smul_smul, inv_mul_cancel₀ h.1, one_smul]

/-! ### Ciphertexts (A1.4) -/

/-- `ElGamalCiphertext`: Pedersen commitment plus decrypt handle. -/
@[ext]
structure Ciphertext where
  commitment : Point
  handle : Point

/-- `ElGamalCiphertext::to_bytes`: 64 bytes, commitment then handle. What every sigma
    verifier absorbs under its ciphertext label, so this encoding is the surface of the
    A2.4-A2.6 binding obligations. -/
def Ciphertext.toBytes (ct : Ciphertext) : Bytes :=
  pointBytes ct.commitment ++ pointBytes ct.handle

/-- The componentwise `Add`/`Sub`/`Mul` impls of `elgamal.rs`. -/
instance : Add Ciphertext := ⟨fun c d => ⟨c.commitment + d.commitment, c.handle + d.handle⟩⟩
instance : Sub Ciphertext := ⟨fun c d => ⟨c.commitment - d.commitment, c.handle - d.handle⟩⟩
instance : SMul Scalar Ciphertext := ⟨fun a c => ⟨a • c.commitment, a • c.handle⟩⟩

/-- `ElGamal::encrypt_with` (`encrypt` is this at a random opening). -/
def encryptWith (P : Point) (x r : Scalar) : Ciphertext := ⟨Pedersen.commit x r, r • P⟩

/-- `ElGamal::decrypt` at the group-element level: `C - s·D`. -/
def decryptPoint (s : Scalar) (ct : Ciphertext) : Point := ct.commitment - s • ct.handle

/-- **A1.4 round trip**: decryption under the matching keypair yields `x·G`. -/
theorem decryptPoint_encryptWith {P : Point} {s : Scalar} (h : IsKeypair P s)
    (x r : Scalar) : decryptPoint s (encryptWith P x r) = x • G := by
  simp only [decryptPoint, encryptWith, Pedersen.commit, smul_comm s r P, h.2]
  abel

/-- **A1.4 homomorphism**, addition (balance arithmetic). -/
theorem encryptWith_add (P : Point) (x₁ r₁ x₂ r₂ : Scalar) :
    encryptWith P x₁ r₁ + encryptWith P x₂ r₂ = encryptWith P (x₁ + x₂) (r₁ + r₂) := by
  ext
  · exact Pedersen.commit_add x₁ r₁ x₂ r₂
  · exact (add_smul r₁ r₂ P).symm

/-- **A1.4 homomorphism**, subtraction (a transfer's balance deduction). -/
theorem encryptWith_sub (P : Point) (x₁ r₁ x₂ r₂ : Scalar) :
    encryptWith P x₁ r₁ - encryptWith P x₂ r₂ = encryptWith P (x₁ - x₂) (r₁ - r₂) := by
  ext
  · exact Pedersen.commit_sub x₁ r₁ x₂ r₂
  · exact (sub_smul r₁ r₂ P).symm

/-- **A1.4 homomorphism**, scalar multiplication (challenge-power folding). -/
theorem smul_encryptWith (a : Scalar) (P : Point) (x r : Scalar) :
    a • encryptWith P x r = encryptWith P (a * x) (a * r) := by
  ext
  · show a • Pedersen.commit x r = Pedersen.commit (a * x) (a * r)
    simp only [Pedersen.commit, smul_add, smul_smul]
  · exact smul_smul a r P

end ZkSdk.ElGamal
