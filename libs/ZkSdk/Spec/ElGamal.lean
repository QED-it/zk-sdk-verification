/-
`Spec/ElGamal.lean` - twisted ElGamal keypairs (A1.3) and encryption (A1.4). Target: `ElGamal`
(`targets.toml`). Source: `zk-sdk/src/encryption/elgamal.rs`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code is proven. In twisted ElGamal, a secret key is a nonzero scalar `s` and its
public key is `P = s⁻¹·H`. A ciphertext of `x` under `P` with opening `r` is the Pedersen
commitment `x·G + r·H` and the decrypt handle `r·P`.
`Bridge/ElGamal.lean` refines `keypair`, `encrypt`, `decrypt` and the ciphertext `+`, `-` and
`•` to the extracted code; its header lists what is covered.
-/
import ZkSdk.Spec.Pedersen

namespace ZkSdk.ElGamal

open ZkSdk.Curve ZkSdk.Pedersen

/-- A twisted ElGamal keypair: a public key and its private key. -/
structure Keypair where
  publicKey : Point
  privateKey : Scalar

/-- The keypair with public key `s⁻¹·H` and private key `s`, or `none` for `s = 0`. -/
noncomputable def keypair (s : Scalar) : Option Keypair :=
  if s = 0 then none else some ⟨s⁻¹ • H, s⟩

/-- A1.3, a well-formed keypair: a nonzero secret, and a pubkey the secret maps back to `H`.
    `s·P = H` (secret `s`, public key `P`) is the relation decryption uses and the
    pubkey-validity proof (A2.8) proves. -/
def IsKeypair (kp : Keypair) : Prop := kp.privateKey ≠ 0 ∧ kp.privateKey • kp.publicKey = H

/-- A1.3, a zero secret is rejected by `keypair`. -/
theorem keypair_rejects_zero : keypair 0 = none := by
  simp [keypair]

/-- A1.3, well-formedness: `keypair` fails only on a zero secret, and otherwise returns a
    well-formed keypair holding `s`. -/
theorem keypair_isKeypair (s : Scalar) :
    match keypair s with
    | none => s = 0
    | some kp => IsKeypair kp ∧ kp.privateKey = s := by
  by_cases hs : s = 0
  -- case 1: s = 0
  · simp [keypair, hs]
  -- case 2: s ≠ 0
  · simp only [keypair, hs, ite_false]
    refine ⟨⟨hs, ?_⟩, trivial⟩
    -- `s • (s⁻¹ • H) = (s * s⁻¹) • H = 1 • H = H`.
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

/-- A well-formed keypair's public key is not the identity: else `H = s·0 = 0`. -/
theorem IsKeypair.publicKey_ne_zero {kp : Keypair} (h : IsKeypair kp) : kp.publicKey ≠ 0 :=
  fun h0 => H_ne_zero (by rw [← h.2, h0, smul_zero])

/-- A twisted ElGamal ciphertext: a Pedersen commitment and a decrypt handle.
    A pair, so that `+`, `-` and `•` are Mathlib's componentwise ones. -/
abbrev Ciphertext := Point × Point

/-- The Pedersen commitment `C` of a ciphertext. -/
@[simp] abbrev Ciphertext.commitment (c : Ciphertext) : Point := c.1

/-- The decrypt handle `D` of a ciphertext. -/
@[simp] abbrev Ciphertext.handle (c : Ciphertext) : Point := c.2

/-- Encryption `Enc_P(x, r)` of `x` under pubkey `P` with opening `r`: `(x·G + r·H, r·P)`. -/
noncomputable def encrypt (P : Point) (x r : Scalar) : Ciphertext :=
  (commit x r, r • P)

/-- Decryption `Dec_s(c)` of ciphertext `c` with secret `s`, to the point `C - s·D`, which is
    `x·G` for `c = Enc_P(x, r)` and a well-formed keypair `(P, s)`.
    Recovering `x` would take the discrete log of `x·G`, which is out of scope. -/
noncomputable def decrypt (s : Scalar) (c : Ciphertext) : Point :=
  c.commitment - s • c.handle

/-- A1.4, round-trip: `Dec_s(Enc_P(x, r)) = x·G` where `(P, s)` is a well-formed keypair. -/
theorem elgamal_roundtrip {kp : Keypair} (x r : Scalar) (h : IsKeypair kp) :
    decrypt kp.privateKey (encrypt kp.publicKey x r) = x • G := by
  simp [decrypt, encrypt, commit, smul_comm kp.privateKey r, h.2]

/-- A1.4, additive homomorphism: `Enc_P(x₁, r₁) + Enc_P(x₂, r₂) = Enc_P(x₁ + x₂, r₁ + r₂)`. -/
theorem encrypt_add (P : Point) (x₁ x₂ r₁ r₂ : Scalar) :
    encrypt P x₁ r₁ + encrypt P x₂ r₂ = encrypt P (x₁ + x₂) (r₁ + r₂) := by
  simp [encrypt, commit, add_smul]; abel

/-- A1.4, subtractive homomorphism: `Enc_P(x₁, r₁) - Enc_P(x₂, r₂) = Enc_P(x₁ - x₂, r₁ - r₂)`. -/
theorem encrypt_sub (P : Point) (x₁ x₂ r₁ r₂ : Scalar) :
    encrypt P x₁ r₁ - encrypt P x₂ r₂ = encrypt P (x₁ - x₂) (r₁ - r₂) := by
  simp [encrypt, commit, sub_smul]; abel

/-- A1.4, scalar homomorphism: `k·Enc_P(x, r) = Enc_P(k·x, k·r)`. -/
theorem encrypt_smul (P : Point) (k x r : Scalar) :
    k • encrypt P x r = encrypt P (k * x) (k * r) := by
  simp [encrypt, commit, smul_add, smul_smul]

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.ElGamal.keypair_rejects_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.keypair_rejects_zero

/--
info: 'ZkSdk.ElGamal.keypair_isKeypair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.keypair_isKeypair

/--
info: 'ZkSdk.ElGamal.elgamal_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.elgamal_roundtrip

/--
info: 'ZkSdk.ElGamal.encrypt_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.encrypt_add

/--
info: 'ZkSdk.ElGamal.encrypt_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.encrypt_sub

/--
info: 'ZkSdk.ElGamal.encrypt_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.encrypt_smul

end ZkSdk.ElGamal
