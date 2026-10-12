/-
`Spec/ElGamal.lean` - twisted ElGamal keypairs (A1.3). Target: `ElGamal`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/encryption/elgamal.rs`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code will be proven. In twisted ElGamal, a secret key is a nonzero scalar `s` and
its public key is `P = s⁻¹·H`.
`Bridge/ElGamal.lean` shows `ElGamalPubkey::new` and `ElGamalKeypair::new` compute `keypair`.
-/
import ZkSdk.Interface.Curve

namespace ZkSdk.ElGamal

open ZkSdk.Curve

/-- A twisted ElGamal keypair: a public key and its private key. -/
structure Keypair where
  publicKey : Point
  privateKey : Scalar

/-- The keypair `(s⁻¹ • H, s)` of secret `s`, or `none` for `s = 0`. -/
noncomputable def keypair (s : Scalar) : Option Keypair :=
  if s = 0 then none else some ⟨s⁻¹ • H, s⟩

/-- A1.3, a well-formed keypair: a nonzero secret, and a pubkey the secret maps back to `H`.
    `s • P = H` is the relation decryption uses and the pubkey-validity proof (A2.8) proves. -/
def IsKeypair (kp : Keypair) : Prop := kp.privateKey ≠ 0 ∧ kp.privateKey • kp.publicKey = H

/-- A1.3, a zero secret is rejected by keypair. -/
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
  · simp only [keypair, hs, if_false]
    refine ⟨⟨hs, ?_⟩, trivial⟩
    -- `s • (s⁻¹ • H) = (s * s⁻¹) • H = 1 • H = H`.
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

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

end ZkSdk.ElGamal
