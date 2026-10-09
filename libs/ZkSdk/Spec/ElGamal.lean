/-
`Spec/ElGamal.lean` - twisted ElGamal keypairs (A1.3). Target: `ElGamal`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/encryption/elgamal.rs`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code will be proven. In twisted ElGamal, a secret key is a nonzero scalar `s` and
its public key is `P = s⁻¹·H`. `Bridge/ElGamal.lean` shows `ElGamalPubkey::new` computes it
and rejects `s = 0`.
-/
import ZkSdk.Interface.Curve

namespace ZkSdk.ElGamal

open ZkSdk.Curve

/-- The public key of secret `s`: `P = s⁻¹ • H`. -/
noncomputable def pubkeyOf (s : Scalar) : Point := s⁻¹ • H

/-- A1.3, a well-formed keypair: a nonzero secret, and a pubkey the secret maps back to `H`.
    `s • P = H` is the relation decryption uses and the pubkey-validity proof (A2.8) proves. -/
def IsKeypair (P : Point) (s : Scalar) : Prop := s ≠ 0 ∧ s • P = H

/-- A1.3: a nonzero secret yields a well-formed keypair. -/
theorem isKeypair_pubkeyOf {s : Scalar} (hs : s ≠ 0) : IsKeypair (pubkeyOf s) s := by
  sorry

end ZkSdk.ElGamal
