-- A1.3 on the extracted code: `ElGamalPubkey::new`, and so `ElGamalKeypair::new`, rejects a
-- zero secret; `ElGamalKeypair::new` otherwise builds a well-formed keypair.
-- Every keypair constructor goes through `ElGamalPubkey::new` except `new_for_tests`
-- and serde `Deserialize`, which is not extracted.
-- Per target, built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).
import ZkSdk.Model.ElGamal.Funs
import ZkSdk.Spec.ElGamal

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk.Curve

/-- A1.3, zero rejected: `ElGamalPubkey::new` fails its `assert!(s != &Scalar::ZERO)`. -/
theorem ZkSdk.ElGamal.pubkey_new_zero :
    encryption.elgamal.ElGamalPubkey.new (0 : Scalar) = fail .assertionFailure := by
  sorry

/-- A1.3, zero rejected on keypairs: `ElGamalKeypair::new` fails on a zero secret, through
    `ElGamalPubkey::new` (`pubkey_new_zero`). -/
theorem ZkSdk.ElGamal.keypair_new_zero :
    encryption.elgamal.ElGamalKeypair.new (0 : Scalar) = fail .assertionFailure := by
  sorry

/-- A1.3, well-formedness: on a nonzero secret `s`, `ElGamalKeypair::new` succeeds with a
    well-formed keypair (`IsKeypair`) that holds `s`. -/
theorem ZkSdk.ElGamal.keypair_new_isKeypair {s : Scalar} (hs : s ≠ 0) :
    encryption.elgamal.ElGamalKeypair.new s
      ⦃ kp => IsKeypair kp.«public» kp.secret ∧ kp.secret = s ⦄ := by
  sorry
