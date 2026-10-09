-- A1.3 on the extracted code: `ElGamalPubkey::new`, and so `ElGamalKeypair::new`, rejects a
-- zero secret; `ElGamalKeypair::new` otherwise builds a well-formed keypair.
-- Every keypair constructor goes through `ElGamalPubkey::new` except `new_for_tests`
-- and serde `Deserialize`, which is not extracted.
-- Per target, built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).
import ZkSdk.Model.ElGamal.Funs
import ZkSdk.Spec.ElGamal

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk.Curve

/-- `ElGamalPubkey::new` unfolded: its `assert!` on `s ≠ 0`, then `s⁻¹ • H`. -/
private theorem pubkey_new_eq (s : Scalar) :
    encryption.elgamal.ElGamalPubkey.new s =
      if s = 0 then fail .assertionFailure else ok (s⁻¹ • H) := by
  by_cases hs : s = 0 <;>
    simp [hs, encryption.elgamal.ElGamalPubkey.new, curve25519_dalek.scalar.Scalar.ZERO,
      core.cmp.PartialEq.ne.default, curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq,
      liftFun2, massert, curve25519_dalek.scalar.Scalar.invert, encryption.pedersen.pedersen_h,
      curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul]

/-- A1.3, zero rejected: `ElGamalPubkey::new` fails its `assert!(s != &Scalar::ZERO)`. -/
theorem ZkSdk.ElGamal.pubkey_new_zero :
    encryption.elgamal.ElGamalPubkey.new (0 : Scalar) = fail .assertionFailure := by
  simp [pubkey_new_eq]

/-- A1.3, zero rejected on keypairs: `ElGamalKeypair::new` fails on a zero secret, through
    `ElGamalPubkey::new` (`pubkey_new_zero`). -/
theorem ZkSdk.ElGamal.keypair_new_zero :
    encryption.elgamal.ElGamalKeypair.new (0 : Scalar) = fail .assertionFailure := by
  simp [encryption.elgamal.ElGamalKeypair.new, pubkey_new_zero]

/-- A1.3, well-formedness: on a nonzero secret `s`, `ElGamalKeypair::new` succeeds with a
    well-formed keypair (`IsKeypair`) that holds `s`. -/
theorem ZkSdk.ElGamal.keypair_new_isKeypair {s : Scalar} (hs : s ≠ 0) :
    encryption.elgamal.ElGamalKeypair.new s
      ⦃ kp => IsKeypair kp.«public» kp.secret ∧ kp.secret = s ⦄ := by
  simp [encryption.elgamal.ElGamalKeypair.new, pubkey_new_eq, hs]
  exact isKeypair_pubkeyOf hs

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.ElGamal.pubkey_new_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.pubkey_new_zero

/--
info: 'ZkSdk.ElGamal.keypair_new_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.keypair_new_zero

/--
info: 'ZkSdk.ElGamal.keypair_new_isKeypair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.keypair_new_isKeypair
