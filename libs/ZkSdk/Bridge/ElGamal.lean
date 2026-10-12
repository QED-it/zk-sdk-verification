-- A1.3 on the extracted code: `ElGamalPubkey::new` and `ElGamalKeypair::new` compute the spec's
-- `keypair`, the spec's `none` being their `assert!(s != &Scalar::ZERO)` failure.
-- Every keypair constructor goes through `ElGamalPubkey::new` except `new_for_tests` and
-- serde `Deserialize`, which is not extracted.
-- Per target, built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).
import ZkSdk.Model.ElGamal.Funs
import ZkSdk.Spec.ElGamal

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk.Curve

/-- A1.3, refinement: `ElGamalPubkey::new` is the public half of `keypair`. -/
theorem ZkSdk.ElGamal.pubkey_new_eq_keypair (s : Scalar) :
    encryption.elgamal.ElGamalPubkey.new s =
      Result.ofOption ((keypair s).map Keypair.publicKey) .assertionFailure := by
  by_cases hs : s = 0 <;>
    simp [hs, keypair, Result.ofOption, encryption.elgamal.ElGamalPubkey.new,
      curve25519_dalek.scalar.Scalar.ZERO, core.cmp.PartialEq.ne.default,
      curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq, liftFun2, massert,
      curve25519_dalek.scalar.Scalar.invert, encryption.pedersen.pedersen_h,
      curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul]

/-- A1.3, refinement: `ElGamalKeypair::new` is `keypair`, as an `ElGamalKeypair` record. -/
theorem ZkSdk.ElGamal.keypair_new_eq_keypair (s : Scalar) :
    encryption.elgamal.ElGamalKeypair.new s =
      Result.ofOption
        ((keypair s).map fun kp => { «public» := kp.publicKey, secret := kp.privateKey })
        .assertionFailure := by
  by_cases hs : s = 0 <;>
    simp [hs, encryption.elgamal.ElGamalKeypair.new, pubkey_new_eq_keypair, keypair,
      Result.ofOption]

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.ElGamal.pubkey_new_eq_keypair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.pubkey_new_eq_keypair

/--
info: 'ZkSdk.ElGamal.keypair_new_eq_keypair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.keypair_new_eq_keypair
