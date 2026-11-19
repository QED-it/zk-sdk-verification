-- A1.5 on the extracted code:
-- `derive_confidential_keys_from_ikm` computes `Spec/Derivation.lean`'s `deriveKeys`, within
-- the sdk's bounds on `ikm`'s length, and builds the keypair as `Spec/ElGamal.lean`'s `keypair`.
-- `derive_confidential_keys_from_signature` is `derive_confidential_keys_from_ikm` on the
-- signature's 64 bytes, the all-zero default signature rejected.
-- `ElGamalSecretKey::from_seed` computes `elgamalSecret`, within the same bounds.
-- Not covered: `derive_confidential_keys`, which signs through a `Signer` (the signature is
-- external); the `SeedDerivable` wrappers around `from_seed` (`Box<dyn Error>`); `AeKey`'s
-- `from_seed` (`auth_encryption.rs`, out of scope).
-- Per target, built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).
import ZkSdk.Model.Derivation.Funs
import ZkSdk.Spec.Derivation
import ZkSdk.Spec.ElGamal

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Derivation

namespace ZkSdk.Bridge

/-- A spec `Keypair` as a Rust `ElGamalKeypair`: this target's copy of `Bridge/ElGamal.lean`'s
    (the two targets' models cannot be co-imported). -/
@[simp] def _root_.ZkSdk.ElGamal.Keypair.toRust (kp : ZkSdk.ElGamal.Keypair) :
    encryption.elgamal.ElGamalKeypair :=
  { «public» := kp.publicKey, secret := kp.privateKey }

/-- The extracted constants are the spec's byte strings. -/
theorem derivation_constants :
    bytesOf encryption.derivation.HKDF_SALT.val = saltV1 ∧
      bytesOf encryption.derivation.AE_HKDF_INFO.val = aeInfo ∧
      bytesOf encryption.derivation.ELGAMAL_HKDF_INFO.val = elgamalInfo := by
  unfold encryption.derivation.HKDF_SALT encryption.derivation.AE_HKDF_INFO
    encryption.derivation.ELGAMAL_HKDF_INFO
  decide

end ZkSdk.Bridge

open ZkSdk.Bridge

/-- A1.5, refinement: `derive_confidential_keys_from_ikm` is `deriveKeys`.
    It errs if `ikm` has fewer than 32 or more than 65535 bytes.
    Otherwise, it builds the AES key from the spec's bytes.
    It builds the keypair as `ElGamal.keypair` of the spec's secret, and panics on a zero secret. -/
theorem ZkSdk.Derivation.derive_confidential_keys_from_ikm_eq_deriveKeys (ikm : Slice Std.U8) :
    encryption.derivation.derive_confidential_keys_from_ikm ikm =
      if ikm.val.length < 32 then ok (core.result.Result.Err errors.ElGamalError.SeedLengthTooShort)
      else if 65535 < ikm.val.length then
        ok (core.result.Result.Err errors.ElGamalError.SeedLengthTooLong)
      else (do
        let (elgamal_secret, ae_bytes) := deriveKeys (bytesOf ikm.val)
        -- `AeKey::from` converts `ae_bytes` into `ae_key`; opaque by scope.
        let ae_key ← encryption.auth_encryption.AeKey.Insts.CoreConvertFromArrayU816.from
          (arrayOf (n := 16#usize) ae_bytes.1 ae_bytes.2)
        let kp ← Result.ofOption ((ElGamal.keypair elgamal_secret).map ElGamal.Keypair.toRust)
          .assertionFailure
        ok (core.result.Result.Ok (kp, ae_key))) := by
  unfold encryption.derivation.derive_confidential_keys_from_ikm deriveKeys
  simp only [Slice.len, encryption.derivation.MINIMUM_IKM_LEN,
    encryption.derivation.MAXIMUM_IKM_LEN, UScalar.lt_equiv, gt_iff_lt,
    Usize.ofNatCore_val_eq, show ((32#usize : Usize) : ℕ) = 32 from rfl,
    show ((65535#usize : Usize) : ℕ) = 65535 from rfl]
  by_cases h1 : ikm.val.length < 32
  · simp [h1]
  by_cases h2 : 65535 < ikm.val.length
  · simp [h1, h2]
  simp only [h1, h2, ite_false]
  -- HKDF's outputs: the spec takes them at 16 and 64 bytes, the model at its buffers' lengths.
  obtain ⟨ae, hae⟩ : ∃ ae, Kdf.hkdf saltV1 (bytesOf ikm.val) aeInfo 16 = some ae :=
    Option.isSome_iff_exists.mp (Kdf.hkdf_isSome _ _ _ (by decide))
  obtain ⟨el, hel⟩ : ∃ el, Kdf.hkdf saltV1 (bytesOf ikm.val) elgamalInfo 64 = some el :=
    Option.isSome_iff_exists.mp (Kdf.hkdf_isSome _ _ _ (by decide))
  have hae' : ∀ n (h : n = 16), Kdf.hkdf saltV1 (bytesOf ikm.val) aeInfo n =
      some ⟨ae.1, ae.2.trans h.symm⟩ := by rintro _ rfl; exact hae
  have hel' : ∀ n (h : n = 64), Kdf.hkdf saltV1 (bytesOf ikm.val) elgamalInfo n =
      some ⟨el.1, el.2.trans h.symm⟩ := by rintro _ rfl; exact hel
  have h16 : (Array.repeat 16#usize 0#u8).to_slice.val.length = 16 := by
    simp [Array.val_to_slice, Array.repeat_val]
  have h64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by
    simp [Array.val_to_slice, Array.repeat_val]
  simp [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Array.to_slice_mut, lift,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    derivation_constants.1, derivation_constants.2.1, derivation_constants.2.2,
    encryption.derivation.hkdf_sha512,
    from_slice_map_u8, core.cmp.PartialEq.ne.default,
    curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide,
    encryption.elgamal.ElGamalSecretKey.Insts.CoreConvertFromScalar.from,
    encryption.elgamal.ElGamalKeypair.new, encryption.elgamal.ElGamalPubkey.new,
    curve25519_dalek.scalar.Scalar.ZERO, core.cmp.impls.PartialEqShared.ne,
    curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq, liftFun2, massert,
    curve25519_dalek.scalar.Scalar.invert, encryption.pedersen.pedersen_h,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul,
    aeKey, aeKeyLen, elgamalSecret, Curve.wideLen, hae, hel, hae' _ h16, hel' _ h64, ae.2, el.2,
    ElGamal.keypair, Result.ofOption]
  congr 1; funext k; split_ifs <;> simp

/-- A1.5, refinement: `derive_confidential_keys_from_signature` is
    `derive_confidential_keys_from_ikm` on the signature's 64 bytes.
    It errs on the all-zero default signature. -/
theorem ZkSdk.Derivation.derive_confidential_keys_from_signature_eq_from_ikm
    (sig : solana_signature.Signature) :
    encryption.derivation.derive_confidential_keys_from_signature sig =
      if sig.val = List.replicate 64 0#u8 then
        ok (core.result.Result.Err errors.ElGamalError.DefaultSignatureRejected)
      else encryption.derivation.derive_confidential_keys_from_ikm sig.to_slice := by
  unfold encryption.derivation.derive_confidential_keys_from_signature
  simp only [solana_signature.Signature.Insts.CoreConvertAsRefSliceU8.as_ref,
    solana_signature.Signature.Insts.CoreDefaultDefault.default, liftFun1, bind_ok,
    Slice.Insts.SubtleConstantTimeEq.ct_eq, U8.Insts.SubtleConstantTimeEq.ct_eq, liftFun2,
    Bool.Insts.CoreConvertFromChoice.from, mapM_ok_map]
  have hs : (Array.to_slice sig).val = sig.val := Array.val_to_slice sig
  have hr : (Array.repeat 64#usize 0#u8).to_slice.val = List.replicate 64 0#u8 := by
    rw [Array.val_to_slice]; rfl
  have hlen : sig.val.length = (List.replicate 64 0#u8).length := by
    rw [List.length_replicate]; exact sig.property
  simp only [hs, hr, ← hlen, ne_eq, not_true_eq_false, ite_false, bind_ok, List.all_map,
    Function.id_comp, zip_all_eq_iff _ _ hlen]

/-- A1.5, refinement: `ElGamalSecretKey::from_seed` is `elgamalSecret`.
    It errs if `seed` has fewer than 32 or more than 65535 bytes. -/
theorem ZkSdk.Derivation.from_seed_eq_elgamalSecret (seed : Slice Std.U8) :
    encryption.elgamal.ElGamalSecretKey.from_seed seed =
      if seed.val.length < 32 then
        ok (core.result.Result.Err errors.ElGamalError.SeedLengthTooShort)
      else if 65535 < seed.val.length then
        ok (core.result.Result.Err errors.ElGamalError.SeedLengthTooLong)
      else ok (core.result.Result.Ok (elgamalSecret (bytesOf seed.val))) := by
  unfold encryption.elgamal.ElGamalSecretKey.from_seed
  simp only [Slice.len, encryption.elgamal.ElGamalSecretKey.from_seed.MINIMUM_SEED_LEN,
    solana_zk_sdk_pod.encryption.ELGAMAL_SECRET_KEY_LEN,
    encryption.elgamal.ElGamalSecretKey.from_seed.MAXIMUM_SEED_LEN, UScalar.lt_equiv, gt_iff_lt,
    Usize.ofNatCore_val_eq, bind_ok, show ((32#usize : Usize) : ℕ) = 32 from rfl,
    show ((65535#usize : Usize) : ℕ) = 65535 from rfl]
  by_cases h1 : seed.val.length < 32
  · simp [h1]
  by_cases h2 : 65535 < seed.val.length
  · simp [h1, h2]
  simp only [h1, h2, ite_false]
  -- HKDF's output: the spec takes it at 64 bytes, the model at its buffer's length.
  obtain ⟨el, hel⟩ : ∃ el, Kdf.hkdf saltV1 (bytesOf seed.val) elgamalInfo 64 = some el :=
    Option.isSome_iff_exists.mp (Kdf.hkdf_isSome _ _ _ (by decide))
  have hel' : ∀ n (h : n = 64), Kdf.hkdf saltV1 (bytesOf seed.val) elgamalInfo n =
      some ⟨el.1, el.2.trans h.symm⟩ := by rintro _ rfl; exact hel
  have h64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by
    simp [Array.val_to_slice, Array.repeat_val]
  simp [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Array.to_slice_mut, lift,
    core.result.Result.Insts.CoreOpsTry.branch, derivation_constants.1,
    derivation_constants.2.2, encryption.derivation.hkdf_sha512,
    curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide, elgamalSecret, Curve.wideLen, hel,
    hel' _ h64]
  rw [Array.from_slice_val _ _ (by simp [el.2]), Slice.from_val, bytesOf_map_u8]

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.Derivation.derive_confidential_keys_from_ikm_eq_deriveKeys' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 Kdf.sha512]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Derivation.derive_confidential_keys_from_ikm_eq_deriveKeys

/--
info: 'ZkSdk.Derivation.derive_confidential_keys_from_signature_eq_from_ikm' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 Kdf.sha512]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Derivation.derive_confidential_keys_from_signature_eq_from_ikm

/--
info: 'ZkSdk.Derivation.from_seed_eq_elgamalSecret' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 ell_prime,
 Kdf.sha512]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Derivation.from_seed_eq_elgamalSecret
