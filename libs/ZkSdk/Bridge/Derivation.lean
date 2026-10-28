-- A1.5 on the extracted code: `derive_confidential_keys_from_ikm` computes `Spec/Derivation.lean`'s
-- `deriveKeys`, so is a function of `ikm` alone (deterministic); `_from_signature` derives from a
-- signature's bytes, the default signature rejected. `derive_confidential_keys`, which signs
-- through a `Signer`, is not covered: the signature is external.
-- Per target, built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).
import ZkSdk.Model.Derivation.Funs
import ZkSdk.Spec.Derivation

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge ZkSdk.Derivation

namespace ZkSdk.Bridge

/-- The extracted constants are the spec's byte strings. -/
theorem derivation_constants :
    bytesOf encryption.derivation.HKDF_SALT.val = saltV1 ∧
      bytesOf encryption.derivation.AE_HKDF_INFO.val = aeInfo ∧
      bytesOf encryption.derivation.ELGAMAL_HKDF_INFO.val = elgamalInfo := by
  unfold encryption.derivation.HKDF_SALT encryption.derivation.AE_HKDF_INFO
    encryption.derivation.ELGAMAL_HKDF_INFO
  decide

end ZkSdk.Bridge

/-- `derive_confidential_keys_from_ikm` computes `deriveKeys`. As Rust: an `ikm` that is not
    accepted is an error, too short or too long; otherwise the AES key is built from the spec's
    bytes and the keypair from the secret `s`, with public key `s⁻¹·H` (and a panic on `s = 0`,
    the `assert!` of `ElGamalPubkey::new`).

    A1.5, determinism: the keys are a function of `ikm` alone. A Lean function is pure even when
    its Rust is not (an opaque external can hide an RNG), so determinism is that the right-hand
    side reaches no randomness: only HKDF (`Kdf.hkdf`, deterministic), curve arithmetic, and
    `AeKey::from`, opaque by scope but `Self(bytes)` in Rust. -/
theorem ZkSdk.Derivation.derive_confidential_keys_from_ikm_eq_deriveKeys (ikm : Slice Std.U8) :
    encryption.derivation.derive_confidential_keys_from_ikm ikm =
      match deriveKeys (bytesOf ikm.val) with
      | none => ok (core.result.Result.Err
          (if ikm.val.length < 32 then errors.ElGamalError.SeedLengthTooShort
          else errors.ElGamalError.SeedLengthTooLong))
      | some (s, ae) => (do
        let k ← encryption.auth_encryption.AeKey.Insts.CoreConvertFromArrayU816.from
          (arrayOf (n := 16#usize) ae.1 ae.2)
        if s = 0 then fail .assertionFailure
        else ok (core.result.Result.Ok
          (({ «public» := s⁻¹ • H, secret := s } : encryption.elgamal.ElGamalKeypair), k))) := by
  unfold encryption.derivation.derive_confidential_keys_from_ikm deriveKeys IsIkm
  simp only [Slice.len, encryption.derivation.MINIMUM_IKM_LEN,
    encryption.derivation.MAXIMUM_IKM_LEN, UScalar.lt_equiv, gt_iff_lt,
    Usize.ofNatCore_val_eq, show ((32#usize : Usize) : ℕ) = 32 from rfl,
    show ((65535#usize : Usize) : ℕ) = 65535 from rfl]
  have hlen : (bytesOf ikm.val).length = ikm.val.length := by simp [bytesOf]
  simp only [hlen]
  by_cases h1 : ikm.val.length < 32
  · simp [h1, if_neg (show ¬(32 ≤ ikm.val.length ∧ ikm.val.length ≤ 65535) by omega)]
  by_cases h2 : 65535 < ikm.val.length
  · simp [h1, h2, if_neg (show ¬(32 ≤ ikm.val.length ∧ ikm.val.length ≤ 65535) by omega)]
  simp only [h1, h2, if_false, show 32 ≤ ikm.val.length ∧ ikm.val.length ≤ 65535 by omega,
    and_self, if_true]
  simp [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Array.to_slice_mut, lift,
    core.result.Result.map_err, core.result.Result.Insts.CoreOpsTry.branch,
    derivation_constants.1, derivation_constants.2.1, derivation_constants.2.2,
    encryption.derivation.hkdf_sha512_expand,
    from_slice_map_u8, core.cmp.PartialEq.ne.default,
    curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide,
    encryption.elgamal.ElGamalSecretKey.Insts.CoreConvertFromScalar.from,
    encryption.elgamal.ElGamalKeypair.new, encryption.elgamal.ElGamalPubkey.new,
    curve25519_dalek.scalar.Scalar.ZERO, core.cmp.impls.PartialEqShared.ne,
    curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq, liftFun2, massert,
    curve25519_dalek.scalar.Scalar.invert, encryption.pedersen.pedersen_h,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul,
    aeKey, aeKeyLen, elgamalSecret, Curve.wideLen]
  -- The 64-byte buffer's length sits in `Kdf.hkdf`'s `len`, which `simp` does not rewrite.
  have h64 : (Array.repeat 64#usize 0#u8).to_slice.val.length = 64 := by
    simp [Array.val_to_slice, Array.repeat_val]
  rw [h64]
  congr 1; funext k; split_ifs <;> simp

/-- `derive_confidential_keys_from_signature` rejects the all-zero default signature, and
    otherwise is `_from_ikm` on the signature's 64 bytes, so computes `deriveKeys` of them. -/
theorem ZkSdk.Derivation.derive_confidential_keys_from_signature_eq_from_ikm
    (sig : solana_signature.Signature) :
    encryption.derivation.derive_confidential_keys_from_signature sig =
      if sig.val = List.replicate 64 0#u8 then
        ok (core.result.Result.Err errors.ElGamalError.DefaultSignatureRejected)
      else encryption.derivation.derive_confidential_keys_from_ikm sig.to_slice := by
  unfold encryption.derivation.derive_confidential_keys_from_signature
  simp only [solana_signature.Signature.Insts.CoreConvertAsRefSliceU8.as_ref,
    solana_signature.Signature.Insts.CoreDefaultDefault.default, liftFun1, bind_tc_ok,
    Slice.Insts.SubtleConstantTimeEq.ct_eq, U8.Insts.SubtleConstantTimeEq.ct_eq, liftFun2,
    Bool.Insts.CoreConvertFromChoice.from, mapM_ok_map]
  have hs : (Array.to_slice sig).val = sig.val := Array.val_to_slice sig
  have hr : (Array.repeat 64#usize 0#u8).to_slice.val = List.replicate 64 0#u8 := by
    rw [Array.val_to_slice]; rfl
  have hlen : sig.val.length = (List.replicate 64 0#u8).length := by
    rw [List.length_replicate]; exact sig.property
  simp only [hs, hr, ← hlen, ne_eq, not_true_eq_false, if_false, bind_tc_ok, List.all_map,
    Function.id_comp, zip_all_eq_iff _ _ hlen]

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
