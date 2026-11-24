/-
`Bridge/Sigma/Common.lean` - what the sigma bridges share, over the one `Sigma` model. Built by
the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).

- `multiscalar_mul_array`, `vartime_multiscalar_mul_array`: dalek's multiscalar multiplications
  over two arrays are the interface's `msm`;
- `ciphertext_to_bytes`: `ElGamalCiphertext::to_bytes` is the commitment's bytes, then the handle's;
- `ne_compressedZero_of_decompress_eq_none`: bytes that do not decompress are not the identity's;
- `open ZkSdk.Bridge.Unfold`: unfolds the model's getters, trait shims and conversions in the
  proofs of `verify` and `new`; each bridge adds its proof's error conversions and separator.

A bridge's own lemmas go in `ZkSdk.Bridge.<Proof>`, so that the bridges can be imported together.
-/
import ZkSdk.Model.Sigma.Funs
import ZkSdk.Spec.Sigma.Protocol

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Sigma

namespace ZkSdk.Bridge

/-! ### Multiscalar multiplications -/

/-- `multiscalar_mul_arrays` on the model's instances. -/
@[simp] theorem multiscalar_mul_array {n : Usize} (ss : Array Scalar n)
    (ps : Array Point n) :
    curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _)
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _) ss ps = ok (msm ss.val ps.val) :=
  multiscalar_mul_arrays _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl
    ss ps

/-- `vartime_multiscalar_mul` over two arrays of one length is the interface's `msm`. -/
@[simp] theorem vartime_multiscalar_mul_array {n : Usize} (ss : Array Scalar n)
    (ps : Array Point n) :
    curve25519_dalek.traits.VartimeMultiscalarMul.vartime_multiscalar_mul.default
      curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsVartimeMultiscalarMulRistrettoPoint
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _)
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _)
      curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreCloneClone ss ps =
      ok (msm ss.val ps.val) := by
  simp only [curve25519_dalek.traits.VartimeMultiscalarMul.vartime_multiscalar_mul.default,
    Shared0T.Insts.CoreBorrowBorrow, Shared0T.Insts.CoreBorrowBorrow.borrow,
    collect_array (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n) (fun _ => rfl)
      (fun _ => rfl) ps, bind_ok]
  rw [optional_multiscalar_mul_some (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
    { borrow := ok } (fun _ => rfl) (fun _ => rfl) rfl ss ps.val (by simp [ps.property]), bind_ok]

/-! ### Encodings -/

/-- `ElGamalCiphertext::to_bytes`: the commitment's bytes, then the handle's. -/
theorem ciphertext_to_bytes (ct : encryption.elgamal.ElGamalCiphertext) :
    ct.to_bytes = ok (arrayOf (pointBytes ct.commitment ++ pointBytes ct.handle)
      (by simp [pointBytes, cpBytes, CompressedPoint.length_eq])) := by
  simp [encryption.elgamal.ElGamalCiphertext.to_bytes,
    solana_zk_sdk_pod.encryption.PEDERSEN_COMMITMENT_LEN, core.array.Array.index_mut,
    core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.Slice.copy_from_slice,
    encryption.pedersen.PedersenCommitment.to_bytes, encryption.elgamal.DecryptHandle.to_bytes,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    curve25519_dalek.ristretto.CompressedRistretto.to_bytes, liftFun1, lift, Array.to_slice,
    cpArray, Slice.len, arrayOf, Array.from_slice, Array.repeat]
  congr 1
  simp [List.setSlice!, pointBytes, cpBytes, List.take_of_length_le, (compress _).length_eq]

/-- Bytes that do not decompress are not the identity's, so they pass
    `validate_and_append_point`. -/
theorem ne_compressedZero_of_decompress_eq_none {c : CompressedPoint} (h : decompress c = none) :
    c ≠ compressedZero := fun hc => by
  simp [hc, ← compress_zero, decompress_compress] at h

end ZkSdk.Bridge

/-! ### Unfolding the model

Scoped, so a bridge's lemmas before its `open ZkSdk.Bridge.Unfold` see none of it. -/

namespace ZkSdk.Bridge.Unfold

attribute [scoped simp] encryption.elgamal.ElGamalPubkey.get_point
  encryption.pedersen.PedersenCommitment.get_point encryption.elgamal.DecryptHandle.get_point
  curve25519_dalek.traits.IsIdentity.Blanket.is_identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq liftFun1 liftFun2
  core.convert.IntoFrom.into core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or curve25519_dalek.ristretto.CompressedRistretto.decompress
  Shared0Scalar.Insts.CoreOpsArithNegScalar.neg
  Shared0Scalar.Insts.CoreOpsArithMulSharedAScalarScalar.mul curve25519_dalek.scalar.Scalar.ONE
  encryption.pedersen.pedersen_h encryption.pedersen.G
  curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT

end ZkSdk.Bridge.Unfold
