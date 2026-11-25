/-
`Bridge/Sigma/Common.lean` - what the sigma bridges share, over the one `Sigma` model. Built by
the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).

- `multiscalar_mul_array`, `vartime_multiscalar_mul_array`: dalek's multiscalar multiplications
  over two arrays are the interface's `msm`;
- `ciphertext_to_bytes`: `ElGamalCiphertext::to_bytes` is the commitment's bytes, then the handle's;
- `labels`: the extracted labels are the spec's;
- `decompress_compressedZero`, `decompress_cases`: the cases of decompressing a commitment's bytes;
- `open ZkSdk.Bridge.Encode`: unfolds the model's encodings in each bridge's `hash_context_eq`;
- `open ZkSdk.Bridge.Unfold`: unfolds the model's getters, arithmetic, trait shims, conversions and
  labels, and the spec's `validateAndAppendPoint`, in the proofs of `verify` and `new`; each bridge
  adds its proof's error conversions and separator.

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

/-- The identity's bytes, which `validate_and_append_point` rejects, decompress to it. -/
theorem decompress_compressedZero : decompress compressedZero = some 0 := by
  rw [← compress_zero, decompress_compress]

/-- Bytes do not decompress, or are a point's encoding. -/
theorem decompress_cases (c : CompressedPoint) : decompress c = none ∨ ∃ Y, compress Y = c := by
  cases h : decompress c
  exacts [.inl rfl, .inr ⟨_, compress_decompress h⟩]

/-! ### Labels -/

/-- The extracted labels are the spec's. -/
theorem labels :
    bytesOf sigma_proofs.labels.PUBKEY.val = b!"pubkey" ∧
      bytesOf sigma_proofs.labels.FIRST_PUBKEY.val = b!"first-pubkey" ∧
      bytesOf sigma_proofs.labels.SECOND_PUBKEY.val = b!"second-pubkey" ∧
      bytesOf sigma_proofs.labels.THIRD_PUBKEY.val = b!"third-pubkey" ∧
      bytesOf sigma_proofs.labels.CIPHERTEXT.val = b!"ciphertext" ∧
      bytesOf sigma_proofs.labels.FIRST_CIPHERTEXT.val = b!"first-ciphertext" ∧
      bytesOf sigma_proofs.labels.SECOND_CIPHERTEXT.val = b!"second-ciphertext" ∧
      bytesOf sigma_proofs.labels.GROUPED_CIPHERTEXT.val = b!"grouped-ciphertext" ∧
      bytesOf sigma_proofs.labels.COMMITMENT.val = b!"commitment" ∧
      bytesOf sigma_proofs.labels.Y.val = b!"Y" ∧
      bytesOf sigma_proofs.labels.Y_P.val = b!"Y_P" ∧
      bytesOf sigma_proofs.labels.Y_D.val = b!"Y_D" ∧
      bytesOf sigma_proofs.labels.Y_0.val = b!"Y_0" ∧
      bytesOf sigma_proofs.labels.Y_1.val = b!"Y_1" ∧
      bytesOf sigma_proofs.labels.Y_2.val = b!"Y_2" ∧
      bytesOf sigma_proofs.labels.Y_3.val = b!"Y_3" ∧
      bytesOf sigma_proofs.labels.C.val = b!"c" ∧
      bytesOf sigma_proofs.labels.Z.val = b!"z" ∧
      bytesOf sigma_proofs.labels.Z_S.val = b!"z_s" ∧
      bytesOf sigma_proofs.labels.Z_X.val = b!"z_x" ∧
      bytesOf sigma_proofs.labels.Z_R.val = b!"z_r" ∧
      bytesOf sigma_proofs.labels.W.val = b!"w" := by
  decide +kernel

end ZkSdk.Bridge

/-! ### Unfolding the model

Scoped, so a bridge's lemmas see neither set unless they open it. -/

namespace ZkSdk.Bridge.Encode

attribute [scoped simp] encryption.elgamal.ElGamalPubkey.to_bytes
  encryption.pedersen.PedersenCommitment.to_bytes ciphertext_to_bytes core.convert.IntoFrom.into
  ArrayU832.Insts.CoreConvertFromShared0ElGamalPubkey.from
  curve25519_dalek.ristretto.RistrettoPoint.compress
  curve25519_dalek.ristretto.CompressedRistretto.to_bytes liftFun1 lift Array.to_slice cpArray
  merlin.transcript.Transcript.append_message labels pointBytes cpBytes

end ZkSdk.Bridge.Encode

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
  curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT labels Transcript.validateAndAppendPoint
  encryption.elgamal.ElGamalKeypair.pubkey encryption.elgamal.ElGamalKeypair.impl.secret
  encryption.elgamal.ElGamalSecretKey.get_scalar encryption.pedersen.PedersenOpening.get_scalar
  curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from
  Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul
  SharedAScalar.Insts.CoreOpsArithMulScalarScalar.mul
  Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add
  curve25519_dalek.ristretto.RistrettoPoint.compress
  curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize

end ZkSdk.Bridge.Unfold
