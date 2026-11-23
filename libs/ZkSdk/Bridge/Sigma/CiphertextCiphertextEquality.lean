/-
`Bridge/Sigma/CiphertextCiphertextEquality.lean` - the extracted ciphertext-ciphertext equality
proof against `Spec/Sigma/CiphertextCiphertextEquality.lean`. Per target, built by the lakefile
glob, not imported from `libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `CiphertextCiphertextEqualityProof::verify` is equivalent to the
spec's `verify`. The Rust proof holds `Y_0`, `Y_1`, `Y_2`, `Y_3` as compressed bytes and rejects
any that do not decompress; the spec's proof holds the decompressed points.

`new_eq_prove`: the Rust `CiphertextCiphertextEqualityProof::new` is the spec's `protocol.prove`,
on the three nonces of `random_nonces` (opaque randomness, `sigma-nonces.patch`).

A2.2 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness is `new_verify`, the spec's `completeness` through both refinements.
-/
import ZkSdk.Model.CiphertextCiphertextEquality.Funs
import ZkSdk.Spec.Sigma.CiphertextCiphertextEquality

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.ciphertext_ciphertext_equality (CiphertextCiphertextEqualityProof)
export sigma_proofs.ciphertext_ciphertext_equality.CiphertextCiphertextEqualityProof
  (verify new hash_context_into_transcript)
export encryption.elgamal (ElGamalCiphertext ElGamalKeypair)
export sigma_proofs (random_nonces)
end rust_extraction

namespace spec
export ZkSdk.CiphertextCiphertextEquality (protocol verify completeness)
end spec

/-! ### Labels and context -/

/-- The extracted labels are the spec's. -/
theorem labels :
    bytesOf sigma_proofs.labels.FIRST_PUBKEY.val = b!"first-pubkey" ∧
      bytesOf sigma_proofs.labels.SECOND_PUBKEY.val = b!"second-pubkey" ∧
      bytesOf sigma_proofs.labels.FIRST_CIPHERTEXT.val = b!"first-ciphertext" ∧
      bytesOf sigma_proofs.labels.SECOND_CIPHERTEXT.val = b!"second-ciphertext" ∧
      bytesOf sigma_proofs.labels.Y_0.val = b!"Y_0" ∧
      bytesOf sigma_proofs.labels.Y_1.val = b!"Y_1" ∧
      bytesOf sigma_proofs.labels.Y_2.val = b!"Y_2" ∧
      bytesOf sigma_proofs.labels.Y_3.val = b!"Y_3" ∧
      bytesOf sigma_proofs.labels.C.val = b!"c" ∧
      bytesOf sigma_proofs.labels.Z_S.val = b!"z_s" ∧
      bytesOf sigma_proofs.labels.Z_X.val = b!"z_x" ∧
      bytesOf sigma_proofs.labels.Z_R.val = b!"z_r" ∧
      bytesOf sigma_proofs.labels.W.val = b!"w" := by
  unfold sigma_proofs.labels.FIRST_PUBKEY sigma_proofs.labels.SECOND_PUBKEY
    sigma_proofs.labels.FIRST_CIPHERTEXT sigma_proofs.labels.SECOND_CIPHERTEXT
    sigma_proofs.labels.Y_0 sigma_proofs.labels.Y_1 sigma_proofs.labels.Y_2 sigma_proofs.labels.Y_3
    sigma_proofs.labels.C sigma_proofs.labels.Z_S sigma_proofs.labels.Z_X sigma_proofs.labels.Z_R
    sigma_proofs.labels.W
  decide

/-- `ElGamalCiphertext::to_bytes`: the commitment's bytes, then the handle's. -/
theorem ciphertext_to_bytes (ct : rust_extraction.ElGamalCiphertext) :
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

/-- `hash_context_into_transcript` absorbs `P₁`, `P₂`, then `C₁ ‖ D₁`, then `C₂ ‖ D₂`. -/
@[simp] theorem hash_context_eq (P₁ P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext)
    (t : State) :
    rust_extraction.hash_context_into_transcript P₁ P₂ ct₁ ct₂ t =
      ok (absorb (absorb (absorb (absorb t b!"first-pubkey" (pointBytes P₁)) b!"second-pubkey"
        (pointBytes P₂)) b!"first-ciphertext" (pointBytes ct₁.commitment ++ pointBytes ct₁.handle))
        b!"second-ciphertext" (pointBytes ct₂.commitment ++ pointBytes ct₂.handle)) := by
  simp [rust_extraction.hash_context_into_transcript,
    ciphertext_to_bytes, encryption.elgamal.ElGamalPubkey.to_bytes, core.convert.IntoFrom.into,
    ArrayU832.Insts.CoreConvertFromShared0ElGamalPubkey.from,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    curve25519_dalek.ristretto.CompressedRistretto.to_bytes, liftFun1, lift, Array.to_slice,
    cpArray, merlin.transcript.Transcript.append_message, labels, pointBytes, cpBytes]

/-! ### The spec's challenges -/

/-- `c` is drawn after `P₁`, `P₂`, `C₁ ‖ D₁`, `C₂ ‖ D₂`, the domain separator, `Y_0`, `Y_1`,
    `Y_2` and `Y_3`. -/
theorem challengeC_eq (t : State) (P₁ C₁ D₁ P₂ C₂ D₂ : Point) (Y : PointVec 4) :
    spec.protocol.challengeC t ![P₁, C₁, D₁, P₂, C₂, D₂] Y =
      challengeScalar (appendPoint (appendPoint (appendPoint (appendPoint (appendDomSep
        (absorb (absorb (absorb (absorb t b!"first-pubkey" (pointBytes P₁)) b!"second-pubkey"
          (pointBytes P₂)) b!"first-ciphertext" (pointBytes C₁ ++ pointBytes D₁))
          b!"second-ciphertext" (pointBytes C₂ ++ pointBytes D₂))
        Transcript.ciphertextCiphertextEquality) b!"Y_0" (compress (Y 0))) b!"Y_1"
          (compress (Y 1))) b!"Y_2" (compress (Y 2))) b!"Y_3" (compress (Y 3))) b!"c" := by
  simp [Protocol.challengeC, spec.protocol, List.finRange_succ]

/-- `w` is drawn after `c`, `z_s`, `z_x` and `z_r`. -/
theorem challengeCAndW_eq (t : State) (X : PointVec 6) (Y : PointVec 4)
    (z : ScalarVec 3) :
    spec.protocol.challengeCAndW t X Y z =
      ((spec.protocol.challengeC t X Y).1,
        challengeScalar (appendScalar (appendScalar (appendScalar
          (spec.protocol.challengeC t X Y).2 b!"z_s" (z 0)) b!"z_x" (z 1)) b!"z_r" (z 2)) b!"w") :=
  rfl

/-! ### Multiscalar multiplications -/

/-- `multiscalar_mul_arrays` on this target's instances. -/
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

/-! ### The batched check -/

/-- The spec's batched check is the sdk's fourteen-term `vartime_multiscalar_mul`. -/
theorem batch_eq (P₁ C₁ D₁ P₂ C₂ D₂ : Point) (Y : PointVec 4) (c w z_s z_x z_r : Scalar) :
    batch w (spec.protocol.lhs ![P₁, C₁, D₁, P₂, C₂, D₂] ![z_s, z_x, z_r] -
        (c • spec.protocol.rhs ![P₁, C₁, D₁, P₂, C₂, D₂] + Y)) =
      msm [z_s, -c, -1, w * z_x, w * z_s, -w * c, -w, w * w * z_x, w * w * z_r, -(w * w) * c,
        -(w * w), w * (w * w) * z_r, -(w * (w * w)) * c, -(w * (w * w))]
        [P₁, H, Y 0, G, D₁, C₁, Y 1, G, H, C₂, Y 2, P₂, D₂, Y 3] := by
  simp [batch, Fin.sum_univ_four, msm, spec.protocol, Matrix.vecHead, Matrix.vecTail]
  module

end ZkSdk.Bridge

open ZkSdk.Bridge

/-! ### A2.2 -/

-- Unfold the model's getters, trait shims and error conversions in the proofs below.
attribute [local simp] encryption.elgamal.ElGamalPubkey.get_point
  encryption.pedersen.PedersenCommitment.get_point encryption.elgamal.DecryptHandle.get_point
  curve25519_dalek.traits.IsIdentity.Blanket.is_identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq liftFun1 liftFun2
  core.convert.IntoFrom.into
  sigma_proofs.errors.EqualityProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from
  sigma_proofs.errors.EqualityProofVerificationError.Insts.CoreConvertFromTranscriptError.from
  core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or curve25519_dalek.ristretto.CompressedRistretto.decompress
  Shared0Scalar.Insts.CoreOpsArithNegScalar.neg
  Shared0Scalar.Insts.CoreOpsArithMulSharedAScalarScalar.mul curve25519_dalek.scalar.Scalar.ONE
  encryption.pedersen.pedersen_h encryption.pedersen.G
  curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT ciphertextCiphertextEqualitySep

/-- A2.2, correctness: the Rust verifier accepts exactly when the commitments decompress and the
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.CiphertextCiphertextEquality.verify_eq_verify
    (proof : rust_extraction.CiphertextCiphertextEqualityProof)
    (P₁ P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext) (t : State) :
    (∃ t', rust_extraction.verify proof P₁ P₂ ct₁ ct₂ t = ok (.Ok (), t')) ↔
      ∃ Y_0 Y_1 Y_2 Y_3, decompress proof.Y_0 = some Y_0 ∧ decompress proof.Y_1 = some Y_1 ∧
        decompress proof.Y_2 = some Y_2 ∧ decompress proof.Y_3 = some Y_3 ∧
        spec.verify t ![P₁, ct₁.commitment, ct₁.handle, P₂, ct₂.commitment, ct₂.handle]
          ⟨![Y_0, Y_1, Y_2, Y_3], ![proof.z_s, proof.z_x, proof.z_r]⟩ := by
  obtain ⟨c0, c1, c2, c3, zs, zx, zr⟩ := proof
  unfold rust_extraction.verify
  -- Reject an identity input: the guard fails both sides.
  by_cases hP₁ : P₁ = 0
  · simp [hP₁, spec.verify]
  by_cases hP₂ : P₂ = 0
  · simp [hP₁, hP₂, spec.verify]
  by_cases hC₁ : ct₁.commitment = 0
  · simp [hP₁, hP₂, hC₁, spec.verify]
  by_cases hD₁ : ct₁.handle = 0
  · simp [hP₁, hP₂, hC₁, hD₁, spec.verify]
  -- Bytes that do not decompress are not the identity's, so they pass `validate_and_append_point`.
  have hz : ∀ c, decompress c = none → c ≠ compressedZero := fun c h hc => by
    simp [hc, ← compress_zero, decompress_compress] at h
  -- Split on decompressing `Y_0`, `Y_1`, `Y_2`, `Y_3` in turn; a failure fails both sides.
  rcases hd0 : decompress c0 with _ | Y0
  · by_cases h1 : c1 = compressedZero <;> by_cases h2 : c2 = compressedZero <;>
      by_cases h3 : c3 = compressedZero <;>
      simp [hP₁, hP₂, hC₁, hD₁, hd0, hz _ hd0, h1, h2, h3, labels, spec.verify,
        validateAndAppendPoint, -Prod.mk.eta]
  obtain rfl := compress_decompress hd0
  -- Reject an identity `Y_0`.
  by_cases h0 : Y0 = 0
  · simp [hP₁, hP₂, hC₁, hD₁, h0, compress_zero, labels, spec.verify, validateAndAppendPoint,
      -Prod.mk.eta]
  rcases hd1 : decompress c1 with _ | Y1
  · by_cases h2 : c2 = compressedZero <;> by_cases h3 : c3 = compressedZero <;>
      simp [hP₁, hP₂, hC₁, hD₁, hd0, h0, hd1, hz _ hd1, h2, h3, isIdentity_compress, labels,
        spec.verify, validateAndAppendPoint, -Prod.mk.eta]
  obtain rfl := compress_decompress hd1
  by_cases h1 : Y1 = 0
  · simp [hP₁, hP₂, hC₁, hD₁, h0, h1, compress_zero, isIdentity_compress, labels, spec.verify,
      validateAndAppendPoint, -Prod.mk.eta]
  rcases hd2 : decompress c2 with _ | Y2
  · by_cases h3 : c3 = compressedZero <;>
      simp [hP₁, hP₂, hC₁, hD₁, hd0, h0, hd1, h1, hd2, hz _ hd2, h3, isIdentity_compress, labels,
        spec.verify, validateAndAppendPoint, -Prod.mk.eta]
  obtain rfl := compress_decompress hd2
  by_cases h2 : Y2 = 0
  · simp [hP₁, hP₂, hC₁, hD₁, h0, h1, h2, compress_zero, isIdentity_compress, labels, spec.verify,
      validateAndAppendPoint, -Prod.mk.eta]
  rcases hd3 : decompress c3 with _ | Y3
  · simp [hP₁, hP₂, hC₁, hD₁, hd0, h0, hd1, h1, hd2, h2, hd3, hz _ hd3, isIdentity_compress,
      labels, spec.verify, validateAndAppendPoint, -Prod.mk.eta]
  obtain rfl := compress_decompress hd3
  by_cases h3 : Y3 = 0
  · simp [hP₁, hP₂, hC₁, hD₁, h0, h1, h2, h3, compress_zero, isIdentity_compress, labels,
      spec.verify, validateAndAppendPoint, -Prod.mk.eta]
  -- Run the transcript and the batched check: both sides compute the same `msm`.
  simp only [spec.verify, Protocol.verify, batch_eq]
  simp [hP₁, hP₂, hC₁, hD₁, hd0, hd1, hd2, hd3, h0, h1, h2, h3, isIdentity_compress, labels,
    validateAndAppendPoint, challengeCAndW_eq, challengeC_eq, -Prod.mk.eta]
  split_ifs <;> simp_all

/-- A2.2, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.CiphertextCiphertextEquality.verify_total
    (proof : rust_extraction.CiphertextCiphertextEqualityProof)
    (P₁ P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext) (t : State) :
    ∃ r t', rust_extraction.verify proof P₁ P₂ ct₁ ct₂ t = ok (r, t') := by
  obtain ⟨c0, c1, c2, c3, zs, zx, zr⟩ := proof
  unfold rust_extraction.verify
  -- Return `Err` on an identity input.
  by_cases hP₁ : P₁ = 0
  · simp [hP₁]
  by_cases hP₂ : P₂ = 0
  · simp [hP₂]
  by_cases hC₁ : ct₁.commitment = 0
  · simp [hC₁]
  by_cases hD₁ : ct₁.handle = 0
  · simp [hD₁]
  -- Return `Err` on identity commitment bytes, in turn.
  by_cases h0 : c0 = compressedZero
  · simp [hP₁, hP₂, hC₁, hD₁, h0, labels, validateAndAppendPoint, -Prod.mk.eta]
  by_cases h1 : c1 = compressedZero
  · simp [hP₁, hP₂, hC₁, hD₁, h0, h1, labels, validateAndAppendPoint, -Prod.mk.eta]
  by_cases h2 : c2 = compressedZero
  · simp [hP₁, hP₂, hC₁, hD₁, h0, h1, h2, labels, validateAndAppendPoint, -Prod.mk.eta]
  by_cases h3 : c3 = compressedZero
  · simp [hP₁, hP₂, hC₁, hD₁, h0, h1, h2, h3, labels, validateAndAppendPoint, -Prod.mk.eta]
  simp [hP₁, hP₂, hC₁, hD₁, h0, h1, h2, h3, labels, validateAndAppendPoint, -Prod.mk.eta]
  -- Return `Err` on a commitment that does not decompress.
  cases decompress c0 <;> cases decompress c1 <;> cases decompress c2 <;> cases decompress c3 <;>
    simp
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.2, refinement: `CiphertextCiphertextEqualityProof::new` is the spec's honest proof
    `spec.protocol.prove`, compressed, on the nonces `y` drawn by `random_nonces`. -/
theorem ZkSdk.CiphertextCiphertextEquality.new_eq_prove (kp : rust_extraction.ElGamalKeypair)
    (P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext) (r : Scalar) (amount : Std.U64)
    (t : State) :
    rust_extraction.new kp P₂ ct₁ ct₂ r amount t =
      (do let y ← rust_extraction.random_nonces 3#usize
          let X := ![kp.public, ct₁.commitment, ct₁.handle, P₂, ct₂.commitment, ct₂.handle]
          let π := spec.protocol.prove t X ![kp.secret, ofNat amount.val, r]
            ![y.val[0]!, y.val[1]!, y.val[2]!]
          ok (⟨compress (π.Y 0), compress (π.Y 1), compress (π.Y 2), compress (π.Y 3), π.z 0,
            π.z 1, π.z 2⟩, (spec.protocol.challengeCAndW t X π.Y π.z).2.2)) := by
  unfold rust_extraction.new
  simp only [encryption.elgamal.ElGamalKeypair.pubkey,
    encryption.elgamal.ElGamalKeypair.impl.secret, encryption.elgamal.ElGamalSecretKey.get_scalar,
    encryption.elgamal.ElGamalPubkey.get_point, encryption.elgamal.DecryptHandle.get_point,
    encryption.pedersen.PedersenOpening.get_scalar,
    curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from, liftFun1, hash_context_eq,
    TranscriptProtocol.ciphertext_ciphertext_equality_proof_domain_separator,
    ciphertextCiphertextEqualitySep, bind_ok]
  -- Compare the two continuations of the draw.
  congr 1
  funext y
  -- Read the three nonces out of the drawn array; zeroizing it succeeds (`zeroizeArray_scalar`).
  simp [labels, Array.index_usize, Array.Insts.ZeroizeZeroize.zeroize,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add,
    curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize, msm, -Prod.mk.eta]
  -- Unfold the spec prover, rewriting its transcript before `spec.protocol` is unfolded.
  simp only [Protocol.prove, challengeCAndW_eq, challengeC_eq]
  simp [spec.protocol, -Prod.mk.eta]

open ZkSdk.Pedersen ZkSdk.ElGamal in
/-- A2.2, completeness on the Rust: the sdk accepts the proof its `new` returns, for a
    well-formed keypair, two encryptions of the same amount, the second under `P₂ ≠ 0`, and
    drawn nonces `y = [y_s, y_x, y_r]`, provided none of `C₁`, `D₁` and the commitments `Y` is
    the identity (which `spec.verify` rejects). -/
theorem ZkSdk.CiphertextCiphertextEquality.new_verify (kp : rust_extraction.ElGamalKeypair)
    (P₂ : Point) (t : State) (amount : Std.U64) (r_enc r : Scalar) (y : Array Scalar 3#usize)
    -- `P₁ ≠ 0` follows from `IsKeypair` (`s·P₁ = H ≠ 0`).
    (hkp : IsKeypair ⟨kp.public, kp.secret⟩)
    -- The input guard: `P₂` and `C₁ = x·G + r_enc·H` are not the identity, nor is
    -- `D₁ = r_enc·P₁`, as `r_enc ≠ 0` and `P₁ ≠ 0`.
    (hP₂ : P₂ ≠ 0) (hC₁ : commit (ofNat amount.val) r_enc ≠ 0) (hr_enc : r_enc ≠ 0)
    -- The commitment guard: `Y_1 = y_x·G + y_s·D₁` and `Y_2 = y_x·G + y_r·H` are not the
    -- identity, nor are `Y_0 = y_s·P₁` and `Y_3 = y_r·P₂`, as `y_s, y_r ≠ 0` and `P₁, P₂ ≠ 0`.
    (hy_s : y.val[0]! ≠ 0) (hY₁ : y.val[1]! • G + y.val[0]! • r_enc • kp.public ≠ 0)
    (hY₂ : y.val[1]! • G + y.val[2]! • H ≠ 0) (hy_r : y.val[2]! ≠ 0)
    -- The nonces `random_nonces` draws.
    (hrand : rust_extraction.random_nonces 3#usize = ok y) :
    let x := ofNat amount.val
    let ct₁ : rust_extraction.ElGamalCiphertext :=
      ⟨(encrypt kp.public x r_enc).1, (encrypt kp.public x r_enc).2⟩
    let ct₂ : rust_extraction.ElGamalCiphertext := ⟨(encrypt P₂ x r).1, (encrypt P₂ x r).2⟩
    ∃ proof t₁, rust_extraction.new kp P₂ ct₁ ct₂ r amount t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof kp.public P₂ ct₁ ct₂ t = ok (.Ok (), t₂) := by
  intro x ct₁ ct₂
  have hc := spec.completeness t ⟨kp.public, kp.secret⟩ P₂ x r_enc r
    y.val[0]! y.val[1]! y.val[2]! hkp hP₂ hC₁ hr_enc hy_s hY₁ hY₂ hy_r
  rw [new_eq_prove, hrand]
  simp only [bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  rw [verify_eq_verify]
  refine ⟨_, _, _, _, decompress_compress _, decompress_compress _, decompress_compress _,
    decompress_compress _, ?_⟩
  convert hc using 2 <;> (ext i; fin_cases i <;> rfl)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.CiphertextCiphertextEquality.verify_eq_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 compress,
 compress_decompress,
 compress_zero,
 decompress,
 decompress_compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.CiphertextCiphertextEquality.verify_eq_verify

/--
info: 'ZkSdk.CiphertextCiphertextEquality.verify_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 compress,
 decompress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.CiphertextCiphertextEquality.verify_total

/--
info: 'ZkSdk.CiphertextCiphertextEquality.new_eq_prove' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.CiphertextCiphertextEquality.new_eq_prove

/--
info: 'ZkSdk.CiphertextCiphertextEquality.new_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 H_ne_zero,
 Point,
 compress,
 compress_decompress,
 compress_zero,
 decompress,
 decompress_compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.CiphertextCiphertextEquality.new_verify
