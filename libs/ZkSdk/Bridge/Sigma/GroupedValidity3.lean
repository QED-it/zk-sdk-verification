/-
`Bridge/Sigma/GroupedValidity3.lean` - the extracted grouped ciphertext validity proof with three
handles against `Spec/Sigma/GroupedValidity3.lean`. Per target, built by the lakefile glob, not
imported from `libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `GroupedCiphertext3HandlesValidityProof::verify` is equivalent to
the spec's `verify`. The Rust proof holds `Y_0`, `Y_1`, `Y_2`, `Y_3` as compressed bytes and
rejects any that do not decompress; the spec's proof holds the decompressed points.

`hash_context_eq`: the challenges are bound to the grouped ciphertext the verifier is given:
`GroupedElGamalCiphertext::to_bytes` is the concatenated encodings `C ‖ D₁ ‖ D₂ ‖ D₃`
(`grouped_ciphertext_to_bytes`).

`new_eq_prove`: the Rust `GroupedCiphertext3HandlesValidityProof::new` is the spec's
`protocol.prove`, on the two nonces of `random_nonces` (opaque randomness, `sigma-nonces.patch`).

A2.5 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness is `new_verify`, the spec's `completeness` through both refinements.
-/
import ZkSdk.Model.GroupedValidity.Funs
import ZkSdk.Spec.Sigma.GroupedValidity3

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.grouped_ciphertext_validity.handles_3 (GroupedCiphertext3HandlesValidityProof)
export sigma_proofs.grouped_ciphertext_validity.handles_3.GroupedCiphertext3HandlesValidityProof
  (verify verify_direct new new_direct hash_context_into_transcript)
export encryption.grouped_elgamal (GroupedElGamalCiphertext)
export sigma_proofs (random_nonces)
end rust_extraction

namespace spec
export ZkSdk.GroupedValidity3 (protocol verify completeness)
end spec

/-! ### Labels and context -/

/-- The extracted labels are the spec's. -/
theorem labels :
    bytesOf sigma_proofs.labels.FIRST_PUBKEY.val = b!"first-pubkey" ∧
      bytesOf sigma_proofs.labels.SECOND_PUBKEY.val = b!"second-pubkey" ∧
      bytesOf sigma_proofs.labels.THIRD_PUBKEY.val = b!"third-pubkey" ∧
      bytesOf sigma_proofs.labels.GROUPED_CIPHERTEXT.val = b!"grouped-ciphertext" ∧
      bytesOf sigma_proofs.labels.Y_0.val = b!"Y_0" ∧
      bytesOf sigma_proofs.labels.Y_1.val = b!"Y_1" ∧
      bytesOf sigma_proofs.labels.Y_2.val = b!"Y_2" ∧
      bytesOf sigma_proofs.labels.Y_3.val = b!"Y_3" ∧
      bytesOf sigma_proofs.labels.C.val = b!"c" ∧
      bytesOf sigma_proofs.labels.Z_R.val = b!"z_r" ∧
      bytesOf sigma_proofs.labels.Z_X.val = b!"z_x" ∧
      bytesOf sigma_proofs.labels.W.val = b!"w" := by
  unfold sigma_proofs.labels.FIRST_PUBKEY sigma_proofs.labels.SECOND_PUBKEY
    sigma_proofs.labels.THIRD_PUBKEY sigma_proofs.labels.GROUPED_CIPHERTEXT
    sigma_proofs.labels.Y_0 sigma_proofs.labels.Y_1 sigma_proofs.labels.Y_2
    sigma_proofs.labels.Y_3 sigma_proofs.labels.C sigma_proofs.labels.Z_R sigma_proofs.labels.Z_X
    sigma_proofs.labels.W
  decide

/-- `expected_byte_length` for three handles: `(3 + 1)·32`. -/
theorem expected_byte_length_three :
    encryption.grouped_elgamal.GroupedElGamalCiphertext.expected_byte_length 3#usize =
      ok 128#usize := by
  -- Compute `3 + 1`, then `4·32`: neither overflows.
  have ha := Usize.checked_add_bv_spec 3#usize 1#usize
  rcases h1 : Usize.checked_add 3#usize 1#usize with _ | z
  · simp [h1] at ha; scalar_tac
  have hm := Usize.checked_mul_bv_spec z 32#usize
  rcases h2 : Usize.checked_mul z 32#usize with _ | z'
  · simp [h1, h2] at ha hm; scalar_tac
  simp [h1, h2] at ha hm
  simp [encryption.grouped_elgamal.GroupedElGamalCiphertext.expected_byte_length,
    encryption.grouped_elgamal.GroupedElGamalCiphertext.expected_byte_length.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    core.option.Option.and_then, core.option.Option.unwrap, solana_zk_sdk_pod.RISTRETTO_POINT_LEN,
    h1, h2, lift]
  scalar_tac

/-- Cloning bytes succeeds and returns them. -/
theorem clone_u8 (l : List Std.U8) :
    List.clone (liftFun1 core.clone.impls.CloneU8.clone) l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih => simp_all [List.clone, List.mapM_with_length, liftFun1, pure]

/-- `GroupedElGamalCiphertext::to_bytes` for three handles: the commitment's bytes, then each
    handle's. -/
theorem grouped_ciphertext_to_bytes
    (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (D₁ D₂ D₃ : Point)
    (hD : ct.handles.val = [D₁, D₂, D₃]) :
    ct.to_bytes = ok (alloc.vec.Vec.from
      ((pointBytes ct.commitment ++ pointBytes D₁ ++ pointBytes D₂ ++ pointBytes D₃).map u8)
      (by simp [pointBytes, cpBytes, CompressedPoint.length_eq]; scalar_tac)) := by
  simp only [encryption.grouped_elgamal.GroupedElGamalCiphertext.to_bytes,
    expected_byte_length_three, bind_ok]
  simp [encryption.pedersen.PedersenCommitment.to_bytes,
    curve25519_dalek.ristretto.RistrettoPoint.compress, alloc.vec.Vec.extend_from_slice,
    core.slice.Slice.iter, alloc.vec.Vec.with_capacity, clone_u8,
    curve25519_dalek.ristretto.CompressedRistretto.to_bytes, liftFun1, lift, Array.to_slice,
    cpArray, arrayOf]
  unfold encryption.grouped_elgamal.GroupedElGamalCiphertext.to_bytes_loop
  have h64 : 64 ≤ Usize.max := by scalar_tac
  have h96 : 96 ≤ Usize.max := by scalar_tac
  have h128 : 128 ≤ Usize.max := by scalar_tac
  -- Run the loop: one iteration per handle, then the exit.
  iterate 4
    rw [loop]
    simp [CompressedPoint.length_eq, h64, h96, h128,
      encryption.grouped_elgamal.GroupedElGamalCiphertext.to_bytes_loop.body,
      core.slice.iter.IteratorSliceIter.next, hD, encryption.elgamal.DecryptHandle.to_bytes,
      curve25519_dalek.ristretto.RistrettoPoint.compress, alloc.vec.Vec.extend_from_slice,
      curve25519_dalek.ristretto.CompressedRistretto.to_bytes, clone_u8, liftFun1, lift,
      Array.to_slice, cpArray, arrayOf]
  rfl

/-- `bytesOf` distributes over concatenation. -/
theorem bytesOf_append (a b : List Std.U8) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  simp [bytesOf]

/-- `hash_context_into_transcript` absorbs `P₁`, `P₂`, `P₃`, then `C ‖ D₁ ‖ D₂ ‖ D₃`. -/
@[simp] theorem hash_context_eq (P₁ P₂ P₃ : Point)
    (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (D₁ D₂ D₃ : Point)
    (hD : ct.handles.val = [D₁, D₂, D₃]) (t : State) :
    rust_extraction.hash_context_into_transcript P₁ P₂ P₃ ct t =
      ok (absorb (absorb (absorb (absorb t b!"first-pubkey" (pointBytes P₁)) b!"second-pubkey"
        (pointBytes P₂)) b!"third-pubkey" (pointBytes P₃)) b!"grouped-ciphertext"
        (pointBytes ct.commitment ++ pointBytes D₁ ++ pointBytes D₂ ++ pointBytes D₃)) := by
  simp [rust_extraction.hash_context_into_transcript,
    grouped_ciphertext_to_bytes ct D₁ D₂ D₃ hD, encryption.elgamal.ElGamalPubkey.to_bytes,
    core.convert.IntoFrom.into, ArrayU832.Insts.CoreConvertFromShared0ElGamalPubkey.from,
    curve25519_dalek.ristretto.RistrettoPoint.compress, alloc.vec.Vec.deref,
    curve25519_dalek.ristretto.CompressedRistretto.to_bytes, liftFun1, lift, Array.to_slice,
    cpArray, merlin.transcript.Transcript.append_message, labels, pointBytes, cpBytes,
    bytesOf_append]

/-! ### The spec's challenges -/

/-- `c` is drawn after `P₁`, `P₂`, `P₃`, `C ‖ D₁ ‖ D₂ ‖ D₃`, the domain separator, `Y_0`, `Y_1`,
    `Y_2` and `Y_3`. -/
theorem challengeC_eq (t : State) (P₁ P₂ P₃ C D₁ D₂ D₃ : Point) (Y : PointVec 4) :
    spec.protocol.challengeC t ![P₁, P₂, P₃, C, D₁, D₂, D₃] Y =
      challengeScalar (appendPoint (appendPoint (appendPoint (appendPoint (validitySep
        (absorb (absorb (absorb (absorb t b!"first-pubkey" (pointBytes P₁)) b!"second-pubkey"
          (pointBytes P₂)) b!"third-pubkey" (pointBytes P₃)) b!"grouped-ciphertext"
          (pointBytes C ++ pointBytes D₁ ++ pointBytes D₂ ++ pointBytes D₃))
        3) b!"Y_0" (compress (Y 0))) b!"Y_1" (compress (Y 1))) b!"Y_2" (compress (Y 2)))
        b!"Y_3" (compress (Y 3))) b!"c" := by
  simp [Protocol.challengeC, spec.protocol, validitySep, List.finRange_succ]

/-- `w` is drawn after `c`, `z_r` and `z_x`. -/
theorem challengeCAndW_eq (t : State) (X : PointVec 7) (Y : PointVec 4) (z : ScalarVec 2) :
    spec.protocol.challengeCAndW t X Y z =
      ((spec.protocol.challengeC t X Y).1,
        challengeScalar (appendScalar (appendScalar (spec.protocol.challengeC t X Y).2
          b!"z_r" (z 0)) b!"z_x" (z 1)) b!"w") :=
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

/-- The spec's batched check is the sdk's thirteen-term `vartime_multiscalar_mul`. -/
theorem batch_eq (P₁ P₂ P₃ C D₁ D₂ D₃ : Point) (Y : PointVec 4) (c w z_r z_x : Scalar) :
    batch w (spec.protocol.lhs ![P₁, P₂, P₃, C, D₁, D₂, D₃] ![z_r, z_x] -
        (c • spec.protocol.rhs ![P₁, P₂, P₃, C, D₁, D₂, D₃] + Y)) =
      msm [z_r, z_x, -c, -1, w * z_r, -w * c, -w, w * w * z_r, -(w * w) * c, -(w * w),
          w * (w * w) * z_r, -(w * (w * w)) * c, -(w * (w * w))]
        [H, G, C, Y 0, P₁, D₁, Y 1, P₂, D₂, Y 2, P₃, D₃, Y 3] := by
  simp [batch, Fin.sum_univ_four, msm, spec.protocol, Matrix.vecHead, Matrix.vecTail]
  module

end ZkSdk.Bridge

open ZkSdk.Bridge

/-! ### A2.5 -/

-- Unfold the model's getters, trait shims and error conversions in the proofs below.
attribute [local simp] encryption.elgamal.ElGamalPubkey.get_point
  encryption.pedersen.PedersenCommitment.get_point encryption.elgamal.DecryptHandle.get_point
  curve25519_dalek.traits.IsIdentity.Blanket.is_identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq liftFun1 liftFun2
  core.convert.IntoFrom.into
  sigma_proofs.errors.ValidityProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from
  sigma_proofs.errors.ValidityProofVerificationError.Insts.CoreConvertFromTranscriptError.from
  core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or curve25519_dalek.ristretto.CompressedRistretto.decompress
  Shared0Scalar.Insts.CoreOpsArithNegScalar.neg
  Shared0Scalar.Insts.CoreOpsArithMulSharedAScalarScalar.mul curve25519_dalek.scalar.Scalar.ONE
  encryption.pedersen.pedersen_h encryption.pedersen.G
  curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT core.slice.Slice.first
  core.option.Option.unwrap core.slice.Slice.get

/-- A2.5, correctness: the Rust verifier accepts exactly when the commitments decompress and the
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.GroupedValidity3.verify_eq_verify
    (proof : rust_extraction.GroupedCiphertext3HandlesValidityProof)
    (P₁ P₂ P₃ : Point) (ct : rust_extraction.GroupedElGamalCiphertext 3#usize)
    (D₁ D₂ D₃ : Point) (hD : ct.handles.val = [D₁, D₂, D₃]) (t : State) :
    (∃ t', rust_extraction.verify proof P₁ P₂ P₃ ct t = ok (.Ok (), t')) ↔
      ∃ Y_0 Y_1 Y_2 Y_3, decompress proof.Y_0 = some Y_0 ∧ decompress proof.Y_1 = some Y_1 ∧
        decompress proof.Y_2 = some Y_2 ∧ decompress proof.Y_3 = some Y_3 ∧
        spec.verify t ![P₁, P₂, P₃, ct.commitment, D₁, D₂, D₃]
          ⟨![Y_0, Y_1, Y_2, Y_3], ![proof.z_r, proof.z_x]⟩ := by
  obtain ⟨c0, c1, c2, c3, zr, zx⟩ := proof
  unfold rust_extraction.verify
  -- Reject an identity input: the guard fails both sides.
  by_cases hP₁ : P₁ = 0
  · simp [hP₁, spec.verify]
  by_cases hP₂ : P₂ = 0
  · simp [hP₁, hP₂, spec.verify]
  by_cases hC : ct.commitment = 0
  · simp [hP₁, hP₂, hC, spec.verify]
  unfold rust_extraction.verify_direct
  simp only [hash_context_eq P₁ P₂ P₃ ct D₁ D₂ D₃ hD, bind_ok]
  -- Bytes that do not decompress are not the identity's, so they pass `validate_and_append_point`.
  have hz : ∀ c, decompress c = none → c ≠ compressedZero := fun c h hc => by
    simp [hc, ← compress_zero, decompress_compress] at h
  -- Split on decompressing `Y_0`, `Y_1`, `Y_2`, `Y_3` in turn; a failure fails both sides.
  rcases hd0 : decompress c0 with _ | Y0
  · by_cases h1 : c1 = compressedZero <;> by_cases h2 : c2 = compressedZero <;>
      simp [hP₁, hP₂, hC, hd0, hz _ hd0, h1, h2, labels, spec.verify, validateAndAppendPoint,
        -Prod.mk.eta]
  obtain rfl := compress_decompress hd0
  -- Reject an identity `Y_0`.
  by_cases h0 : Y0 = 0
  · simp [hP₁, hP₂, hC, h0, compress_zero, labels, spec.verify, validateAndAppendPoint,
      -Prod.mk.eta]
  rcases hd1 : decompress c1 with _ | Y1
  · by_cases h2 : c2 = compressedZero <;>
      simp [hP₁, hP₂, hC, hd0, h0, hd1, hz _ hd1, h2, isIdentity_compress, labels, spec.verify,
        validateAndAppendPoint, -Prod.mk.eta]
  obtain rfl := compress_decompress hd1
  by_cases h1 : Y1 = 0
  · simp [hP₁, hP₂, hC, h0, h1, compress_zero, isIdentity_compress, labels, spec.verify,
      validateAndAppendPoint, -Prod.mk.eta]
  rcases hd2 : decompress c2 with _ | Y2
  · simp [hP₁, hP₂, hC, hd0, h0, hd1, h1, hd2, hz _ hd2, isIdentity_compress, labels, spec.verify,
      validateAndAppendPoint, -Prod.mk.eta]
  obtain rfl := compress_decompress hd2
  by_cases h2 : Y2 = 0
  · simp [hP₁, hP₂, hC, h0, h1, h2, compress_zero, isIdentity_compress, labels, spec.verify,
      validateAndAppendPoint, -Prod.mk.eta]
  -- `Y_3` is appended unvalidated: only its decompression is checked.
  rcases hd3 : decompress c3 with _ | Y3
  · simp [hP₁, hP₂, hC, hd0, h0, hd1, h1, hd2, h2, hd3, isIdentity_compress, labels, spec.verify,
      validateAndAppendPoint, -Prod.mk.eta]
  obtain rfl := compress_decompress hd3
  -- Run the transcript and the batched check: both sides compute the same `msm`.
  simp only [spec.verify, Protocol.verify, batch_eq]
  simp [hP₁, hP₂, hC, hD, hd0, hd1, hd2, hd3, h0, h1, h2, isIdentity_compress, labels,
    validateAndAppendPoint, challengeCAndW_eq, challengeC_eq, Array.to_slice, lift, -Prod.mk.eta]
  split_ifs <;> simp_all

/-- A2.5, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.GroupedValidity3.verify_total
    (proof : rust_extraction.GroupedCiphertext3HandlesValidityProof)
    (P₁ P₂ P₃ : Point) (ct : rust_extraction.GroupedElGamalCiphertext 3#usize)
    (D₁ D₂ D₃ : Point) (hD : ct.handles.val = [D₁, D₂, D₃]) (t : State) :
    ∃ r t', rust_extraction.verify proof P₁ P₂ P₃ ct t = ok (r, t') := by
  obtain ⟨c0, c1, c2, c3, zr, zx⟩ := proof
  unfold rust_extraction.verify
  -- Return `Err` on an identity input.
  by_cases hP₁ : P₁ = 0
  · simp [hP₁]
  by_cases hP₂ : P₂ = 0
  · simp [hP₂]
  by_cases hC : ct.commitment = 0
  · simp [hC]
  unfold rust_extraction.verify_direct
  simp only [hash_context_eq P₁ P₂ P₃ ct D₁ D₂ D₃ hD, bind_ok]
  -- Return `Err` on identity commitment bytes `Y_0`, `Y_1`, `Y_2`, in turn.
  by_cases h0 : c0 = compressedZero
  · simp [hP₁, hP₂, hC, h0, labels, validateAndAppendPoint, -Prod.mk.eta]
  by_cases h1 : c1 = compressedZero
  · simp [hP₁, hP₂, hC, h0, h1, labels, validateAndAppendPoint, -Prod.mk.eta]
  by_cases h2 : c2 = compressedZero
  · simp [hP₁, hP₂, hC, h0, h1, h2, labels, validateAndAppendPoint, -Prod.mk.eta]
  simp [hP₁, hP₂, hC, h0, h1, h2, hD, labels, validateAndAppendPoint, Array.to_slice, lift,
    -Prod.mk.eta]
  -- Return `Err` on a commitment that does not decompress.
  cases decompress c0 <;> cases decompress c1 <;> cases decompress c2 <;> cases decompress c3 <;>
    simp
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.5, refinement: `GroupedCiphertext3HandlesValidityProof::new` is the spec's honest proof
    `spec.protocol.prove`, compressed, on the nonces `y` drawn by `random_nonces`. -/
theorem ZkSdk.GroupedValidity3.new_eq_prove {T : Type}
    (inst : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ P₃ : Point)
    (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (D₁ D₂ D₃ : Point)
    (hD : ct.handles.val = [D₁, D₂, D₃]) (amount : T) (x r : Scalar)
    -- The amount as a scalar.
    (hx : inst.into amount = ok x) (t : State) :
    rust_extraction.new inst P₁ P₂ P₃ ct amount r t =
      (do let y ← rust_extraction.random_nonces 2#usize
          let X := ![P₁, P₂, P₃, ct.commitment, D₁, D₂, D₃]
          let π := spec.protocol.prove t X ![r, x] ![y.val[0]!, y.val[1]!]
          ok (⟨compress (π.Y 0), compress (π.Y 1), compress (π.Y 2), compress (π.Y 3), π.z 0,
              π.z 1⟩,
            (spec.protocol.challengeCAndW t X π.Y π.z).2.2)) := by
  unfold rust_extraction.new rust_extraction.new_direct
  simp only [hash_context_eq P₁ P₂ P₃ ct D₁ D₂ D₃ hD, encryption.elgamal.ElGamalPubkey.get_point,
    encryption.pedersen.PedersenOpening.get_scalar, hx,
    TranscriptProtocol.grouped_ciphertext_validity_proof_domain_separator, bind_ok]
  -- Compare the two continuations of the draw.
  congr 1
  funext y
  -- Read the two nonces out of the drawn array; zeroizing it succeeds (`zeroizeArray_scalar`).
  simp [labels, Array.index_usize, Array.Insts.ZeroizeZeroize.zeroize,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add,
    curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize, msm, -Prod.mk.eta]
  -- Unfold the spec prover, rewriting its transcript before `spec.protocol` is unfolded.
  simp only [Protocol.prove, challengeCAndW_eq, challengeC_eq]
  simp [spec.protocol, -Prod.mk.eta]

open ZkSdk.Pedersen ZkSdk.ElGamal in
/-- A2.5, completeness on the Rust: the sdk accepts the proof its `new` returns, for a grouped
    encryption of `x` under `P₁, P₂ ≠ 0` and `P₃` with one randomness `r`, and drawn nonces
    `y = [y_r, y_x]`, provided neither `C` nor the commitments `Y_0`, `Y_1`, `Y_2` is the
    identity (which `spec.verify` rejects). -/
theorem ZkSdk.GroupedValidity3.new_verify {T : Type}
    (inst : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ P₃ : Point) (t : State)
    (amount : T) (x r : Scalar) (y : Array Scalar 2#usize)
    -- The amount as a scalar.
    (hx : inst.into amount = ok x)
    -- The input guard: `P₁`, `P₂` and `C = x·G + r·H` are not the identity.
    (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) (hC : commit x r ≠ 0)
    -- The commitment guard: `Y_0 = y_r·H + y_x·G` is not the identity, nor are `Y_1 = y_r·P₁`
    -- and `Y_2 = y_r·P₂`, as `y_r ≠ 0` and `P₁, P₂ ≠ 0`.
    (hY₀ : y.val[0]! • H + y.val[1]! • G ≠ 0) (hy_r : y.val[0]! ≠ 0)
    -- The nonces `random_nonces` draws.
    (hrand : rust_extraction.random_nonces 2#usize = ok y) :
    let ct : rust_extraction.GroupedElGamalCiphertext 3#usize :=
      ⟨(encrypt P₁ x r).1,
        Array.make 3#usize [(encrypt P₁ x r).2, (encrypt P₂ x r).2, (encrypt P₃ x r).2]⟩
    ∃ proof t₁, rust_extraction.new inst P₁ P₂ P₃ ct amount r t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof P₁ P₂ P₃ ct t = ok (.Ok (), t₂) := by
  intro ct
  have hD : ct.handles.val = [(encrypt P₁ x r).2, (encrypt P₂ x r).2, (encrypt P₃ x r).2] := rfl
  have hc := spec.completeness t P₁ P₂ P₃ x r y.val[0]! y.val[1]! hP₁ hP₂ hC hY₀ hy_r
  rw [new_eq_prove inst P₁ P₂ P₃ ct _ _ _ hD amount x r hx, hrand]
  simp only [bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  rw [verify_eq_verify _ _ _ _ _ _ _ _ hD]
  refine ⟨_, _, _, _, decompress_compress _, decompress_compress _, decompress_compress _,
    decompress_compress _, ?_⟩
  convert hc using 2 <;> (ext i; fin_cases i <;> rfl)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.GroupedValidity3.verify_eq_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity3.verify_eq_verify

/--
info: 'ZkSdk.GroupedValidity3.verify_total' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity3.verify_total

/--
info: 'ZkSdk.GroupedValidity3.new_eq_prove' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity3.new_eq_prove

/--
info: 'ZkSdk.GroupedValidity3.new_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity3.new_verify
