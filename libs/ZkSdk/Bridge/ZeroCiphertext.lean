/-
`Bridge/ZeroCiphertext.lean` - the extracted zero-ciphertext proof against
`Spec/ZeroCiphertext.lean`. Per target, built by the lakefile glob, not imported from
`libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `ZeroCiphertextProof::verify` is equivalent to the spec's `verify`.
The Rust proof holds `Y_P`, `Y_D` as compressed bytes and rejects any that do not decompress;
the spec's proof holds the decompressed points.

`new_eq_prove`: the Rust `ZeroCiphertextProof::new` is the spec's `protocol.prove`, on the nonce
of `Scalar::random` (opaque randomness).

A2.3 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness is `new_verify`, the spec's `completeness` through both refinements.
-/
import ZkSdk.Model.ZeroCiphertext.Funs
import ZkSdk.Spec.ZeroCiphertext

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge ZkSdk.Transcript
open ZkSdk.Sigma ZkSdk.ZeroCiphertext
open merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol

namespace ZkSdk.Bridge

/-! ### Labels and context -/

/-- The extracted labels are the spec's. -/
theorem labels :
    bytesOf sigma_proofs.labels.PUBKEY.val = b!"pubkey" ∧
      bytesOf sigma_proofs.labels.CIPHERTEXT.val = b!"ciphertext" ∧
      bytesOf sigma_proofs.labels.Y_P.val = b!"Y_P" ∧
      bytesOf sigma_proofs.labels.Y_D.val = b!"Y_D" ∧
      bytesOf sigma_proofs.labels.C.val = b!"c" ∧
      bytesOf sigma_proofs.labels.Z.val = b!"z" ∧
      bytesOf sigma_proofs.labels.W.val = b!"w" ∧
      bytesOf transcript.DOM_SEP.val = domSep ∧
      bytesOf transcript.ZERO_CIPHERTEXT_PROOF.val = Transcript.zeroCiphertext := by
  unfold sigma_proofs.labels.PUBKEY sigma_proofs.labels.CIPHERTEXT sigma_proofs.labels.Y_P
    sigma_proofs.labels.Y_D sigma_proofs.labels.C sigma_proofs.labels.Z sigma_proofs.labels.W
    transcript.DOM_SEP transcript.ZERO_CIPHERTEXT_PROOF
  decide

/-- `hash_context_into_transcript` absorbs `P`, then `C ‖ D`. -/
@[simp] theorem hash_context_eq (P : Point) (ct : encryption.elgamal.ElGamalCiphertext)
    (t : State) :
    sigma_proofs.zero_ciphertext.ZeroCiphertextProof.hash_context_into_transcript P ct t =
      ok (absorb (absorb t b!"pubkey" (pointBytes P)) b!"ciphertext"
        (pointBytes ct.commitment ++ pointBytes ct.handle)) := by
  -- Compute `ElGamalCiphertext::to_bytes`: the commitment's bytes, then the handle's.
  have ciphertext_to_bytes : ct.to_bytes = ok (arrayOf (pointBytes ct.commitment ++
      pointBytes ct.handle) (by simp [pointBytes, cpBytes, CompressedPoint.length_eq])) := by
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
    simp [List.setSlice!, pointBytes, cpBytes, List.take_of_length_le,
      (compress _).length_eq]
  simp [sigma_proofs.zero_ciphertext.ZeroCiphertextProof.hash_context_into_transcript,
    ciphertext_to_bytes, encryption.elgamal.ElGamalPubkey.to_bytes, core.convert.IntoFrom.into,
    ArrayU832.Insts.CoreConvertFromShared0ElGamalPubkey.from,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    curve25519_dalek.ristretto.CompressedRistretto.to_bytes, liftFun1, lift, Array.to_slice,
    cpArray, merlin.transcript.Transcript.append_message, labels, pointBytes, cpBytes]

/-! ### This target's `TranscriptProtocol` methods, as in `Bridge/Transcript.lean` -/

/-- Refinement: `zero_ciphertext_proof_domain_separator` is `zeroCiphertextSep`. -/
@[simp] theorem zero_ciphertext_proof_domain_separator_eq_zeroCiphertextSep (t : State) :
    zero_ciphertext_proof_domain_separator t = ok (zeroCiphertextSep t) := by
  simp [zero_ciphertext_proof_domain_separator, merlin.transcript.Transcript.append_message,
    zeroCiphertextSep, appendDomSep, labels]

/-- Refinement: `append_scalar` is `appendScalar`. -/
@[simp] theorem append_scalar_eq_appendScalar (t : State) (label : Slice Std.U8)
    (s : Scalar) :
    append_scalar t label s = ok (appendScalar t (bytesOf label.val) s) := by
  simp [append_scalar, curve25519_dalek.scalar.Scalar.as_bytes,
    curve25519_dalek.scalar.Scalar.to_bytes, liftFun1, scalarArray, arrayOf, Array.to_slice, lift,
    merlin.transcript.Transcript.append_message, appendScalar]

/-- Refinement: `append_point` is `appendPoint`. -/
@[simp] theorem append_point_eq_appendPoint (t : State) (label : Slice Std.U8)
    (p : CompressedPoint) :
    append_point t label p = ok (appendPoint t (bytesOf label.val) p) := by
  simp [append_point, curve25519_dalek.ristretto.CompressedRistretto.as_bytes, liftFun1,
    cpArray, arrayOf, Array.to_slice, lift, merlin.transcript.Transcript.append_message,
    appendPoint, cpBytes]

/-- Refinement: `validate_and_append_point` is `validateAndAppendPoint`; `none` is
    `Err(ValidationError)` with `t` unchanged, `some t'` is `Ok(())` with `t'`. -/
@[simp] theorem validate_and_append_point_eq_validateAndAppendPoint (t : State)
    (label : Slice Std.U8) (p : CompressedPoint) :
    validate_and_append_point t label p =
      ok (match validateAndAppendPoint t (bytesOf label.val) p with
        | none => (.Err .ValidationError, t)
        | some t' => (.Ok (), t')) := by
  simp only [validate_and_append_point, validateAndAppendPoint, isIdentity,
    curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity,
    curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq, liftFun2,
    curve25519_dalek.traits.IsIdentity.Blanket.is_identity]
  by_cases h : p = compressedZero <;>
    simp [h, curve25519_dalek.ristretto.CompressedRistretto.as_bytes, liftFun1, cpArray, arrayOf,
      Array.to_slice, lift, merlin.transcript.Transcript.append_message, appendPoint, cpBytes]

/-- Refinement: `challenge_scalar` is `challengeScalar`. Stated as an explicit pair, unlike in
    `Bridge/Transcript.lean`, so the `let (c, t) := ...` of `verify` reduces under
    `simp [-Prod.mk.eta]`. -/
@[simp] theorem challenge_scalar_eq_challengeScalar (t : State) (label : Slice Std.U8) :
    challenge_scalar t label =
      ok ((challengeScalar t (bytesOf label.val)).1,
        (challengeScalar t (bytesOf label.val)).2) := by
  simp [challenge_scalar, merlin.transcript.Transcript.challenge_bytes, lift,
    Array.to_slice_mut, Array.from_slice, curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide,
    challengeScalar, wideLen, List.take_of_length_le, bytesOf_map_u8]

/-! ### The spec's challenges -/

/-- `c` is drawn after `P`, `C ‖ D`, the domain separator, `Y_P` and `Y_D`. -/
theorem challengeC_eq (t : State) (P C D : Point) (Y : PointVec 2) :
    protocol.challengeC t ![P, C, D] Y =
      challengeScalar (appendPoint (appendPoint (appendDomSep
        (absorb (absorb t b!"pubkey" (pointBytes P)) b!"ciphertext" (pointBytes C ++ pointBytes D))
        Transcript.zeroCiphertext) b!"Y_P" (compress (Y 0))) b!"Y_D" (compress (Y 1))) b!"c" := by
  simp [Protocol.challengeC, protocol, List.finRange_succ]

/-- `w` is drawn after `c` and `z`. -/
theorem challengeCAndW_eq (t : State) (X : PointVec 3) (Y : PointVec 2)
    (z : ScalarVec 1) :
    protocol.challengeCAndW t X Y z =
      ((protocol.challengeC t X Y).1,
        challengeScalar (appendScalar (protocol.challengeC t X Y).2 b!"z" (z 0)) b!"w") :=
  rfl

/-! ### The batched check -/

/-- `multiscalar_mul` over two arrays of one length is the interface's `msm`. -/
@[simp] theorem multiscalar_mul_array {n : Usize} (ss : Array Scalar n)
    (ps : Array Point n) :
    curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _)
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _) ss ps = ok (msm ss.val ps.val) := by
  simp [curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul,
    collect, Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    Shared0T.Insts.CoreBorrowBorrow.borrow,
    drain_list (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator _ n) (fun _ => rfl)
      (Usize.max + 1) ss.val (by have := ss.property; scalar_tac),
    drain_list (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator _ n) (fun _ => rfl)
      (Usize.max + 1) ps.val (by have := ps.property; scalar_tac)]

/-- The spec's batched check is the sdk's six-term `multiscalar_mul`. -/
theorem batch_eq (P C D : Point) (Y : PointVec 2) (c w z : Scalar) :
    batch w (protocol.lhs ![P, C, D] ![z] - (c • protocol.rhs ![P, C, D] + Y)) =
      msm [z, -c, -1, w * z, -(w * c), -w] [P, H, Y 0, D, C, Y 1] := by
  simp [batch, Fin.sum_univ_two, msm, protocol, Matrix.vecHead, Matrix.vecTail]
  module

end ZkSdk.Bridge

/-! ### A2.3 -/

-- Unfold the model's getters, trait shims and error conversions in the two proofs below.
attribute [local simp] encryption.elgamal.ElGamalPubkey.get_point
  encryption.pedersen.PedersenCommitment.get_point encryption.elgamal.DecryptHandle.get_point
  curve25519_dalek.traits.IsIdentity.Blanket.is_identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq liftFun1 liftFun2
  core.convert.IntoFrom.into
  sigma_proofs.errors.ZeroCiphertextProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from
  sigma_proofs.errors.ZeroCiphertextProofVerificationError.Insts.CoreConvertFromTranscriptError.from
  core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or curve25519_dalek.ristretto.CompressedRistretto.decompress
  Shared0Scalar.Insts.CoreOpsArithNegScalar.neg
  Shared0Scalar.Insts.CoreOpsArithMulSharedAScalarScalar.mul curve25519_dalek.scalar.Scalar.ONE
  encryption.pedersen.pedersen_h zeroCiphertextSep

/-- A2.3, correctness: the Rust verifier accepts exactly when the commitments decompress and the
    spec verifier `ZeroCiphertext.verify` accepts. -/
theorem ZkSdk.ZeroCiphertext.verify_eq_verify
    (proof : sigma_proofs.zero_ciphertext.ZeroCiphertextProof) (P : Point)
    (ct : encryption.elgamal.ElGamalCiphertext) (t : State) :
    (∃ t', proof.verify P ct t = ok (.Ok (), t')) ↔
      ∃ Y_P Y_D, decompress proof.Y_P = some Y_P ∧ decompress proof.Y_D = some Y_D ∧
        verify t ![P, ct.commitment, ct.handle] ⟨![Y_P, Y_D], ![proof.z]⟩ := by
  obtain ⟨cP, cD, z⟩ := proof
  unfold sigma_proofs.zero_ciphertext.ZeroCiphertextProof.verify
  -- Reject an identity input: the guard fails both sides.
  by_cases hP : P = 0
  · simp [hP, verify]
  by_cases hC : ct.commitment = 0
  · simp [hP, hC, verify]
  by_cases hD : ct.handle = 0
  · simp [hP, hC, hD, verify]
  -- Split on decompressing `Y_P`, then `Y_D`; a failure fails both sides.
  cases hdP : decompress cP with
  | none =>
    by_cases hY : cP = compressedZero <;>
      simp [hP, hC, hD, hdP, hY, labels, verify, validateAndAppendPoint, -Prod.mk.eta]
  | some YP =>
  obtain rfl := compress_decompress hdP
  -- Reject an identity `Y_P`.
  by_cases hY : YP = 0
  · simp [hP, hC, hD, hY, compress_zero, labels, verify, validateAndAppendPoint, -Prod.mk.eta]
  cases hdD : decompress cD with
  | none =>
    simp [hP, hC, hD, hdP, hdD, hY, isIdentity_compress, labels, verify, validateAndAppendPoint,
      -Prod.mk.eta]
  | some YD =>
  obtain rfl := compress_decompress hdD
  -- Run the transcript and the batched check: both sides compute the same `msm`.
  simp only [verify, Protocol.verify, batch_eq]
  simp [hP, hC, hD, hdP, hdD, hY, isIdentity_compress, labels, validateAndAppendPoint,
    challengeCAndW_eq, challengeC_eq, -Prod.mk.eta]
  split_ifs <;> simp_all

/-- A2.3, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when the spec rejects. -/
theorem ZkSdk.ZeroCiphertext.verify_total
    (proof : sigma_proofs.zero_ciphertext.ZeroCiphertextProof) (P : Point)
    (ct : encryption.elgamal.ElGamalCiphertext) (t : State) :
    ∃ r t', proof.verify P ct t = ok (r, t') := by
  unfold sigma_proofs.zero_ciphertext.ZeroCiphertextProof.verify
  simp [labels, validateAndAppendPoint, -Prod.mk.eta]
  cases decompress proof.Y_P <;> cases decompress proof.Y_D <;> split_ifs <;> simp [-Prod.mk.eta]
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.3, refinement: `ZeroCiphertextProof::new` is the spec's honest proof
    `protocol.prove`, compressed, on the nonce `y` drawn by `Scalar::random`. -/
theorem ZkSdk.ZeroCiphertext.new_eq_prove (kp : encryption.elgamal.ElGamalKeypair)
    (ct : encryption.elgamal.ElGamalCiphertext) (t : State) :
    sigma_proofs.zero_ciphertext.ZeroCiphertextProof.new kp ct t =
      (do let (y, _) ← curve25519_dalek.scalar.Scalar.random
            (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
              rand_core.os.OsRng.Insts.Rand_coreRngCore) ()
          let X := ![kp.public, ct.commitment, ct.handle]
          let π := protocol.prove t X ![kp.secret] ![y]
          ok (⟨compress (π.Y 0), compress (π.Y 1), π.z 0⟩,
            (protocol.challengeCAndW t X π.Y π.z).2.2)) := by
  unfold sigma_proofs.zero_ciphertext.ZeroCiphertextProof.new
  simp only [encryption.elgamal.ElGamalKeypair.pubkey,
    encryption.elgamal.ElGamalKeypair.impl.secret, encryption.elgamal.ElGamalSecretKey.get_scalar,
    encryption.elgamal.ElGamalPubkey.get_point, encryption.elgamal.DecryptHandle.get_point,
    hash_context_eq, zero_ciphertext_proof_domain_separator_eq_zeroCiphertextSep,
    zeroCiphertextSep, bind_ok]
  -- Compare the two continuations of the draw.
  congr 1
  funext ⟨y, _⟩
  simp [labels,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add,
    curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize,
    -Prod.mk.eta]
  -- Unfold the spec prover, rewriting its transcript before `protocol` is unfolded.
  simp only [Protocol.prove, challengeCAndW_eq, challengeC_eq]
  simp [protocol, -Prod.mk.eta]

open ZkSdk.ElGamal in
/-- A2.3, completeness on the Rust: the sdk accepts the proof its `new` returns, for a
    well-formed keypair, an encryption of `0` with randomness `r ≠ 0` and a drawn nonce `y ≠ 0`. -/
theorem ZkSdk.ZeroCiphertext.new_verify (kp : encryption.elgamal.ElGamalKeypair) (t : State)
    (r y : Scalar) (g : rand_core.os.OsRng)
    (hkp : IsKeypair ⟨kp.public, kp.secret⟩) (hr : r ≠ 0) (hy : y ≠ 0)
    (hrand : curve25519_dalek.scalar.Scalar.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (y, g)) :
    let ct : encryption.elgamal.ElGamalCiphertext :=
      ⟨(encrypt kp.public 0 r).1, (encrypt kp.public 0 r).2⟩
    ∃ proof t₁, sigma_proofs.zero_ciphertext.ZeroCiphertextProof.new kp ct t = ok (proof, t₁) ∧
      ∃ t₂, proof.verify kp.public ct t = ok (.Ok (), t₂) := by
  intro ct
  have hc := ZeroCiphertext.completeness t ⟨kp.public, kp.secret⟩ r y hkp hr hy
  rw [new_eq_prove, hrand]
  simp only [bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  rw [verify_eq_verify]
  refine ⟨_, _, decompress_compress _, decompress_compress _, ?_⟩
  convert hc using 2 <;> (ext i; fin_cases i <;> rfl)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.ZeroCiphertext.verify_eq_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms ZkSdk.ZeroCiphertext.verify_eq_verify

/--
info: 'ZkSdk.ZeroCiphertext.verify_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms ZkSdk.ZeroCiphertext.verify_total

/--
info: 'ZkSdk.ZeroCiphertext.new_eq_prove' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 compress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint,
 oracle]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.ZeroCiphertext.new_eq_prove

/--
info: 'ZkSdk.ZeroCiphertext.new_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.ZeroCiphertext.new_verify
