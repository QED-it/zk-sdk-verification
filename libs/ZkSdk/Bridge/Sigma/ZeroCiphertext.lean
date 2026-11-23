/-
`Bridge/Sigma/ZeroCiphertext.lean` - the extracted zero-ciphertext proof against
`Spec/Sigma/ZeroCiphertext.lean`. Per target, built by the lakefile glob, not imported from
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
import ZkSdk.Spec.Sigma.ZeroCiphertext

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.zero_ciphertext (ZeroCiphertextProof)
export sigma_proofs.zero_ciphertext.ZeroCiphertextProof (verify new hash_context_into_transcript)
export encryption.elgamal (ElGamalCiphertext ElGamalKeypair)
export curve25519_dalek.scalar.Scalar (random)
end rust_extraction

namespace spec
export ZkSdk.ZeroCiphertext (protocol verify completeness)
end spec

/-! ### Labels and context -/

/-- The extracted labels are the spec's. -/
theorem labels :
    bytesOf sigma_proofs.labels.PUBKEY.val = b!"pubkey" ∧
      bytesOf sigma_proofs.labels.CIPHERTEXT.val = b!"ciphertext" ∧
      bytesOf sigma_proofs.labels.Y_P.val = b!"Y_P" ∧
      bytesOf sigma_proofs.labels.Y_D.val = b!"Y_D" ∧
      bytesOf sigma_proofs.labels.C.val = b!"c" ∧
      bytesOf sigma_proofs.labels.Z.val = b!"z" ∧
      bytesOf sigma_proofs.labels.W.val = b!"w" := by
  unfold sigma_proofs.labels.PUBKEY sigma_proofs.labels.CIPHERTEXT sigma_proofs.labels.Y_P
    sigma_proofs.labels.Y_D sigma_proofs.labels.C sigma_proofs.labels.Z sigma_proofs.labels.W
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

/-- `hash_context_into_transcript` absorbs `P`, then `C ‖ D`. -/
@[simp] theorem hash_context_eq (P : Point) (ct : rust_extraction.ElGamalCiphertext)
    (t : State) :
    rust_extraction.hash_context_into_transcript P ct t =
      ok (absorb (absorb t b!"pubkey" (pointBytes P)) b!"ciphertext"
        (pointBytes ct.commitment ++ pointBytes ct.handle)) := by
  simp [rust_extraction.hash_context_into_transcript,
    ciphertext_to_bytes, encryption.elgamal.ElGamalPubkey.to_bytes, core.convert.IntoFrom.into,
    ArrayU832.Insts.CoreConvertFromShared0ElGamalPubkey.from,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    curve25519_dalek.ristretto.CompressedRistretto.to_bytes, liftFun1, lift, Array.to_slice,
    cpArray, merlin.transcript.Transcript.append_message, labels, pointBytes, cpBytes]

/-! ### The spec's challenges -/

/-- `c` is drawn after `P`, `C ‖ D`, the domain separator, `Y_P` and `Y_D`. -/
theorem challengeC_eq (t : State) (P C D : Point) (Y : PointVec 2) :
    spec.protocol.challengeC t ![P, C, D] Y =
      challengeScalar (appendPoint (appendPoint (appendDomSep
        (absorb (absorb t b!"pubkey" (pointBytes P)) b!"ciphertext" (pointBytes C ++ pointBytes D))
        Transcript.zeroCiphertext) b!"Y_P" (compress (Y 0))) b!"Y_D" (compress (Y 1))) b!"c" := by
  simp [Protocol.challengeC, spec.protocol, List.finRange_succ]

/-- `w` is drawn after `c` and `z`. -/
theorem challengeCAndW_eq (t : State) (X : PointVec 3) (Y : PointVec 2)
    (z : ScalarVec 1) :
    spec.protocol.challengeCAndW t X Y z =
      ((spec.protocol.challengeC t X Y).1,
        challengeScalar (appendScalar (spec.protocol.challengeC t X Y).2 b!"z" (z 0)) b!"w") :=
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

/-! ### The batched check -/

/-- The spec's batched check is the sdk's six-term `multiscalar_mul`. -/
theorem batch_eq (P C D : Point) (Y : PointVec 2) (c w z : Scalar) :
    batch w (spec.protocol.lhs ![P, C, D] ![z] - (c • spec.protocol.rhs ![P, C, D] + Y)) =
      msm [z, -c, -1, w * z, -(w * c), -w] [P, H, Y 0, D, C, Y 1] := by
  simp [batch, Fin.sum_univ_two, msm, spec.protocol, Matrix.vecHead, Matrix.vecTail]
  module

end ZkSdk.Bridge

open ZkSdk.Bridge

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
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.ZeroCiphertext.verify_eq_verify
    (proof : rust_extraction.ZeroCiphertextProof) (P : Point)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) :
    (∃ t', rust_extraction.verify proof P ct t = ok (.Ok (), t')) ↔
      ∃ Y_P Y_D, decompress proof.Y_P = some Y_P ∧ decompress proof.Y_D = some Y_D ∧
        spec.verify t ![P, ct.commitment, ct.handle] ⟨![Y_P, Y_D], ![proof.z]⟩ := by
  obtain ⟨cP, cD, z⟩ := proof
  unfold rust_extraction.verify
  -- Reject an identity input: the guard fails both sides.
  by_cases hP : P = 0
  · simp [hP, spec.verify]
  by_cases hC : ct.commitment = 0
  · simp [hP, hC, spec.verify]
  by_cases hD : ct.handle = 0
  · simp [hP, hC, hD, spec.verify]
  -- Split on decompressing `Y_P`, then `Y_D`; a failure fails both sides.
  cases hdP : decompress cP with
  | none =>
    by_cases hY : cP = compressedZero <;>
      simp [hP, hC, hD, hdP, hY, labels, spec.verify, validateAndAppendPoint, -Prod.mk.eta]
  | some YP =>
  obtain rfl := compress_decompress hdP
  -- Reject an identity `Y_P`.
  by_cases hY : YP = 0
  · simp [hP, hC, hD, hY, compress_zero, labels, spec.verify, validateAndAppendPoint, -Prod.mk.eta]
  cases hdD : decompress cD with
  | none =>
    simp [hP, hC, hD, hdP, hdD, hY, isIdentity_compress, labels, spec.verify,
      validateAndAppendPoint, -Prod.mk.eta]
  | some YD =>
  obtain rfl := compress_decompress hdD
  -- Run the transcript and the batched check: both sides compute the same `msm`.
  simp only [spec.verify, Protocol.verify, batch_eq]
  simp [hP, hC, hD, hdP, hdD, hY, isIdentity_compress, labels, validateAndAppendPoint,
    challengeCAndW_eq, challengeC_eq, -Prod.mk.eta]
  split_ifs <;> simp_all

/-- A2.3, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.ZeroCiphertext.verify_total
    (proof : rust_extraction.ZeroCiphertextProof) (P : Point)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) :
    ∃ r t', rust_extraction.verify proof P ct t = ok (r, t') := by
  unfold rust_extraction.verify
  simp [labels, validateAndAppendPoint, -Prod.mk.eta]
  cases decompress proof.Y_P <;> cases decompress proof.Y_D <;> split_ifs <;> simp [-Prod.mk.eta]
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.3, refinement: `ZeroCiphertextProof::new` is the spec's honest proof
    `spec.protocol.prove`, compressed, on the nonce `y` drawn by `Scalar::random`. -/
theorem ZkSdk.ZeroCiphertext.new_eq_prove (kp : rust_extraction.ElGamalKeypair)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) :
    rust_extraction.new kp ct t =
      (do let (y, _) ← rust_extraction.random
            (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
              rand_core.os.OsRng.Insts.Rand_coreRngCore) ()
          let X := ![kp.public, ct.commitment, ct.handle]
          let π := spec.protocol.prove t X ![kp.secret] ![y]
          ok (⟨compress (π.Y 0), compress (π.Y 1), π.z 0⟩,
            (spec.protocol.challengeCAndW t X π.Y π.z).2.2)) := by
  unfold rust_extraction.new
  simp only [encryption.elgamal.ElGamalKeypair.pubkey,
    encryption.elgamal.ElGamalKeypair.impl.secret, encryption.elgamal.ElGamalSecretKey.get_scalar,
    encryption.elgamal.ElGamalPubkey.get_point, encryption.elgamal.DecryptHandle.get_point,
    hash_context_eq, TranscriptProtocol.zero_ciphertext_proof_domain_separator, zeroCiphertextSep,
    bind_ok]
  -- Compare the two continuations of the draw.
  congr 1
  funext ⟨y, _⟩
  simp [labels,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add,
    curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize,
    -Prod.mk.eta]
  -- Unfold the spec prover, rewriting its transcript before `spec.protocol` is unfolded.
  simp only [Protocol.prove, challengeCAndW_eq, challengeC_eq]
  simp [spec.protocol, -Prod.mk.eta]

open ZkSdk.ElGamal in
/-- A2.3, completeness on the Rust: the sdk accepts the proof its `new` returns, for a
    well-formed keypair, an encryption of `0` with randomness `r ≠ 0` and a drawn nonce `y ≠ 0`
    (else `C`, `D` or `Y_P` is the identity, which `spec.verify` rejects). -/
theorem ZkSdk.ZeroCiphertext.new_verify (kp : rust_extraction.ElGamalKeypair) (t : State)
    (r y : Scalar) (g : rand_core.os.OsRng)
    -- `P ≠ 0` follows from `IsKeypair` (`s·P = H ≠ 0`).
    (hkp : IsKeypair ⟨kp.public, kp.secret⟩)
    -- The input guard: `C = r·H` and `D = r·P` are not the identity, as `r ≠ 0` and `P ≠ 0`.
    (hr : r ≠ 0)
    -- The commitment guard: `Y_P = y·P` is not the identity, as `y ≠ 0` and `P ≠ 0`.
    (hy : y ≠ 0)
    -- The nonce `Scalar::random` draws.
    (hrand : rust_extraction.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (y, g)) :
    let ct : rust_extraction.ElGamalCiphertext :=
      ⟨(encrypt kp.public 0 r).1, (encrypt kp.public 0 r).2⟩
    ∃ proof t₁, rust_extraction.new kp ct t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof kp.public ct t = ok (.Ok (), t₂) := by
  intro ct
  have hc := spec.completeness t ⟨kp.public, kp.secret⟩ r y hkp hr hy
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
