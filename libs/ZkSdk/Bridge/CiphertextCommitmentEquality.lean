/-
`Bridge/CiphertextCommitmentEquality.lean` - the extracted ciphertext-commitment equality proof
against `Spec/CiphertextCommitmentEquality.lean`. Per target, built by the lakefile glob, not
imported from `libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `CiphertextCommitmentEqualityProof::verify` is equivalent to the
spec's `verify`. The Rust proof holds `Y_0`, `Y_1`, `Y_2` as compressed bytes and rejects any that
do not decompress; the spec's proof holds the decompressed points.

`new_eq_prove`: the Rust `CiphertextCommitmentEqualityProof::new` is the spec's `protocol.prove`,
on the three nonces of `random_nonces` (opaque randomness, `sigma-nonces.patch`).

A2.1 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness is `new_verify`, the spec's `completeness` through both refinements.
-/
import ZkSdk.Model.CiphertextCommitmentEquality.Funs
import ZkSdk.Spec.CiphertextCommitmentEquality

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma ZkSdk.CiphertextCommitmentEquality

namespace ZkSdk.Bridge

/-! ### Labels and context -/

/-- The extracted labels are the spec's. -/
theorem labels :
    bytesOf sigma_proofs.labels.PUBKEY.val = b!"pubkey" ∧
      bytesOf sigma_proofs.labels.CIPHERTEXT.val = b!"ciphertext" ∧
      bytesOf sigma_proofs.labels.COMMITMENT.val = b!"commitment" ∧
      bytesOf sigma_proofs.labels.Y_0.val = b!"Y_0" ∧
      bytesOf sigma_proofs.labels.Y_1.val = b!"Y_1" ∧
      bytesOf sigma_proofs.labels.Y_2.val = b!"Y_2" ∧
      bytesOf sigma_proofs.labels.C.val = b!"c" ∧
      bytesOf sigma_proofs.labels.Z_S.val = b!"z_s" ∧
      bytesOf sigma_proofs.labels.Z_X.val = b!"z_x" ∧
      bytesOf sigma_proofs.labels.Z_R.val = b!"z_r" ∧
      bytesOf sigma_proofs.labels.W.val = b!"w" := by
  unfold sigma_proofs.labels.PUBKEY sigma_proofs.labels.CIPHERTEXT sigma_proofs.labels.COMMITMENT
    sigma_proofs.labels.Y_0 sigma_proofs.labels.Y_1 sigma_proofs.labels.Y_2 sigma_proofs.labels.C
    sigma_proofs.labels.Z_S sigma_proofs.labels.Z_X sigma_proofs.labels.Z_R sigma_proofs.labels.W
  decide

/-- `hash_context_into_transcript` absorbs `P`, then `C ‖ D`, then `C'`. -/
@[simp] theorem hash_context_eq (P : Point) (ct : encryption.elgamal.ElGamalCiphertext)
    (C' : Point) (t : State) :
    sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof.hash_context_into_transcript
        P ct C' t =
      ok (absorb (absorb (absorb t b!"pubkey" (pointBytes P)) b!"ciphertext"
        (pointBytes ct.commitment ++ pointBytes ct.handle)) b!"commitment" (pointBytes C')) := by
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
  simp [sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof.hash_context_into_transcript,
    ciphertext_to_bytes, encryption.elgamal.ElGamalPubkey.to_bytes, core.convert.IntoFrom.into,
    ArrayU832.Insts.CoreConvertFromShared0ElGamalPubkey.from,
    encryption.pedersen.PedersenCommitment.to_bytes,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    curve25519_dalek.ristretto.CompressedRistretto.to_bytes, liftFun1, lift, Array.to_slice,
    cpArray, merlin.transcript.Transcript.append_message, labels, pointBytes, cpBytes]

/-! ### The spec's challenges -/

/-- `c` is drawn after `P`, `C ‖ D`, `C'`, the domain separator, `Y_0`, `Y_1` and `Y_2`. -/
theorem challengeC_eq (t : State) (P C D C' : Point) (Y : PointVec 3) :
    protocol.challengeC t ![P, C, D, C'] Y =
      challengeScalar (appendPoint (appendPoint (appendPoint (appendDomSep
        (absorb (absorb (absorb t b!"pubkey" (pointBytes P)) b!"ciphertext"
          (pointBytes C ++ pointBytes D)) b!"commitment" (pointBytes C'))
        Transcript.ciphertextCommitmentEquality) b!"Y_0" (compress (Y 0))) b!"Y_1"
          (compress (Y 1))) b!"Y_2" (compress (Y 2))) b!"c" := by
  simp [Protocol.challengeC, protocol, List.finRange_succ]

/-- `w` is drawn after `c`, `z_s`, `z_x` and `z_r`. -/
theorem challengeCAndW_eq (t : State) (X : PointVec 4) (Y : PointVec 3)
    (z : ScalarVec 3) :
    protocol.challengeCAndW t X Y z =
      ((protocol.challengeC t X Y).1,
        challengeScalar (appendScalar (appendScalar (appendScalar (protocol.challengeC t X Y).2
          b!"z_s" (z 0)) b!"z_x" (z 1)) b!"z_r" (z 2)) b!"w") :=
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
  simp [curve25519_dalek.traits.VartimeMultiscalarMul.vartime_multiscalar_mul.default,
    curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsVartimeMultiscalarMulRistrettoPoint.optional_multiscalar_mul,
    collect, Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    Shared0T.Insts.CoreBorrowBorrow.borrow, listIntoIterator,
    drain_list (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator _ n) (fun _ => rfl)
      (Usize.max + 1) ss.val (by have := ss.property; scalar_tac),
    drain_list (core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator _ n) (fun _ => rfl)
      (Usize.max + 1) ps.val (by have := ps.property; scalar_tac)]
  -- Drain the points wrapped in `some`: every one is `some`.
  rw [drain_list _ (fun _ => rfl) (Usize.max + 1) _ (by have := ps.property; simp; scalar_tac)]
  have hsome : ∀ l : List Point, l.mapM some = some l := by
    intro l
    induction l <;> simp_all [List.mapM_cons]
  simp [hsome]

/-- The spec's batched check is the sdk's eleven-term `vartime_multiscalar_mul`. -/
theorem batch_eq (P C D C' : Point) (Y : PointVec 3) (c w z_s z_x z_r : Scalar) :
    batch w (protocol.lhs ![P, C, D, C'] ![z_s, z_x, z_r] -
        (c • protocol.rhs ![P, C, D, C'] + Y)) =
      msm [z_s, -c, -1, w * z_x, w * z_s, -w * c, -w, w * w * z_x, w * w * z_r, -(w * w) * c,
        -(w * w)] [P, H, Y 0, G, D, C, Y 1, G, H, C', Y 2] := by
  simp [batch, Fin.sum_univ_three, msm, protocol, Matrix.vecHead, Matrix.vecTail]
  module

end ZkSdk.Bridge

open ZkSdk.Bridge

/-! ### A2.1 -/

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
  curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT ciphertextCommitmentEqualitySep

/-- A2.1, correctness: the Rust verifier accepts exactly when the commitments decompress and the
    spec verifier `CiphertextCommitmentEquality.verify` accepts. -/
theorem ZkSdk.CiphertextCommitmentEquality.verify_eq_verify
    (proof : sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof)
    (P : Point) (ct : encryption.elgamal.ElGamalCiphertext) (C' : Point) (t : State) :
    (∃ t', proof.verify P ct C' t = ok (.Ok (), t')) ↔
      ∃ Y_0 Y_1 Y_2, decompress proof.Y_0 = some Y_0 ∧ decompress proof.Y_1 = some Y_1 ∧
        decompress proof.Y_2 = some Y_2 ∧
        verify t ![P, ct.commitment, ct.handle, C'] ⟨![Y_0, Y_1, Y_2],
          ![proof.z_s, proof.z_x, proof.z_r]⟩ := by
  obtain ⟨c0, c1, c2, zs, zx, zr⟩ := proof
  unfold sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof.verify
  -- Reject an identity input: the guard fails both sides.
  by_cases hP : P = 0
  · simp [hP, verify]
  by_cases hC : ct.commitment = 0
  · simp [hP, hC, verify]
  by_cases hD : ct.handle = 0
  · simp [hP, hC, hD, verify]
  by_cases hC' : C' = 0
  · simp [hP, hC, hD, hC', verify]
  -- Bytes that do not decompress are not the identity's, so they pass `validate_and_append_point`.
  have hz : ∀ c, decompress c = none → c ≠ compressedZero := fun c h hc => by
    simp [hc, ← compress_zero, decompress_compress] at h
  -- Split on decompressing `Y_0`, `Y_1`, `Y_2` in turn; a failure fails both sides.
  rcases hd0 : decompress c0 with _ | Y0
  · by_cases h1 : c1 = compressedZero <;> by_cases h2 : c2 = compressedZero <;>
      simp [hP, hC, hD, hC', hd0, hz _ hd0, h1, h2, labels, verify, validateAndAppendPoint,
        -Prod.mk.eta]
  obtain rfl := compress_decompress hd0
  -- Reject an identity `Y_0`.
  by_cases h0 : Y0 = 0
  · simp [hP, hC, hD, hC', h0, compress_zero, labels, verify, validateAndAppendPoint,
      -Prod.mk.eta]
  rcases hd1 : decompress c1 with _ | Y1
  · by_cases h2 : c2 = compressedZero <;>
      simp [hP, hC, hD, hC', hd0, h0, hd1, hz _ hd1, h2, isIdentity_compress, labels, verify,
        validateAndAppendPoint, -Prod.mk.eta]
  obtain rfl := compress_decompress hd1
  by_cases h1 : Y1 = 0
  · simp [hP, hC, hD, hC', h0, h1, compress_zero, isIdentity_compress, labels, verify,
      validateAndAppendPoint, -Prod.mk.eta]
  rcases hd2 : decompress c2 with _ | Y2
  · simp [hP, hC, hD, hC', hd0, h0, hd1, h1, hd2, hz _ hd2, isIdentity_compress, labels, verify,
      validateAndAppendPoint, -Prod.mk.eta]
  obtain rfl := compress_decompress hd2
  by_cases h2 : Y2 = 0
  · simp [hP, hC, hD, hC', h0, h1, h2, compress_zero, isIdentity_compress, labels, verify,
      validateAndAppendPoint, -Prod.mk.eta]
  -- Run the transcript and the batched check: both sides compute the same `msm`.
  simp only [verify, Protocol.verify, batch_eq]
  simp [hP, hC, hD, hC', hd0, hd1, hd2, h0, h1, h2, isIdentity_compress, labels,
    validateAndAppendPoint, challengeCAndW_eq, challengeC_eq, -Prod.mk.eta]
  split_ifs <;> simp_all

/-- A2.1, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or the spec's `verify` rejects. -/
theorem ZkSdk.CiphertextCommitmentEquality.verify_total
    (proof : sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof)
    (P : Point) (ct : encryption.elgamal.ElGamalCiphertext) (C' : Point) (t : State) :
    ∃ r t', proof.verify P ct C' t = ok (r, t') := by
  obtain ⟨c0, c1, c2, zs, zx, zr⟩ := proof
  unfold sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof.verify
  -- Return `Err` on an identity input.
  by_cases hP : P = 0
  · simp [hP]
  by_cases hC : ct.commitment = 0
  · simp [hC]
  by_cases hD : ct.handle = 0
  · simp [hD]
  by_cases hC' : C' = 0
  · simp [hC']
  -- Return `Err` on an identity or undecompressable commitment, in turn.
  by_cases h0 : c0 = compressedZero
  · simp [hP, hC, hD, hC', h0, labels, validateAndAppendPoint, -Prod.mk.eta]
  by_cases h1 : c1 = compressedZero
  · simp [hP, hC, hD, hC', h0, h1, labels, validateAndAppendPoint, -Prod.mk.eta]
  by_cases h2 : c2 = compressedZero
  · simp [hP, hC, hD, hC', h0, h1, h2, labels, validateAndAppendPoint, -Prod.mk.eta]
  simp [hP, hC, hD, hC', h0, h1, h2, labels, validateAndAppendPoint, -Prod.mk.eta]
  cases decompress c0 <;> cases decompress c1 <;> cases decompress c2 <;> simp
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.1, refinement: `CiphertextCommitmentEqualityProof::new` is the spec's honest proof
    `protocol.prove`, compressed, on the nonces `y` drawn by `random_nonces`. -/
theorem ZkSdk.CiphertextCommitmentEquality.new_eq_prove (kp : encryption.elgamal.ElGamalKeypair)
    (ct : encryption.elgamal.ElGamalCiphertext) (C' : Point) (r : Scalar) (amount : Std.U64)
    (t : State) :
    sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof.new kp ct C' r
        amount t =
      (do let (y, _) ← sigma_proofs.ciphertext_commitment_equality.random_nonces ()
          let X := ![kp.public, ct.commitment, ct.handle, C']
          let π := protocol.prove t X ![kp.secret, ofNat amount.val, r]
            ![y.val[0]!, y.val[1]!, y.val[2]!]
          ok (⟨compress (π.Y 0), compress (π.Y 1), compress (π.Y 2), π.z 0, π.z 1, π.z 2⟩,
            (protocol.challengeCAndW t X π.Y π.z).2.2)) := by
  unfold sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof.new
  simp only [encryption.elgamal.ElGamalKeypair.pubkey,
    encryption.elgamal.ElGamalKeypair.impl.secret, encryption.elgamal.ElGamalSecretKey.get_scalar,
    encryption.elgamal.ElGamalPubkey.get_point, encryption.elgamal.DecryptHandle.get_point,
    encryption.pedersen.PedersenOpening.get_scalar,
    curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from, liftFun1, hash_context_eq,
    TranscriptProtocol.ciphertext_commitment_equality_proof_domain_separator,
    ciphertextCommitmentEqualitySep, bind_ok]
  -- Compare the two continuations of the draw.
  congr 1
  funext ⟨y, _⟩
  -- Zeroize the nonces' array element by element: it stays of length 3.
  have hz : ∀ l : List Scalar,
      l.mapM curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize = ok (l.map fun _ => 0) :=
    fun l => mapM_ok_map (fun _ => 0) l
  -- Read the three nonces out of the drawn array.
  simp [labels, Array.index_usize, Array.Insts.ZeroizeZeroize.zeroize, hz,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add,
    curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize, msm,
    -Prod.mk.eta]
  -- Unfold the spec prover, rewriting its transcript before `protocol` is unfolded.
  simp only [Protocol.prove, challengeCAndW_eq, challengeC_eq]
  simp [protocol, -Prod.mk.eta]

open ZkSdk.Pedersen ZkSdk.ElGamal in
/-- A2.1, completeness on the Rust: the sdk accepts the proof its `new` returns, for a
    well-formed keypair, an encryption and a commitment of the same amount, and drawn nonces
    `y = [y_s, y_x, y_r]`, provided none of `C`, `D`, `C'` and the commitments `Y` is the
    identity (which `verify` rejects). -/
theorem ZkSdk.CiphertextCommitmentEquality.new_verify (kp : encryption.elgamal.ElGamalKeypair)
    (t : State) (amount : Std.U64) (r_enc r : Scalar) (y : Array Scalar 3#usize)
    (g : rand_core.os.OsRng)
    -- `P ≠ 0` follows from `IsKeypair` (`s·P = H ≠ 0`).
    (hkp : IsKeypair ⟨kp.public, kp.secret⟩)
    -- The input guard: `C = x·G + r_enc·H`, `D = r_enc·P` and `C' = x·G + r·H` are not the
    -- identity.
    (hC : commit (ofNat amount.val) r_enc ≠ 0) (hD : r_enc ≠ 0)
    (hC' : commit (ofNat amount.val) r ≠ 0)
    -- The commitment guard: `Y_0 = y_s·P`, `Y_1 = y_x·G + y_s·D` and `Y_2 = y_x·G + y_r·H` are
    -- not the identity.
    (hY₀ : y.val[0]! ≠ 0) (hY₁ : y.val[1]! • G + y.val[0]! • r_enc • kp.public ≠ 0)
    (hY₂ : y.val[1]! • G + y.val[2]! • H ≠ 0)
    -- The nonces `random_nonces` draws.
    (hrand : sigma_proofs.ciphertext_commitment_equality.random_nonces () = ok (y, g)) :
    let x := ofNat amount.val
    let ct : encryption.elgamal.ElGamalCiphertext :=
      ⟨(encrypt kp.public x r_enc).1, (encrypt kp.public x r_enc).2⟩
    ∃ proof t₁, sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof.new
        kp ct (commit x r) r amount t = ok (proof, t₁) ∧
      ∃ t₂, proof.verify kp.public ct (commit x r) t = ok (.Ok (), t₂) := by
  intro x ct
  have hc := CiphertextCommitmentEquality.completeness t ⟨kp.public, kp.secret⟩ x r_enc r
    y.val[0]! y.val[1]! y.val[2]! hkp hC hD hC' hY₀ hY₁ hY₂
  rw [new_eq_prove, hrand]
  simp only [bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  rw [verify_eq_verify]
  refine ⟨_, _, _, decompress_compress _, decompress_compress _, decompress_compress _, ?_⟩
  convert hc using 2 <;> (ext i; fin_cases i <;> rfl)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.CiphertextCommitmentEquality.verify_eq_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCommitmentEquality.verify_eq_verify

/--
info: 'ZkSdk.CiphertextCommitmentEquality.verify_total' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCommitmentEquality.verify_total

/--
info: 'ZkSdk.CiphertextCommitmentEquality.new_eq_prove' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCommitmentEquality.new_eq_prove

/--
info: 'ZkSdk.CiphertextCommitmentEquality.new_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCommitmentEquality.new_verify
