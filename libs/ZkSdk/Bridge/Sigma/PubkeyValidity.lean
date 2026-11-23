/-
`Bridge/Sigma/PubkeyValidity.lean` - the extracted pubkey validity proof against
`Spec/Sigma/PubkeyValidity.lean`. Per target, built by the lakefile glob, not imported from
`libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `PubkeyValidityProof::verify` is equivalent to the spec's `verify`.
The Rust proof holds `Y` as compressed bytes and rejects it if it does not decompress; the spec's
proof holds the decompressed point.

`new_eq_prove`: the Rust `PubkeyValidityProof::new` is the spec's `protocol.prove`, on the nonce
of `Scalar::random` (opaque randomness), for a nonzero secret key (else it panics).

A2.8 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness is `new_verify`, the spec's `completeness` through both refinements.
-/
import ZkSdk.Model.PubkeyValidity.Funs
import ZkSdk.Spec.Sigma.PubkeyValidity

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.pubkey_validity (PubkeyValidityProof)
export sigma_proofs.pubkey_validity.PubkeyValidityProof (verify new hash_context_into_transcript)
export encryption.elgamal (ElGamalKeypair)
export curve25519_dalek.scalar.Scalar (random)
end rust_extraction

namespace spec
export ZkSdk.PubkeyValidity (protocol verify completeness)
end spec

/-! ### Labels and context -/

/-- The extracted labels are the spec's. -/
theorem labels :
    bytesOf sigma_proofs.labels.PUBKEY.val = b!"pubkey" ∧
      bytesOf sigma_proofs.labels.Y.val = b!"Y" ∧
      bytesOf sigma_proofs.labels.C.val = b!"c" := by
  unfold sigma_proofs.labels.PUBKEY sigma_proofs.labels.Y sigma_proofs.labels.C
  decide

/-- `hash_context_into_transcript` absorbs `P`. -/
@[simp] theorem hash_context_eq (P : Point) (t : State) :
    rust_extraction.hash_context_into_transcript P t =
      ok (absorb t b!"pubkey" (pointBytes P)) := by
  simp [rust_extraction.hash_context_into_transcript,
    encryption.elgamal.ElGamalPubkey.to_bytes, core.convert.IntoFrom.into,
    ArrayU832.Insts.CoreConvertFromShared0ElGamalPubkey.from,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    curve25519_dalek.ristretto.CompressedRistretto.to_bytes, liftFun1, lift, Array.to_slice,
    cpArray, merlin.transcript.Transcript.append_message, labels, pointBytes, cpBytes]

/-! ### The spec's challenge -/

/-- `c` is drawn after `P`, the domain separator and `Y`. -/
theorem challengeC_eq (t : State) (P : Point) (Y : PointVec 1) :
    spec.protocol.challengeC t ![P] Y =
      challengeScalar (appendPoint (appendDomSep (absorb t b!"pubkey" (pointBytes P))
        Transcript.pubkey) b!"Y" (compress (Y 0))) b!"c" := by
  simp [Protocol.challengeC, spec.protocol, List.finRange_succ]

/-! ### Multiscalar multiplications -/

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

/-- The spec's check is the sdk's three-term `vartime_multiscalar_mul`: with one constraint,
    `batch` ignores `w`. -/
theorem batch_eq (P : Point) (Y : PointVec 1) (c w z : Scalar) :
    batch w (spec.protocol.lhs ![P] ![z] - (c • spec.protocol.rhs ![P] + Y)) =
      msm [z, -c, -1] [H, P, Y 0] := by
  simp [batch, msm, spec.protocol, Matrix.vecHead]
  module

end ZkSdk.Bridge

open ZkSdk.Bridge

/-! ### A2.8 -/

-- Unfold the model's getters, trait shims and error conversions in the proofs below.
attribute [local simp] encryption.elgamal.ElGamalPubkey.get_point
  curve25519_dalek.traits.IsIdentity.Blanket.is_identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq liftFun1 liftFun2
  core.convert.IntoFrom.into
  sigma_proofs.errors.PubkeyValidityProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from
  sigma_proofs.errors.PubkeyValidityProofVerificationError.Insts.CoreConvertFromTranscriptError.from
  core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or curve25519_dalek.ristretto.CompressedRistretto.decompress
  Shared0Scalar.Insts.CoreOpsArithNegScalar.neg curve25519_dalek.scalar.Scalar.ONE
  encryption.pedersen.pedersen_h pubkeySep

/-- A2.8, correctness: the Rust verifier accepts exactly when the commitment decompresses and the
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.PubkeyValidity.verify_eq_verify
    (proof : rust_extraction.PubkeyValidityProof) (P : Point) (t : State) :
    (∃ t', rust_extraction.verify proof P t = ok (.Ok (), t')) ↔
      ∃ Y, decompress proof.Y = some Y ∧ spec.verify t ![P] ⟨![Y], ![proof.z]⟩ := by
  obtain ⟨c0, z⟩ := proof
  unfold rust_extraction.verify
  -- Reject an identity input: the guard fails both sides.
  by_cases hP : P = 0
  · simp [hP, spec.verify]
  -- Bytes that do not decompress are not the identity's, so they pass `validate_and_append_point`.
  have hz : ∀ c, decompress c = none → c ≠ compressedZero := fun c h hc => by
    simp [hc, ← compress_zero, decompress_compress] at h
  -- Split on decompressing `Y`; a failure fails both sides.
  rcases hd0 : decompress c0 with _ | Y0
  · simp [hP, hd0, hz _ hd0, labels, spec.verify, validateAndAppendPoint, -Prod.mk.eta]
  obtain rfl := compress_decompress hd0
  -- Reject an identity `Y`.
  by_cases h0 : Y0 = 0
  · simp [hP, h0, compress_zero, labels, spec.verify, validateAndAppendPoint, -Prod.mk.eta]
  -- Run the transcript and the check: both sides compute the same `msm`.
  simp only [spec.verify, Protocol.verify, Protocol.challengeCAndW, batch_eq]
  simp [hP, hd0, h0, isIdentity_compress, labels, validateAndAppendPoint, challengeC_eq,
    -Prod.mk.eta]
  split_ifs <;> simp_all

/-- A2.8, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when the commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.PubkeyValidity.verify_total
    (proof : rust_extraction.PubkeyValidityProof) (P : Point) (t : State) :
    ∃ r t', rust_extraction.verify proof P t = ok (r, t') := by
  obtain ⟨c0, z⟩ := proof
  unfold rust_extraction.verify
  -- Return `Err` on an identity input.
  by_cases hP : P = 0
  · simp [hP]
  -- Return `Err` on identity commitment bytes.
  by_cases h0 : c0 = compressedZero
  · simp [hP, h0, labels, validateAndAppendPoint, -Prod.mk.eta]
  simp [hP, h0, labels, validateAndAppendPoint, -Prod.mk.eta]
  -- Return `Err` on a commitment that does not decompress.
  cases decompress c0 <;> simp
  -- The check passes or fails.
  split_ifs <;> simp

/-- A2.8, refinement: for a nonzero secret key `s`, `PubkeyValidityProof::new` is the spec's
    honest proof `spec.protocol.prove` on the witness `s⁻¹`, compressed, on the nonce `y` drawn
    by `Scalar::random`. -/
theorem ZkSdk.PubkeyValidity.new_eq_prove (kp : rust_extraction.ElGamalKeypair) (t : State)
    -- `new` asserts `s ≠ 0`.
    (hs : kp.secret ≠ 0) :
    rust_extraction.new kp t =
      (do let (y, _) ← rust_extraction.random
            (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
              rand_core.os.OsRng.Insts.Rand_coreRngCore) ()
          let X := ![kp.public]
          let π := spec.protocol.prove t X ![kp.secret⁻¹] ![y]
          ok (⟨compress (π.Y 0), π.z 0⟩, (spec.protocol.challengeC t X π.Y).2)) := by
  unfold rust_extraction.new
  simp only [encryption.elgamal.ElGamalKeypair.pubkey,
    encryption.elgamal.ElGamalKeypair.impl.secret, encryption.elgamal.ElGamalSecretKey.get_scalar,
    hash_context_eq, TranscriptProtocol.pubkey_proof_domain_separator, pubkeySep, bind_ok]
  -- Pass the assertion `s ≠ 0`.
  simp [curve25519_dalek.scalar.Scalar.ZERO, core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default, curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq,
    hs, massert, curve25519_dalek.scalar.Scalar.invert, -Prod.mk.eta]
  -- Compare the two continuations of the draw.
  congr 1
  funext ⟨y, _⟩
  simp [labels,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    SharedAScalar.Insts.CoreOpsArithMulScalarScalar.mul,
    Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add,
    curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize,
    -Prod.mk.eta]
  -- Unfold the spec prover, rewriting its transcript before `spec.protocol` is unfolded.
  simp only [Protocol.prove, challengeC_eq]
  simp [spec.protocol, -Prod.mk.eta]

open ZkSdk.ElGamal in
/-- A2.8, completeness on the Rust: the sdk accepts the proof its `new` returns, for a
    well-formed keypair and a drawn nonce `y ≠ 0` (else `Y = y·H` is the identity, which
    `spec.verify` rejects). -/
theorem ZkSdk.PubkeyValidity.new_verify (kp : rust_extraction.ElGamalKeypair) (t : State)
    (y : Scalar) (g : rand_core.os.OsRng)
    -- `s ≠ 0` is `IsKeypair`'s first conjunct.
    (hkp : IsKeypair ⟨kp.public, kp.secret⟩)
    -- The commitment guard: `Y = y·H` is not the identity, as `y ≠ 0` and `H ≠ 0`.
    (hy : y ≠ 0)
    -- The nonce `Scalar::random` draws.
    (hrand : rust_extraction.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (y, g)) :
    ∃ proof t₁, rust_extraction.new kp t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof kp.public t = ok (.Ok (), t₂) := by
  have hc := spec.completeness t ⟨kp.public, kp.secret⟩ y hkp hy
  rw [new_eq_prove kp t hkp.1, hrand]
  simp only [bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The commitment decompresses: `decompress (compress Y) = some Y`.
  rw [verify_eq_verify]
  refine ⟨_, decompress_compress _, ?_⟩
  convert hc using 2 <;> (ext i; fin_cases i; rfl)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.PubkeyValidity.verify_eq_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.PubkeyValidity.verify_eq_verify

/--
info: 'ZkSdk.PubkeyValidity.verify_total' depends on axioms: [propext,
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
#print axioms ZkSdk.PubkeyValidity.verify_total

/--
info: 'ZkSdk.PubkeyValidity.new_eq_prove' depends on axioms: [propext,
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
#print axioms ZkSdk.PubkeyValidity.new_eq_prove

/--
info: 'ZkSdk.PubkeyValidity.new_verify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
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
#print axioms ZkSdk.PubkeyValidity.new_verify
