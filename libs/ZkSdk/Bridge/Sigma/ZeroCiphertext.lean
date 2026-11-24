/-
`Bridge/Sigma/ZeroCiphertext.lean` - the extracted zero-ciphertext proof against
`Spec/Sigma/ZeroCiphertext.lean`. Per proof, built by the lakefile glob, not imported from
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
import ZkSdk.Bridge.Sigma.Common
import ZkSdk.Spec.Sigma.ZeroCiphertext

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge.ZeroCiphertext

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.zero_ciphertext (ZeroCiphertextProof)
export sigma_proofs.zero_ciphertext.ZeroCiphertextProof (verify new hash_context_into_transcript)
export encryption.elgamal (ElGamalCiphertext ElGamalKeypair)
end rust_extraction

namespace spec
export ZkSdk.ZeroCiphertext (protocol verify completeness)
end spec

/-! ### Context -/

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

/-! ### The batched check -/

/-- The spec's batched check is the sdk's six-term `multiscalar_mul`. -/
theorem batch_eq (P C D : Point) (Y : PointVec 2) (c w z : Scalar) :
    batch w (spec.protocol.lhs ![P, C, D] ![z] - (c • spec.protocol.rhs ![P, C, D] + Y)) =
      msm [z, -c, -1, w * z, -(w * c), -w] [P, H, Y 0, D, C, Y 1] := by
  simp [batch, Fin.sum_univ_two, msm, spec.protocol, Matrix.vecHead, Matrix.vecTail]
  module

end ZkSdk.Bridge.ZeroCiphertext

open ZkSdk.Bridge.ZeroCiphertext

/-! ### A2.3 -/

-- Unfold the model (`Bridge/Sigma/Common.lean`), and this proof's error conversions and
-- domain separator.
open ZkSdk.Bridge.Unfold
attribute [local simp]
  sigma_proofs.errors.ZeroCiphertextProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from
  sigma_proofs.errors.ZeroCiphertextProofVerificationError.Insts.CoreConvertFromTranscriptError.from
  zeroCiphertextSep
-- Keep `challenge_scalar`'s pair explicit (`Model/TranscriptProtocol.lean`).
attribute [-simp] Prod.mk.eta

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
  simp only [spec.verify, Protocol.verify, batch_eq]
  -- Reject an identity input: the guard fails both sides.
  by_cases hX : P = 0 ∨ ct.commitment = 0 ∨ ct.handle = 0
  · rcases hX with h | h | h <;> simp [h]
  simp only [not_or] at hX
  -- Reject identity bytes for `Y_P`: both sides fail.
  by_cases hY : cP = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  -- A commitment that does not decompress fails both sides; else all are encodings, and both
  -- sides run the transcript and compute the same `msm`.
  obtain hdP | ⟨YP, rfl⟩ := Bridge.decompress_cases cP <;>
    obtain hdD | ⟨YD, rfl⟩ := Bridge.decompress_cases cD <;>
    simp [*, decompress_compress, challengeCAndW_eq, challengeC_eq]
  split_ifs <;> simp_all [isIdentity_compress]

/-- A2.3, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.ZeroCiphertext.verify_total
    (proof : rust_extraction.ZeroCiphertextProof) (P : Point)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) :
    ∃ r t', rust_extraction.verify proof P ct t = ok (r, t') := by
  unfold rust_extraction.verify
  simp
  cases decompress proof.Y_P <;> cases decompress proof.Y_D <;> split_ifs <;> simp
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.3, refinement: `ZeroCiphertextProof::new` is the spec's honest proof
    `spec.protocol.prove`, compressed, on the nonce `y` drawn by `Scalar::random`. -/
theorem ZkSdk.ZeroCiphertext.new_eq_prove (kp : rust_extraction.ElGamalKeypair)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) :
    rust_extraction.new kp ct t =
      (do let (y, _) ← curve25519_dalek.scalar.Scalar.random
            (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
              rand_core.os.OsRng.Insts.Rand_coreRngCore) ()
          let X := ![kp.public, ct.commitment, ct.handle]
          let π := spec.protocol.prove t X ![kp.secret] ![y]
          ok (⟨compress (π.Y 0), compress (π.Y 1), π.z 0⟩,
            (spec.protocol.challengeCAndW t X π.Y π.z).2.2)) := by
  unfold rust_extraction.new
  -- Unfold the spec prover, rewriting its transcript before `spec.protocol` is unfolded.
  simp only [Protocol.prove, challengeCAndW_eq, challengeC_eq]
  simp [encryption.elgamal.ElGamalKeypair.pubkey,
    encryption.elgamal.ElGamalKeypair.impl.secret, encryption.elgamal.ElGamalSecretKey.get_scalar,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add,
    curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize, spec.protocol]

open ZkSdk.ElGamal in
/-- A2.3, completeness on the Rust: the sdk accepts the proof its `new` returns, for a
    well-formed keypair, an encryption of `0` with randomness `r ≠ 0` and a drawn nonce `y ≠ 0`. -/
theorem ZkSdk.ZeroCiphertext.new_verify (kp : rust_extraction.ElGamalKeypair) (t : State)
    (r y : Scalar) (g : rand_core.os.OsRng)
    (hkp : IsKeypair ⟨kp.public, kp.secret⟩) (hr : r ≠ 0) (hy : y ≠ 0)
    (hrand : curve25519_dalek.scalar.Scalar.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (y, g)) :
    let ct : rust_extraction.ElGamalCiphertext :=
      ⟨(encrypt kp.public 0 r).1, (encrypt kp.public 0 r).2⟩
    ∃ proof t₁, rust_extraction.new kp ct t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof kp.public ct t = ok (.Ok (), t₂) := by
  intro ct
  simp only [new_eq_prove, hrand, bind_ok]
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify ..).mpr
    ⟨_, _, decompress_compress _, decompress_compress _, ?_⟩⟩
  convert spec.completeness t ⟨kp.public, kp.secret⟩ r y hkp hr hy using 2 <;>
    (ext i; fin_cases i <;> rfl)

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
