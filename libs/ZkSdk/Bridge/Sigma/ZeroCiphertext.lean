/-
`Bridge/Sigma/ZeroCiphertext.lean` - the extracted zero-ciphertext proof against
`Spec/Sigma/ZeroCiphertext.lean`. Per proof, built by the lakefile glob, not imported from
`libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `ZeroCiphertextProof::verify` is equivalent to the spec's `verify`.
The Rust proof holds `Y_P`, `Y_D` as compressed bytes and rejects any that do not decompress;
the spec's proof holds the decompressed points.

`new_eq_prove`: the Rust `ZeroCiphertextProof::new` is the spec's `prove`, on the nonce
of `Scalar::random` (opaque randomness).

A2.3 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness holds under the commitment guard (`new_verify_of_commitmentGuard`, from the spec's
  `completeness_of_commitmentGuard`), but is not perfect (`new_verify_err`). For a uniform nonce,
  it fails with probability `≤ 1/ℓ` (the spec's `completeness_whp`); this is not proven on the
  Rust, as `Scalar::random` is opaque.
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
export ZkSdk.ZeroCiphertext (protocol IsZeroCiphertext context prove inputGuard commitmentGuard
  verify completeness_of_commitmentGuard)
end spec

/-! ### Context -/

open ZkSdk.Bridge.Encode in
/-- `hash_context_into_transcript` is the spec's context absorption: `P`, then `C ‖ D`. -/
@[simp] theorem hash_context_eq (P : Point) (ct : rust_extraction.ElGamalCiphertext)
    (t : State) :
    rust_extraction.hash_context_into_transcript P ct t =
      ok (absorbContext spec.context ![P, ct.commitment, ct.handle] t) := by
  simp [rust_extraction.hash_context_into_transcript, absorbContext, spec.context]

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
  simp only [spec.verify, spec.inputGuard, spec.commitmentGuard, Protocol.verify, batch_eq,
    and_assoc]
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
    simp [*, decompress_compress, spec.protocol]
  split_ifs <;> simp_all [isIdentity_compress]

/-- A2.3, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.ZeroCiphertext.verify_total
    (proof : rust_extraction.ZeroCiphertextProof) (P : Point)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) :
    ∃ r t', rust_extraction.verify proof P ct t = ok (r, t') := by
  unfold rust_extraction.verify
  simp
  -- Return `Err` on an identity input, identity commitment bytes or a commitment that does not
  -- decompress.
  cases decompress proof.Y_P <;> cases decompress proof.Y_D <;> split_ifs <;> simp
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.3, refinement: `ZeroCiphertextProof::new` is the spec's honest proof
    `spec.prove`, compressed, on the nonce `y` drawn by `Scalar::random`. -/
theorem ZkSdk.ZeroCiphertext.new_eq_prove (kp : rust_extraction.ElGamalKeypair)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) :
    rust_extraction.new kp ct t =
      (do let (y, _) ← curve25519_dalek.scalar.Scalar.random
            (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
              rand_core.os.OsRng.Insts.Rand_coreRngCore) ()
          let X := ![kp.public, ct.commitment, ct.handle]
          let π := spec.prove t X ![kp.secret] ![y]
          ok (⟨compress (π.Y 0), compress (π.Y 1), π.z 0⟩,
            (spec.protocol.challengeCAndW (absorbContext spec.context X t) π.Y π.z).2.2)) := by
  unfold rust_extraction.new
  -- Unfold both provers.
  simp [spec.prove, spec.protocol]

/-- A2.3, completeness under the commitment guard on the Rust: for an honest input passing the
    input guard, if the nonce `Scalar::random` draws passes the commitment guard, the sdk accepts
    the proof of `new`. -/
theorem ZkSdk.ZeroCiphertext.new_verify_of_commitmentGuard (kp : rust_extraction.ElGamalKeypair)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) (y : Scalar) (g : rand_core.os.OsRng)
    -- Define the instance `X = [P, C, D]` and the witness `s = [s]`.
    (X : PointVec 3) (s : ScalarVec 1)
    (hX_def : X = ![kp.public, ct.commitment, ct.handle]) (hs_def : s = ![kp.secret])
    -- The witness satisfies the constraints: `s` is the key of `P` and `(C, D)` decrypts to `0`
    -- under `s`.
    (h : spec.IsZeroCiphertext X s)
    -- The input and commitment guards.
    (hX : spec.inputGuard X) (hY : spec.commitmentGuard (spec.prove t X s ![y]))
    -- The nonce `Scalar::random` draws.
    (hrand : curve25519_dalek.scalar.Scalar.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (y, g)) :
    ∃ proof t₁, rust_extraction.new kp ct t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof kp.public ct t = ok (.Ok (), t₂) := by
  subst hX_def hs_def
  simp only [new_eq_prove, hrand, bind_ok]
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify ..).mpr
    ⟨_, _, decompress_compress _, decompress_compress _, ?_⟩⟩
  convert spec.completeness_of_commitmentGuard t _ _ _ h hX hY using 2 <;>
    (ext i; fin_cases i <;> rfl)

/-- A2.3, completeness on the Rust is not perfect: even for an honest input, if `Scalar::random`
    draws `y = 0`, the sdk rejects the proof of `new` with `Err`. -/
theorem ZkSdk.ZeroCiphertext.new_verify_err (kp : rust_extraction.ElGamalKeypair)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) (g : rand_core.os.OsRng)
    -- Define the instance `X = [P, C, D]` and the witness `s = [s]`.
    (X : PointVec 3) (s : ScalarVec 1)
    (hX_def : X = ![kp.public, ct.commitment, ct.handle]) (hs_def : s = ![kp.secret])
    -- The witness satisfies the constraints, and the input guard holds (unused in the proof).
    (_h : spec.IsZeroCiphertext X s) (_hX : spec.inputGuard X)
    -- `Scalar::random` draws `y = 0`.
    (hrand : curve25519_dalek.scalar.Scalar.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (0, g)) :
    ∃ proof t₁, rust_extraction.new kp ct t = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof kp.public ct t = ok (.Err e, t₂) := by
  subst hX_def hs_def
  simp only [new_eq_prove, hrand, bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The verifier returns a result: `Err`, or `Ok`, which the commitment guard rules out.
  obtain ⟨res, t₂, hv⟩ := verify_total ..
  cases res with
  | Err e => exact ⟨e, t₂, hv⟩
  | Ok _ =>
    -- `Ok` gives `spec.verify`, whose commitment guard needs `Y_P = y·P ≠ 0`; but `y = 0`.
    obtain ⟨_, _, h0, -, hv'⟩ := (verify_eq_verify ..).mp ⟨t₂, hv⟩
    rw [decompress_compress, Option.some_inj] at h0
    subst h0
    exfalso
    exact hv'.2.1 (by simp [spec.prove, Protocol.prove, spec.protocol])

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
info: 'ZkSdk.ZeroCiphertext.new_verify_of_commitmentGuard' depends on axioms:
 [propext,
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
#print axioms ZkSdk.ZeroCiphertext.new_verify_of_commitmentGuard

/--
info: 'ZkSdk.ZeroCiphertext.new_verify_err' depends on axioms:
 [propext,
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
#print axioms ZkSdk.ZeroCiphertext.new_verify_err
