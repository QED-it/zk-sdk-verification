/-
`Bridge/Sigma/PubkeyValidity.lean` - the extracted pubkey validity proof against
`Spec/Sigma/PubkeyValidity.lean`. Per proof, built by the lakefile glob, not imported from
`libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `PubkeyValidityProof::verify` is equivalent to the spec's `verify`.
The Rust proof holds `Y` as compressed bytes and rejects it if it does not decompress; the spec's
proof holds the decompressed point.

`new_eq_prove`: the Rust `PubkeyValidityProof::new` is the spec's `prove`, on the nonce
of `Scalar::random` (opaque randomness), for a nonzero secret key (else it panics).

A2.8 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness holds under the commitment guard (`new_verify_of_commitmentGuard`, from the spec's
  `completeness_of_commitmentGuard`), but is not perfect (`new_verify_err`). For a uniform nonce,
  it fails with probability `≤ 1/ℓ` (the spec's `completeness_whp`); this is not proven on the
  Rust, as `Scalar::random` is opaque.
-/
import ZkSdk.Bridge.Sigma.Common
import ZkSdk.Spec.Sigma.PubkeyValidity

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge.PubkeyValidity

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
export ZkSdk.PubkeyValidity (protocol IsValidPubkey context prove inputGuard commitmentGuard
  verify completeness_of_commitmentGuard)
end spec

/-! ### Context -/

open ZkSdk.Bridge.Encode in
/-- `hash_context_into_transcript` is the spec's context absorption: `P`. -/
@[simp] theorem hash_context_eq (P : Point) (t : State) :
    rust_extraction.hash_context_into_transcript P t =
      ok (absorbContext spec.context ![P] t) := by
  simp [rust_extraction.hash_context_into_transcript, absorbContext, spec.context]

/-! ### The batched check -/

/-- The spec's check is the sdk's three-term `vartime_multiscalar_mul`: with one constraint,
    `batch` ignores `w`. -/
theorem batch_eq (P : Point) (Y : PointVec 1) (c w z : Scalar) :
    batch w (spec.protocol.lhs ![P] ![z] - (c • spec.protocol.rhs ![P] + Y)) =
      msm [z, -c, -1] [H, P, Y 0] := by
  simp [batch, msm, spec.protocol, Matrix.vecHead]
  module

end ZkSdk.Bridge.PubkeyValidity

open ZkSdk.Bridge.PubkeyValidity

/-! ### A2.8 -/

-- Unfold the model (`Bridge/Sigma/Common.lean`), and this proof's error conversions and
-- domain separator.
open ZkSdk.Bridge.Unfold
attribute [local simp]
  sigma_proofs.errors.PubkeyValidityProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from
  sigma_proofs.errors.PubkeyValidityProofVerificationError.Insts.CoreConvertFromTranscriptError.from
  pubkeySep
-- Keep `challenge_scalar`'s pair explicit (`Model/TranscriptProtocol.lean`).
attribute [-simp] Prod.mk.eta

/-- A2.8, correctness: the Rust verifier accepts exactly when the commitment decompresses and the
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.PubkeyValidity.verify_eq_verify
    (proof : rust_extraction.PubkeyValidityProof) (P : Point) (t : State) :
    (∃ t', rust_extraction.verify proof P t = ok (.Ok (), t')) ↔
      ∃ Y, decompress proof.Y = some Y ∧ spec.verify t ![P] ⟨![Y], ![proof.z]⟩ := by
  obtain ⟨c0, z⟩ := proof
  unfold rust_extraction.verify
  simp only [spec.verify, spec.inputGuard, spec.commitmentGuard, Protocol.verify,
    Protocol.challengeCAndW, batch_eq]
  -- Reject an identity input, then identity bytes for `Y`: both sides fail.
  by_cases hP : P = 0
  · simp [hP]
  by_cases h0 : c0 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  -- A commitment that does not decompress fails both sides; else it is an encoding, and both
  -- sides run the transcript and compute the same `msm`.
  obtain hd0 | ⟨Y0, rfl⟩ := Bridge.decompress_cases c0 <;>
    simp [*, decompress_compress, spec.protocol]
  split_ifs <;> simp_all [isIdentity_compress]

/-- A2.8, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when the commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.PubkeyValidity.verify_total
    (proof : rust_extraction.PubkeyValidityProof) (P : Point) (t : State) :
    ∃ r t', rust_extraction.verify proof P t = ok (r, t') := by
  unfold rust_extraction.verify
  simp
  -- Return `Err` on an identity input, identity commitment bytes or a commitment that does not
  -- decompress.
  cases decompress proof.Y <;> split_ifs <;> simp
  -- The check passes or fails.
  split_ifs <;> simp

/-- A2.8, refinement: for a nonzero secret key `s`, `PubkeyValidityProof::new` is the spec's
    honest proof `spec.prove` on the witness `s⁻¹`, compressed, on the nonce `y` drawn
    by `Scalar::random`. -/
theorem ZkSdk.PubkeyValidity.new_eq_prove (kp : rust_extraction.ElGamalKeypair) (t : State)
    -- `new` asserts `s ≠ 0`.
    (hs : kp.secret ≠ 0) :
    rust_extraction.new kp t =
      (do let (y, _) ← rust_extraction.random
            (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
              rand_core.os.OsRng.Insts.Rand_coreRngCore) ()
          let X := ![kp.public]
          let π := spec.prove t X ![kp.secret⁻¹] ![y]
          ok (⟨compress (π.Y 0), π.z 0⟩,
            (spec.protocol.challengeC (absorbContext spec.context X t) π.Y).2)) := by
  unfold rust_extraction.new
  -- Unfold both provers, passing the Rust's assertion `s ≠ 0`.
  simp [curve25519_dalek.scalar.Scalar.ZERO, core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default, curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq,
    hs, massert, curve25519_dalek.scalar.Scalar.invert, spec.prove, spec.protocol]

/-- A2.8, completeness under the commitment guard on the Rust: for an honest input passing the
    input guard, if the nonce `Scalar::random` draws passes the commitment guard, the sdk accepts
    the proof of `new`. -/
theorem ZkSdk.PubkeyValidity.new_verify_of_commitmentGuard (kp : rust_extraction.ElGamalKeypair)
    (t : State) (y : Scalar) (g : rand_core.os.OsRng)
    -- Define the instance `X = [P]` and the witness `s = [s⁻¹]`.
    (X : PointVec 1) (s : ScalarVec 1)
    (hX_def : X = ![kp.public]) (hs_def : s = ![kp.secret⁻¹])
    -- The witness satisfies the constraint: `s` is the key of `P`.
    (h : spec.IsValidPubkey X s)
    -- The input and commitment guards.
    (hX : spec.inputGuard X) (hY : spec.commitmentGuard (spec.prove t X s ![y]))
    -- The nonce `Scalar::random` draws.
    (hrand : rust_extraction.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (y, g)) :
    ∃ proof t₁, rust_extraction.new kp t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof kp.public t = ok (.Ok (), t₂) := by
  subst hX_def hs_def
  -- `new` asserts `s ≠ 0`: else `P = s⁻¹·H = 0`, which the input guard rejects.
  have hs : kp.secret ≠ 0 := fun h0 => hX (by simpa [spec.IsValidPubkey, h0] using h.symm)
  simp only [new_eq_prove kp t hs, hrand, bind_ok]
  -- The commitment decompresses: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify ..).mpr ⟨_, decompress_compress _, ?_⟩⟩
  convert spec.completeness_of_commitmentGuard t _ _ _ h hX hY using 2 <;>
    (ext i; fin_cases i; rfl)

/-- A2.8, completeness on the Rust is not perfect: even for an honest input, if `Scalar::random`
    draws `y = 0`, the sdk rejects the proof of `new` with `Err`. -/
theorem ZkSdk.PubkeyValidity.new_verify_err (kp : rust_extraction.ElGamalKeypair) (t : State)
    (g : rand_core.os.OsRng)
    -- Define the instance `X = [P]` and the witness `s = [s⁻¹]`.
    (X : PointVec 1) (s : ScalarVec 1)
    (hX_def : X = ![kp.public]) (hs_def : s = ![kp.secret⁻¹])
    -- The witness satisfies the constraint, and the input guard holds.
    (h : spec.IsValidPubkey X s) (hX : spec.inputGuard X)
    -- `Scalar::random` draws `y = 0`.
    (hrand : rust_extraction.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (0, g)) :
    ∃ proof t₁, rust_extraction.new kp t = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof kp.public t = ok (.Err e, t₂) := by
  subst hX_def hs_def
  -- `new` asserts `s ≠ 0`: else `P = s⁻¹·H = 0`, which the input guard rejects.
  have hs : kp.secret ≠ 0 := fun h0 => hX (by simpa [spec.IsValidPubkey, h0] using h.symm)
  simp only [new_eq_prove kp t hs, hrand, bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The verifier returns a result: `Err`, or `Ok`, which the commitment guard rules out.
  obtain ⟨res, t₂, hv⟩ := verify_total ..
  cases res with
  | Err e => exact ⟨e, t₂, hv⟩
  | Ok _ =>
    -- `Ok` gives `spec.verify`, whose commitment guard needs `Y = y·H ≠ 0`; but `y = 0`.
    obtain ⟨_, h0, hv'⟩ := (verify_eq_verify ..).mp ⟨t₂, hv⟩
    rw [decompress_compress, Option.some_inj] at h0
    subst h0
    exfalso
    exact hv'.2.1 (by simp [spec.prove, Protocol.prove, spec.protocol])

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
info: 'ZkSdk.PubkeyValidity.new_verify_of_commitmentGuard' depends on axioms:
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
#print axioms ZkSdk.PubkeyValidity.new_verify_of_commitmentGuard

/--
info: 'ZkSdk.PubkeyValidity.new_verify_err' depends on axioms:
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
#print axioms ZkSdk.PubkeyValidity.new_verify_err
