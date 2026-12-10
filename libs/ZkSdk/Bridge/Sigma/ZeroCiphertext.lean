/-
`Bridge/Sigma/ZeroCiphertext.lean` - the extracted zero-ciphertext proof against
`Spec/Sigma/ZeroCiphertext.lean`. Per proof, built by the lakefile glob, not imported from
`libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `ZeroCiphertextProof::verify` is equivalent to the spec's `verify`.
The Rust proof holds `Y_P`, `Y_D` as compressed bytes and rejects any that do not decompress;
the spec's proof holds the decompressed points.

`new_eq_prove`: the Rust `ZeroCiphertextProof::new` is the spec's `prove`, on the nonce
of `Scalar::random` (opaque randomness): `new` draws it, then runs `newWithNonces`.

A2.3 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness holds with high probability only: the sdk accepts the proof of `new` if its nonce
  passes the commitment guard (`new_verify_of_commitmentGuard`), and rejects it with `Err` for
  `y = 0` (`new_verify_fails`), with probability `≤ 1/ℓ` for a uniform nonce (`new_verify_prob`).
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
export curve25519_dalek.scalar.Scalar (random)
end rust_extraction

namespace spec
export ZkSdk.ZeroCiphertext (protocol IsZeroCiphertext context prove inputGuard commitmentGuard
  verify completeness_iff completeness_prob)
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

/-! ### Instance -/

/-- The spec's instance `X = [P, C, D]` from `new`'s arguments. -/
def instanceOf (kp : rust_extraction.ElGamalKeypair) (ct : rust_extraction.ElGamalCiphertext) :
    PointVec 3 :=
  ![kp.public, ct.commitment, ct.handle]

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

/-- The spec's honest proof on the nonce `y`, compressed: `ZeroCiphertextProof::new` after its
    nonce draw (`new_eq_prove`). -/
noncomputable def ZkSdk.ZeroCiphertext.newWithNonces (kp : rust_extraction.ElGamalKeypair)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) (y : ScalarVec 1) :
    Result (rust_extraction.ZeroCiphertextProof × State) :=
  let X := instanceOf kp ct
  let π := spec.prove t X ![kp.secret] y
  ok (⟨compress (π.Y 0), compress (π.Y 1), π.z 0⟩,
    (spec.protocol.challengeCAndW (absorbContext spec.context X t) π.Y π.z).2.2)

/-- A2.3, refinement: `ZeroCiphertextProof::new` is the spec's honest proof
    `spec.prove`, compressed, on the nonce `y` drawn by `Scalar::random` (`newWithNonces ![y]`). -/
theorem ZkSdk.ZeroCiphertext.new_eq_prove (kp : rust_extraction.ElGamalKeypair)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) :
    rust_extraction.new kp ct t =
      (do let (y, _) ← rust_extraction.random
            (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
              rand_core.os.OsRng.Insts.Rand_coreRngCore) ()
          newWithNonces kp ct t ![y]) := by
  unfold rust_extraction.new
  -- Unfold both provers.
  simp [newWithNonces, instanceOf, spec.prove, spec.protocol]

/-- A2.3, completeness under the commitment guard on the Rust: for an honest input passing the
    input guard, if the nonce `Scalar::random` draws passes the commitment guard, the sdk accepts
    the proof of `new`. -/
theorem ZkSdk.ZeroCiphertext.new_verify_of_commitmentGuard (kp : rust_extraction.ElGamalKeypair)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) (y : Scalar) (g : rand_core.os.OsRng)
    -- The witness satisfies the constraints: `s` is the key of `P`, and `(C, D)` decrypts to `0`.
    (h : spec.IsZeroCiphertext (instanceOf kp ct) ![kp.secret])
    -- The input and commitment guards.
    (hX : spec.inputGuard (instanceOf kp ct))
    (hY : spec.commitmentGuard (spec.prove t (instanceOf kp ct) ![kp.secret] ![y]))
    -- The nonce `Scalar::random` draws.
    (hrand : rust_extraction.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (y, g)) :
    ∃ proof t₁, rust_extraction.new kp ct t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof kp.public ct t = ok (.Ok (), t₂) := by
  simp only [new_eq_prove, hrand, bind_ok]
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify ..).mpr
    ⟨_, _, decompress_compress _, decompress_compress _, ?_⟩⟩
  convert (spec.completeness_iff t _ _ _ h hX).mpr hY using 2 <;> (ext i; fin_cases i <;> rfl)

/-- A2.3, completeness on the Rust is not perfect: for every input, honest ones included, if
    `Scalar::random` draws `y = 0`, the sdk rejects the proof of `new` with `Err`. -/
theorem ZkSdk.ZeroCiphertext.new_verify_fails (kp : rust_extraction.ElGamalKeypair)
    (ct : rust_extraction.ElGamalCiphertext) (t : State) (g : rand_core.os.OsRng)
    -- `Scalar::random` draws `y = 0`.
    (hrand : rust_extraction.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (0, g)) :
    ∃ proof t₁, rust_extraction.new kp ct t = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof kp.public ct t = ok (.Err e, t₂) := by
  simp only [new_eq_prove, hrand, bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The verifier returns a result: `Err`, or `Ok`, which the commitment guard rules out.
  obtain ⟨res, t₂, hv⟩ := verify_total ..
  cases res with
  | Err e => exact ⟨e, t₂, hv⟩
  | Ok _ =>
    -- `Ok` gives `spec.verify`, whose commitment guard needs `Y_P = y·P ≠ 0`; but `y = 0`.
    obtain ⟨_, _, h0, -, hv'⟩ := (verify_eq_verify ..).mp ⟨t₂, hv⟩
    cases (decompress_compress _).symm.trans h0
    exact (hv'.2.1 (by simp [spec.prove, Protocol.prove, spec.protocol])).elim

/-! ### Completeness probability

`new_verify_prob`: `verify` rejects the proof of `new` with probability `≤ 1/ℓ`, so accepts it
with probability `≥ 1 - 1/ℓ`, since:
- `new` is `newWithNonces y` on its drawn nonce `y` (`new_eq_prove`), assumed uniform
  (`uniformNonces`);
- a rejected proof fails `spec.verify` (`verify_eq_verify`), with probability `≤ 1/ℓ`
  (`spec.completeness_prob`);
- `verify` never panics (`verify_total`): a proof it does not reject, it accepts.
-/

open scoped ENNReal in
/-- A2.3, completeness with high probability on the Rust: for an honest input passing the input
    guard, the sdk rejects the proof of `new` with `Err` with probability `≤ 1/ℓ`, if
    `Scalar::random` draws uniformly (trusted base). As `new` returns and `verify` never panics
    (`verify_total`), the sdk accepts with probability `≥ 1 - 1/ℓ`. -/
theorem ZkSdk.ZeroCiphertext.new_verify_prob (kp : rust_extraction.ElGamalKeypair)
    (ct : rust_extraction.ElGamalCiphertext) (t : State)
    -- The witness satisfies the constraints, and the input guard holds.
    (h : spec.IsZeroCiphertext (instanceOf kp ct) ![kp.secret])
    (hX : spec.inputGuard (instanceOf kp ct)) :
    -- `Pr_{y uniform} [verify (newWithNonces y) = Err] ≤ 1/ℓ`.
    uniformNonces 1 {y | ∃ proof t₁, newWithNonces kp ct t y = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof kp.public ct t = ok (.Err e, t₂)} ≤
      1 / (ell : ℝ≥0∞) := by
  -- A rejected proof fails `spec.verify` (`verify_eq_verify`), which happens with probability
  -- `≤ 1/ℓ` (`spec.completeness_prob`).
  refine le_trans (MeasureTheory.measure_mono ?_) (spec.completeness_prob t _ _ h hX)
  rintro y ⟨proof, t₁, hn, e, t₂, hv⟩ hok
  -- The proof decompresses, so `spec.verify` would make the sdk return `Ok`, not `Err`.
  refine (verify_eq_verify proof kp.public ct t).not.mp (by simp [hv]) ?_
  simp only [newWithNonces, ok.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, -⟩ := hn
  exact ⟨_, _, decompress_compress _, decompress_compress _, by
    convert hok using 2 <;> (ext i; fin_cases i <;> rfl)⟩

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
info: 'ZkSdk.ZeroCiphertext.new_verify_fails' depends on axioms:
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
#print axioms ZkSdk.ZeroCiphertext.new_verify_fails

/--
info: 'ZkSdk.ZeroCiphertext.new_verify_prob' depends on axioms:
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
#print axioms ZkSdk.ZeroCiphertext.new_verify_prob
