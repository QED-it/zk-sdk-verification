/-
`Bridge/Sigma/PubkeyValidity.lean` - the extracted pubkey validity proof against
`Spec/Sigma/PubkeyValidity.lean`. Per proof, built by the lakefile glob, not imported from
`libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `PubkeyValidityProof::verify` is equivalent to the spec's `verify`.
The Rust proof holds `Y` as compressed bytes and rejects it if it does not decompress; the spec's
proof holds the decompressed point.

`new_eq_prove`: the Rust `PubkeyValidityProof::new` is the spec's `prove`, on the nonce
of `Scalar::random` (opaque randomness), for a nonzero secret key (else it panics): `new` draws
the nonce, then runs `newWithNonces`.

A2.8 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness holds with high probability only: the sdk accepts the proof of `new` if its nonce
  passes the commitment guard (`new_verify_of_commitmentGuard`), and rejects it with `Err` for
  `y = 0` (`new_verify_fails`), with probability `≤ 1/ℓ` for a uniform nonce (`new_verify_prob`).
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
  verify completeness_iff completeness_prob)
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

/-! ### Instance -/

/-- The spec's instance `X = [P]` from `new`'s arguments. -/
def instanceOf (kp : rust_extraction.ElGamalKeypair) : PointVec 1 := ![kp.public]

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

/-- The spec's honest proof on the nonce `y`, compressed: `PubkeyValidityProof::new` after its
    nonce draw (`new_eq_prove`). -/
noncomputable def ZkSdk.PubkeyValidity.newWithNonces (kp : rust_extraction.ElGamalKeypair)
    (t : State) (y : ScalarVec 1) : Result (rust_extraction.PubkeyValidityProof × State) :=
  let X := instanceOf kp
  let π := spec.prove t X ![kp.secret⁻¹] y
  ok (⟨compress (π.Y 0), π.z 0⟩, (spec.protocol.challengeC (absorbContext spec.context X t) π.Y).2)

/-- A2.8, refinement: for a nonzero secret key `s`, `PubkeyValidityProof::new` is the spec's
    honest proof `spec.prove` on the witness `s⁻¹`, compressed, on the nonce `y` drawn
    by `Scalar::random` (`newWithNonces ![y]`). -/
theorem ZkSdk.PubkeyValidity.new_eq_prove (kp : rust_extraction.ElGamalKeypair) (t : State)
    -- `new` asserts `s ≠ 0`.
    (hs : kp.secret ≠ 0) :
    rust_extraction.new kp t =
      (do let (y, _) ← rust_extraction.random
            (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
              rand_core.os.OsRng.Insts.Rand_coreRngCore) ()
          newWithNonces kp t ![y]) := by
  unfold rust_extraction.new
  -- Unfold both provers, passing the Rust's assertion `s ≠ 0`.
  simp [curve25519_dalek.scalar.Scalar.ZERO, core.cmp.impls.PartialEqShared.ne,
    core.cmp.PartialEq.ne.default, curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq,
    hs, massert, curve25519_dalek.scalar.Scalar.invert, newWithNonces, instanceOf, spec.prove,
    spec.protocol]

/-- A2.8, completeness under the commitment guard on the Rust: for an honest input passing the
    input guard, if the nonce `Scalar::random` draws passes the commitment guard, the sdk accepts
    the proof of `new`. -/
theorem ZkSdk.PubkeyValidity.new_verify_of_commitmentGuard (kp : rust_extraction.ElGamalKeypair)
    (t : State) (y : Scalar) (g : rand_core.os.OsRng)
    -- The witness satisfies the constraint: `s` is the key of `P` (so `s ≠ 0`, as `new` asserts).
    (h : spec.IsValidPubkey (instanceOf kp) ![kp.secret⁻¹])
    -- The input and commitment guards.
    (hX : spec.inputGuard (instanceOf kp))
    (hY : spec.commitmentGuard (spec.prove t (instanceOf kp) ![kp.secret⁻¹] ![y]))
    -- The nonce `Scalar::random` draws.
    (hrand : rust_extraction.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (y, g)) :
    ∃ proof t₁, rust_extraction.new kp t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof kp.public t = ok (.Ok (), t₂) := by
  simp only [new_eq_prove kp t (by simpa using h.1), hrand, bind_ok]
  -- The commitment decompresses: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify ..).mpr ⟨_, decompress_compress _, ?_⟩⟩
  convert (spec.completeness_iff t _ _ _ h hX).mpr hY using 2 <;> (ext i; fin_cases i; rfl)

/-- A2.8, completeness on the Rust is not perfect: for every keypair with `s ≠ 0` (else `new`
    panics), honest ones included, if `Scalar::random` draws `y = 0`, the sdk rejects with `Err`. -/
theorem ZkSdk.PubkeyValidity.new_verify_fails (kp : rust_extraction.ElGamalKeypair) (t : State)
    (g : rand_core.os.OsRng)
    -- `new` asserts `s ≠ 0`.
    (hs : kp.secret ≠ 0)
    -- `Scalar::random` draws `y = 0`.
    (hrand : rust_extraction.random
      (rand_core.CryptoRngCore.Blanket rand_core.os.OsRng.Insts.Rand_coreCryptoRng
        rand_core.os.OsRng.Insts.Rand_coreRngCore) () = ok (0, g)) :
    ∃ proof t₁, rust_extraction.new kp t = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof kp.public t = ok (.Err e, t₂) := by
  simp only [new_eq_prove kp t hs, hrand, bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The verifier returns a result: `Err`, or `Ok`, which the commitment guard rules out.
  obtain ⟨res, t₂, hv⟩ := verify_total ..
  cases res with
  | Err e => exact ⟨e, t₂, hv⟩
  | Ok _ =>
    -- `Ok` gives `spec.verify`, whose commitment guard needs `Y = y·H ≠ 0`; but `y = 0`.
    obtain ⟨_, h0, hv'⟩ := (verify_eq_verify ..).mp ⟨t₂, hv⟩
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
/-- A2.8, completeness with high probability on the Rust: for an honest input passing the input
    guard, the sdk rejects the proof of `new` with `Err` with probability `≤ 1/ℓ`, if
    `Scalar::random` draws uniformly (trusted base). As `new` returns and `verify` never panics
    (`verify_total`), the sdk accepts with probability `≥ 1 - 1/ℓ`. -/
theorem ZkSdk.PubkeyValidity.new_verify_prob (kp : rust_extraction.ElGamalKeypair) (t : State)
    -- The witness satisfies the constraint, and the input guard holds.
    (h : spec.IsValidPubkey (instanceOf kp) ![kp.secret⁻¹]) (hX : spec.inputGuard (instanceOf kp)) :
    -- `Pr_{y uniform} [verify (newWithNonces y) = Err] ≤ 1/ℓ`.
    uniformNonces 1 {y | ∃ proof t₁, newWithNonces kp t y = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof kp.public t = ok (.Err e, t₂)} ≤
      1 / (ell : ℝ≥0∞) := by
  -- A rejected proof fails `spec.verify` (`verify_eq_verify`), which happens with probability
  -- `≤ 1/ℓ` (`spec.completeness_prob`).
  refine le_trans (MeasureTheory.measure_mono ?_) (spec.completeness_prob t _ _ h hX)
  rintro y ⟨proof, t₁, hn, e, t₂, hv⟩ hok
  -- The proof decompresses, so `spec.verify` would make the sdk return `Ok`, not `Err`.
  refine (verify_eq_verify proof kp.public t).not.mp (by simp [hv]) ?_
  simp only [newWithNonces, ok.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, -⟩ := hn
  exact ⟨_, decompress_compress _, by convert hok using 2 <;> (ext i; fin_cases i; rfl)⟩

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
info: 'ZkSdk.PubkeyValidity.new_verify_fails' depends on axioms:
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
#print axioms ZkSdk.PubkeyValidity.new_verify_fails

/--
info: 'ZkSdk.PubkeyValidity.new_verify_prob' depends on axioms:
 [propext,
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
#print axioms ZkSdk.PubkeyValidity.new_verify_prob
