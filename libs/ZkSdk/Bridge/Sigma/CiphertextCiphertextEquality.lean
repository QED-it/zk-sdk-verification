/-
`Bridge/Sigma/CiphertextCiphertextEquality.lean` - the extracted ciphertext-ciphertext equality
proof against `Spec/Sigma/CiphertextCiphertextEquality.lean`. Per proof, built by the lakefile
glob, not imported from `libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `CiphertextCiphertextEqualityProof::verify` is equivalent to the
spec's `verify`. The Rust proof holds `Y_0`, `Y_1`, `Y_2`, `Y_3` as compressed bytes and rejects
any that do not decompress; the spec's proof holds the decompressed points.

`new_eq_prove`: the Rust `CiphertextCiphertextEqualityProof::new` is the spec's `prove`,
on the three nonces of `random_nonces` (opaque randomness, `sigma-nonces.patch`).
`new_eq_newWithNonces`: `new` draws the nonces (`random_nonces`), then runs `newWithNonces` on
them; `newDist` is `new` with a uniform draw (`uniformNonces`, assumed of `random_nonces`).

A2.2 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness holds with high probability only: the sdk accepts the proof of `new` if its nonces
  pass the commitment guard (`new_verify_of_commitmentGuard`), and rejects it with `Err` for some
  nonces (`new_verify_err`), at most `4·ℓ²` of the `ℓ³` (`newWithNonces_verify_whp`). The failure
  probability is `≤ 4/ℓ` for uniform nonces (`new_verify_prob`).
-/
import ZkSdk.Bridge.Sigma.Common
import ZkSdk.Spec.Sigma.CiphertextCiphertextEquality

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge.CiphertextCiphertextEquality

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.ciphertext_ciphertext_equality (CiphertextCiphertextEqualityProof)
export sigma_proofs.ciphertext_ciphertext_equality.CiphertextCiphertextEqualityProof
  (verify new hash_context_into_transcript)
export encryption.elgamal (ElGamalCiphertext ElGamalKeypair)
export sigma_proofs (random_nonces)
end rust_extraction

namespace spec
export ZkSdk.CiphertextCiphertextEquality (protocol IsCiphertextCiphertextEqual context prove
  inputGuard commitmentGuard verify completeness_of_commitmentGuard completeness_whp)
end spec

/-! ### Context -/

open ZkSdk.Bridge.Encode in
/-- `hash_context_into_transcript` is the spec's context absorption: `P₁`, `P₂`, then `C₁ ‖ D₁`,
    then `C₂ ‖ D₂`. -/
@[simp] theorem hash_context_eq (P₁ P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext)
    (t : State) :
    rust_extraction.hash_context_into_transcript P₁ P₂ ct₁ ct₂ t =
      ok (absorbContext spec.context
        ![P₁, ct₁.commitment, ct₁.handle, P₂, ct₂.commitment, ct₂.handle] t) := by
  simp [rust_extraction.hash_context_into_transcript, absorbContext, spec.context]

/-! ### The batched check -/

/-- The spec's batched check is the sdk's fourteen-term `vartime_multiscalar_mul`. -/
theorem batch_eq (P₁ C₁ D₁ P₂ C₂ D₂ : Point) (Y : PointVec 4) (c w z_s z_x z_r : Scalar) :
    batch w (spec.protocol.lhs ![P₁, C₁, D₁, P₂, C₂, D₂] ![z_s, z_x, z_r] -
        (c • spec.protocol.rhs ![P₁, C₁, D₁, P₂, C₂, D₂] + Y)) =
      msm [z_s, -c, -1, w * z_x, w * z_s, -w * c, -w, w * w * z_x, w * w * z_r, -(w * w) * c,
        -(w * w), w * (w * w) * z_r, -(w * (w * w)) * c, -(w * (w * w))]
        [P₁, H, Y 0, G, D₁, C₁, Y 1, G, H, C₂, Y 2, P₂, D₂, Y 3] := by
  simp [batch, Fin.sum_univ_four, msm, spec.protocol, Matrix.vecHead, Matrix.vecTail]
  module

end ZkSdk.Bridge.CiphertextCiphertextEquality

open ZkSdk.Bridge.CiphertextCiphertextEquality

/-! ### A2.2 -/

-- Unfold the model (`Bridge/Sigma/Common.lean`), and this proof's error conversions and
-- domain separator.
open ZkSdk.Bridge.Unfold
attribute [local simp]
  sigma_proofs.errors.EqualityProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from
  sigma_proofs.errors.EqualityProofVerificationError.Insts.CoreConvertFromTranscriptError.from
  ciphertextCiphertextEqualitySep
-- Keep `challenge_scalar`'s pair explicit (`Model/TranscriptProtocol.lean`).
attribute [-simp] Prod.mk.eta

/-- A2.2, correctness: the Rust verifier accepts exactly when the commitments decompress and the
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.CiphertextCiphertextEquality.verify_eq_verify
    (proof : rust_extraction.CiphertextCiphertextEqualityProof)
    (P₁ P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext) (t : State) :
    (∃ t', rust_extraction.verify proof P₁ P₂ ct₁ ct₂ t = ok (.Ok (), t')) ↔
      ∃ Y_0 Y_1 Y_2 Y_3, decompress proof.Y_0 = some Y_0 ∧ decompress proof.Y_1 = some Y_1 ∧
        decompress proof.Y_2 = some Y_2 ∧ decompress proof.Y_3 = some Y_3 ∧
        spec.verify t ![P₁, ct₁.commitment, ct₁.handle, P₂, ct₂.commitment, ct₂.handle]
          ⟨![Y_0, Y_1, Y_2, Y_3], ![proof.z_s, proof.z_x, proof.z_r]⟩ := by
  obtain ⟨c0, c1, c2, c3, zs, zx, zr⟩ := proof
  unfold rust_extraction.verify
  simp only [spec.verify, spec.inputGuard, spec.commitmentGuard, Protocol.verify, batch_eq,
    and_assoc]
  -- Reject an identity input: the guard fails both sides.
  by_cases hX : P₁ = 0 ∨ P₂ = 0 ∨ ct₁.commitment = 0 ∨ ct₁.handle = 0
  · rcases hX with h | h | h | h <;> simp [h]
  simp only [not_or] at hX
  -- Reject identity bytes for `Y_0`, `Y_1`, `Y_2`, `Y_3` in turn: both sides fail.
  by_cases h0 : c0 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  by_cases h1 : c1 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  by_cases h2 : c2 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  by_cases h3 : c3 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  -- A commitment that does not decompress fails both sides; else all are encodings, and both
  -- sides run the transcript and compute the same `msm`.
  obtain hd0 | ⟨Y0, rfl⟩ := Bridge.decompress_cases c0 <;>
    obtain hd1 | ⟨Y1, rfl⟩ := Bridge.decompress_cases c1 <;>
    obtain hd2 | ⟨Y2, rfl⟩ := Bridge.decompress_cases c2 <;>
    obtain hd3 | ⟨Y3, rfl⟩ := Bridge.decompress_cases c3 <;>
    simp [*, decompress_compress, spec.protocol]
  split_ifs <;> simp_all [isIdentity_compress]

/-- A2.2, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.CiphertextCiphertextEquality.verify_total
    (proof : rust_extraction.CiphertextCiphertextEqualityProof)
    (P₁ P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext) (t : State) :
    ∃ r t', rust_extraction.verify proof P₁ P₂ ct₁ ct₂ t = ok (r, t') := by
  obtain ⟨c0, c1, c2, c3, zs, zx, zr⟩ := proof
  unfold rust_extraction.verify
  -- Return `Err` on an identity input.
  by_cases hX : P₁ = 0 ∨ P₂ = 0 ∨ ct₁.commitment = 0 ∨ ct₁.handle = 0
  · rcases hX with h | h | h | h <;> simp [h]
  simp only [not_or] at hX
  -- Return `Err` on identity commitment bytes, in turn: A2.1's one `simp`, then
  -- `cases ... <;> split_ifs`, times out on four commitments.
  by_cases h0 : c0 = compressedZero
  · simp [*]
  by_cases h1 : c1 = compressedZero
  · simp [*]
  by_cases h2 : c2 = compressedZero
  · simp [*]
  by_cases h3 : c3 = compressedZero
  · simp [*]
  simp [*]
  -- Return `Err` on a commitment that does not decompress.
  cases decompress c0 <;> cases decompress c1 <;> cases decompress c2 <;> cases decompress c3 <;>
    simp
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.2, refinement: `CiphertextCiphertextEqualityProof::new` is the spec's honest proof
    `spec.prove`, compressed, on the nonces `y` drawn by `random_nonces`. -/
theorem ZkSdk.CiphertextCiphertextEquality.new_eq_prove (kp : rust_extraction.ElGamalKeypair)
    (P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext) (r : Scalar) (amount : Std.U64)
    (t : State) :
    rust_extraction.new kp P₂ ct₁ ct₂ r amount t =
      (do let y ← rust_extraction.random_nonces 3#usize
          let X := ![kp.public, ct₁.commitment, ct₁.handle, P₂, ct₂.commitment, ct₂.handle]
          let π := spec.prove t X ![kp.secret, ofNat amount.val, r]
            ![y.val[0]!, y.val[1]!, y.val[2]!]
          ok (⟨compress (π.Y 0), compress (π.Y 1), compress (π.Y 2), compress (π.Y 3), π.z 0,
            π.z 1, π.z 2⟩,
            (spec.protocol.challengeCAndW (absorbContext spec.context X t) π.Y π.z).2.2)) := by
  unfold rust_extraction.new
  -- Unfold both provers, reading the three nonces out of the drawn array.
  simp [Array.index_usize, msm, spec.prove, spec.protocol]

/-- A2.2, completeness under the commitment guard on the Rust: for an honest input passing the
    input guard, if the nonces `random_nonces` draws pass the commitment guard, the sdk accepts
    the proof of `new`. -/
theorem ZkSdk.CiphertextCiphertextEquality.new_verify_of_commitmentGuard
    (kp : rust_extraction.ElGamalKeypair) (P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext)
    (r : Scalar) (amount : Std.U64) (t : State) (y : Array Scalar 3#usize)
    -- Define the instance `X = [P₁, C₁, D₁, P₂, C₂, D₂]` and the witness `s = [s, x, r]`.
    (X : PointVec 6) (s : ScalarVec 3)
    (hX_def : X = ![kp.public, ct₁.commitment, ct₁.handle, P₂, ct₂.commitment, ct₂.handle])
    (hs_def : s = ![kp.secret, ofNat amount.val, r])
    -- The witness satisfies the constraints: `s` is the key of `P₁`, `(C₁, D₁)` decrypts to
    -- `amount·G` under `s` and `(C₂, D₂)` encrypts `amount` under `P₂` with randomness `r`.
    (h : spec.IsCiphertextCiphertextEqual X s)
    -- The input and commitment guards.
    (hX : spec.inputGuard X)
    (hY : spec.commitmentGuard (spec.prove t X s ![y.val[0]!, y.val[1]!, y.val[2]!]))
    -- The nonces `random_nonces` draws.
    (hrand : rust_extraction.random_nonces 3#usize = ok y) :
    ∃ proof t₁, rust_extraction.new kp P₂ ct₁ ct₂ r amount t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof kp.public P₂ ct₁ ct₂ t = ok (.Ok (), t₂) := by
  subst hX_def hs_def
  simp only [new_eq_prove, hrand, bind_ok]
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify ..).mpr ⟨_, _, _, _, decompress_compress _,
    decompress_compress _, decompress_compress _, decompress_compress _, ?_⟩⟩
  convert spec.completeness_of_commitmentGuard t _ _ _ h hX hY using 2 <;>
    (ext i; fin_cases i <;> rfl)

/-- A2.2, completeness on the Rust is not perfect: even for an honest input, if `random_nonces`
    draws `y = 0`, the sdk rejects the proof of `new` with `Err`. -/
theorem ZkSdk.CiphertextCiphertextEquality.new_verify_err
    (kp : rust_extraction.ElGamalKeypair) (P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext)
    (r : Scalar) (amount : Std.U64) (t : State)
    -- Define the instance `X = [P₁, C₁, D₁, P₂, C₂, D₂]` and the witness `s = [s, x, r]`.
    (X : PointVec 6) (s : ScalarVec 3)
    (hX_def : X = ![kp.public, ct₁.commitment, ct₁.handle, P₂, ct₂.commitment, ct₂.handle])
    (hs_def : s = ![kp.secret, ofNat amount.val, r])
    -- The witness satisfies the constraints, and the input guard holds (unused in the proof).
    (_h : spec.IsCiphertextCiphertextEqual X s) (_hX : spec.inputGuard X)
    -- `random_nonces` draws `y = 0`.
    (hrand : rust_extraction.random_nonces 3#usize = ok (Array.make 3#usize [0, 0, 0])) :
    ∃ proof t₁, rust_extraction.new kp P₂ ct₁ ct₂ r amount t = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof kp.public P₂ ct₁ ct₂ t = ok (.Err e, t₂) := by
  subst hX_def hs_def
  simp only [new_eq_prove, hrand, bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The verifier returns a result: `Err`, or `Ok`, which the commitment guard rules out.
  obtain ⟨res, t₂, hv⟩ := verify_total ..
  cases res with
  | Err e => exact ⟨e, t₂, hv⟩
  | Ok _ =>
    -- `Ok` gives `spec.verify`, whose commitment guard needs `Y_0 = y_s·P₁ ≠ 0`; but `y_s = 0`.
    obtain ⟨_, _, _, _, h0, -, -, -, hv'⟩ := (verify_eq_verify ..).mp ⟨t₂, hv⟩
    rw [decompress_compress, Option.some_inj] at h0
    subst h0
    exfalso
    exact hv'.2.1.1 (by simp [spec.prove, Protocol.prove, spec.protocol])

/-- The spec's honest proof on the nonces `y`, compressed: `CiphertextCiphertextEqualityProof::new`
    after its nonce draw (`new_eq_newWithNonces`). -/
noncomputable def ZkSdk.CiphertextCiphertextEquality.newWithNonces
    (kp : rust_extraction.ElGamalKeypair) (P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext)
    (r : Scalar) (amount : Std.U64) (t : State) (y : ScalarVec 3) :
    Result (rust_extraction.CiphertextCiphertextEqualityProof × State) :=
  let X := ![kp.public, ct₁.commitment, ct₁.handle, P₂, ct₂.commitment, ct₂.handle]
  let s := ![kp.secret, ofNat amount.val, r]
  let π := spec.prove t X s y
  ok (⟨compress (π.Y 0), compress (π.Y 1), compress (π.Y 2), compress (π.Y 3), π.z 0, π.z 1,
    π.z 2⟩, (spec.protocol.challengeCAndW (absorbContext spec.context X t) π.Y π.z).2.2)

/-- A2.2, refinement: `CiphertextCiphertextEqualityProof::new` draws the nonces `y` with
    `random_nonces`, then runs `newWithNonces y`. -/
theorem ZkSdk.CiphertextCiphertextEquality.new_eq_newWithNonces
    (kp : rust_extraction.ElGamalKeypair) (P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext)
    (r : Scalar) (amount : Std.U64) (t : State) :
    rust_extraction.new kp P₂ ct₁ ct₂ r amount t =
      (do let y ← rust_extraction.random_nonces 3#usize
          newWithNonces kp P₂ ct₁ ct₂ r amount t ![y.val[0]!, y.val[1]!, y.val[2]!]) :=
  new_eq_prove kp P₂ ct₁ ct₂ r amount t

open Classical in
/-- A2.2, completeness with high probability on the Rust: for an honest input passing the input
    guard, the sdk rejects the proof of `newWithNonces y` with `Err` for at most `4·ℓ²` of the
    `ℓ³` nonces `y` (`new_verify_prob`: a probability `≤ 4/ℓ` for uniform nonces). -/
theorem ZkSdk.CiphertextCiphertextEquality.newWithNonces_verify_whp
    (kp : rust_extraction.ElGamalKeypair) (P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext)
    (r : Scalar) (amount : Std.U64) (t : State)
    -- Define the instance `X = [P₁, C₁, D₁, P₂, C₂, D₂]` and the witness `s = [s, x, r]`.
    (X : PointVec 6) (s : ScalarVec 3)
    (hX_def : X = ![kp.public, ct₁.commitment, ct₁.handle, P₂, ct₂.commitment, ct₂.handle])
    (hs_def : s = ![kp.secret, ofNat amount.val, r])
    -- The witness satisfies the constraints, and the input guard holds.
    (h : spec.IsCiphertextCiphertextEqual X s) (hX : spec.inputGuard X) :
    (Finset.univ.filter fun y : ScalarVec 3 =>
      ∃ proof t₁, newWithNonces kp P₂ ct₁ ct₂ r amount t y = ok (proof, t₁) ∧
        ∃ e t₂, rust_extraction.verify proof kp.public P₂ ct₁ ct₂ t = ok (.Err e, t₂)).card ≤
      4 * ell ^ 2 := by
  -- A rejected proof fails `spec.verify` (`verify_eq_verify`), which happens for at most `4·ℓ²`
  -- nonces (`spec.completeness_whp`).
  refine le_trans (card_filter_le_of_imp _ (fun y => ¬ spec.verify t X (spec.prove t X s y))
    ?_) (spec.completeness_whp t X s h hX)
  subst hX_def hs_def
  rintro y ⟨proof, t₁, hn, e, t₂, hv⟩ hok
  simp only [newWithNonces, ok.injEq, Prod.mk.injEq] at hn
  obtain ⟨hp, -⟩ := hn
  -- The proof decompresses, so `spec.verify` would make the sdk return `Ok`, not `Err`.
  refine absurd ((verify_eq_verify proof kp.public P₂ ct₁ ct₂ t).mpr ?_) ?_
  · subst hp
    exact ⟨_, _, _, _, decompress_compress _, decompress_compress _, decompress_compress _,
      decompress_compress _, by convert hok using 2 <;> (ext i; fin_cases i <;> rfl)⟩
  · simp [hv]

/-- `CiphertextCiphertextEqualityProof::new` as a distribution: `random_nonces` draws the nonces
    `y` uniformly (`uniformNonces`, an assumption: trusted base), then `newWithNonces` runs on
    them. -/
noncomputable def ZkSdk.CiphertextCiphertextEquality.newDist
    (kp : rust_extraction.ElGamalKeypair) (P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext)
    (r : Scalar) (amount : Std.U64) (t : State) :
    MeasureTheory.Measure (Result (rust_extraction.CiphertextCiphertextEqualityProof × State)) :=
  (uniformNonces 3).map (newWithNonces kp P₂ ct₁ ct₂ r amount t)

/-- `newDist` is a probability distribution: the bound of `new_verify_prob` is not vacuous. -/
instance ZkSdk.CiphertextCiphertextEquality.newDist_isProbabilityMeasure
    (kp : rust_extraction.ElGamalKeypair) (P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext)
    (r : Scalar) (amount : Std.U64) (t : State) :
    MeasureTheory.IsProbabilityMeasure (newDist kp P₂ ct₁ ct₂ r amount t) := by
  unfold newDist
  infer_instance

open scoped ENNReal in
/-- A2.2, completeness with high probability on the Rust: for an honest input passing the input
    guard, the sdk rejects the proof of `new` with `Err` with probability `≤ 4/ℓ`, if
    `random_nonces` draws uniformly (`newDist`; assumed, trusted base). -/
theorem ZkSdk.CiphertextCiphertextEquality.new_verify_prob
    (kp : rust_extraction.ElGamalKeypair) (P₂ : Point) (ct₁ ct₂ : rust_extraction.ElGamalCiphertext)
    (r : Scalar) (amount : Std.U64) (t : State)
    -- Define the instance `X = [P₁, C₁, D₁, P₂, C₂, D₂]` and the witness `s = [s, x, r]`.
    (X : PointVec 6) (s : ScalarVec 3)
    (hX_def : X = ![kp.public, ct₁.commitment, ct₁.handle, P₂, ct₂.commitment, ct₂.handle])
    (hs_def : s = ![kp.secret, ofNat amount.val, r])
    -- The witness satisfies the constraints, and the input guard holds.
    (h : spec.IsCiphertextCiphertextEqual X s) (hX : spec.inputGuard X) :
    -- `Pr_{y uniform} [verify (newWithNonces y) = Err] ≤ 4/ℓ`.
    newDist kp P₂ ct₁ ct₂ r amount t {res | ∃ proof t₁, res = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof kp.public P₂ ct₁ ct₂ t = ok (.Err e, t₂)} ≤
      4 / (ell : ℝ≥0∞) := by
  -- The probability is the share of rejected nonces among the `ℓ³`.
  rw [newDist, uniformNonces, ZkSdk.Bridge.map_uniform_apply]
  -- At most `4·ℓ²` of them are rejected (`newWithNonces_verify_whp`), and `4·ℓ²/ℓ³ = 4/ℓ`.
  have hℓ : (ell : ℝ≥0∞) ^ 2 ≠ 0 := by simp [ell_prime.ne_zero]
  calc _ ≤ ((4 * ell ^ 2 : ℕ) : ℝ≥0∞) / ((ell ^ 3 : ℕ) : ℝ≥0∞) := by
        rw [show Fintype.card (ScalarVec 3) = ell ^ 3 by simp [ZMod.card]]
        gcongr
        exact_mod_cast newWithNonces_verify_whp kp P₂ ct₁ ct₂ r amount t X s hX_def hs_def h hX
    _ = 4 / (ell : ℝ≥0∞) := by
        push_cast
        rw [show (ell : ℝ≥0∞) ^ 3 = ell * ell ^ 2 by ring,
          ENNReal.mul_div_mul_right _ _ hℓ (by simp)]

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.CiphertextCiphertextEquality.verify_eq_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCiphertextEquality.verify_eq_verify

/--
info: 'ZkSdk.CiphertextCiphertextEquality.verify_total' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCiphertextEquality.verify_total

/--
info: 'ZkSdk.CiphertextCiphertextEquality.new_eq_prove' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCiphertextEquality.new_eq_prove

/--
info: 'ZkSdk.CiphertextCiphertextEquality.new_verify_of_commitmentGuard' depends on axioms:
 [propext,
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
#print axioms ZkSdk.CiphertextCiphertextEquality.new_verify_of_commitmentGuard

/--
info: 'ZkSdk.CiphertextCiphertextEquality.new_verify_err' depends on axioms:
 [propext,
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
#print axioms ZkSdk.CiphertextCiphertextEquality.new_verify_err

/--
info: 'ZkSdk.CiphertextCiphertextEquality.new_eq_newWithNonces' depends on axioms:
 [propext,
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
#print axioms ZkSdk.CiphertextCiphertextEquality.new_eq_newWithNonces

/--
info: 'ZkSdk.CiphertextCiphertextEquality.newWithNonces_verify_whp' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 G,
 G_ne_zero,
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
#print axioms ZkSdk.CiphertextCiphertextEquality.newWithNonces_verify_whp

/--
info: 'ZkSdk.CiphertextCiphertextEquality.new_verify_prob' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound,
 G,
 G_ne_zero,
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
#print axioms ZkSdk.CiphertextCiphertextEquality.new_verify_prob

/--
info: 'ZkSdk.CiphertextCiphertextEquality.newDist_isProbabilityMeasure' depends on axioms:
 [propext,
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
#print axioms ZkSdk.CiphertextCiphertextEquality.newDist_isProbabilityMeasure
