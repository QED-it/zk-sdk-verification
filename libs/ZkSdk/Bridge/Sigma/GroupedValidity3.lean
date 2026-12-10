/-
`Bridge/Sigma/GroupedValidity3.lean` - the extracted grouped ciphertext validity proof with three
handles against `Spec/Sigma/GroupedValidity3.lean`. Per proof, built by the lakefile glob, not
imported from `libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `GroupedCiphertext3HandlesValidityProof::verify` is equivalent to
the spec's `verify`. The Rust proof holds `Y_0`, `Y_1`, `Y_2`, `Y_3` as compressed bytes and
rejects any that do not decompress; the spec's proof holds the decompressed points.

`new_eq_prove`: the Rust `GroupedCiphertext3HandlesValidityProof::new` is the spec's
`prove`, on the two nonces of `random_nonces` (opaque randomness, `sigma-nonces.patch`): `new`
draws them, then runs `newWithNonces`.

A2.5 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- the challenges are bound to the grouped ciphertext the verifier is given, the scope's
  `grouped_elgamal` obligation (`hash_context_eq`, via `grouped_ciphertext_to_bytes`);
- completeness holds with high probability only: the sdk accepts the proof of `new` if its nonces
  pass the commitment guard (`new_verify_of_commitmentGuard`), and rejects it with `Err` for some
  nonces (`new_verify_fails`), with probability `≤ 2/ℓ` for uniform nonces (`new_verify_prob`).
-/
import ZkSdk.Bridge.Sigma.Common
import ZkSdk.Spec.Sigma.GroupedValidity3

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge.GroupedValidity3

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.grouped_ciphertext_validity.handles_3 (GroupedCiphertext3HandlesValidityProof)
export sigma_proofs.grouped_ciphertext_validity.handles_3.GroupedCiphertext3HandlesValidityProof
  (verify verify_direct new new_direct hash_context_into_transcript)
export encryption.grouped_elgamal (GroupedElGamalCiphertext)
export sigma_proofs (random_nonces)
end rust_extraction

namespace spec
export ZkSdk.GroupedValidity3 (protocol IsValidGroupedCiphertext3 context prove inputGuard
  commitmentGuard verify completeness_iff completeness_prob)
end spec

/-! ### Context -/

open ZkSdk.Bridge.Encode in
/-- `hash_context_into_transcript` is the spec's context absorption: `P₁`, `P₂`, `P₃`, then
    `C ‖ D₁ ‖ D₂ ‖ D₃`. -/
@[simp] theorem hash_context_eq (P₁ P₂ P₃ : Point)
    (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (t : State) :
    rust_extraction.hash_context_into_transcript P₁ P₂ P₃ ct t =
      ok (absorbContext spec.context ![P₁, P₂, P₃, ct.commitment, ct.handles.val[0]!,
        ct.handles.val[1]!, ct.handles.val[2]!] t) := by
  obtain ⟨D₁, D₂, D₃, hD⟩ := List.length_eq_three.mp (by simp : ct.handles.val.length = 3)
  simp [rust_extraction.hash_context_into_transcript,
    grouped_ciphertext_to_bytes ct (by scalar_tac), absorbContext, spec.context, hD]

/-! ### The batched check -/

/-- The spec's batched check is the sdk's thirteen-term `vartime_multiscalar_mul`. -/
theorem batch_eq (P₁ P₂ P₃ C D₁ D₂ D₃ : Point) (Y : PointVec 4) (c w z_r z_x : Scalar) :
    batch w (spec.protocol.lhs ![P₁, P₂, P₃, C, D₁, D₂, D₃] ![z_r, z_x] -
        (c • spec.protocol.rhs ![P₁, P₂, P₃, C, D₁, D₂, D₃] + Y)) =
      msm [z_r, z_x, -c, -1, w * z_r, -w * c, -w, w * w * z_r, -(w * w) * c, -(w * w),
          w * (w * w) * z_r, -(w * (w * w)) * c, -(w * (w * w))]
        [H, G, C, Y 0, P₁, D₁, Y 1, P₂, D₂, Y 2, P₃, D₃, Y 3] := by
  simp [batch, Fin.sum_univ_four, msm, spec.protocol, Matrix.vecHead, Matrix.vecTail]
  module

/-! ### Instance -/

/-- The spec's instance `X = [P₁, P₂, P₃, C, D₁, D₂, D₃]` from `new`'s arguments. -/
noncomputable def instanceOf (P₁ P₂ P₃ : Point)
    (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) : PointVec 7 :=
  ![P₁, P₂, P₃, ct.commitment, ct.handles.val[0]!, ct.handles.val[1]!,
    ct.handles.val[2]!]

end ZkSdk.Bridge.GroupedValidity3

open ZkSdk.Bridge.GroupedValidity3

-- Unfold the model (`Bridge/Sigma/Common.lean`), with the validity proofs' error conversions,
-- domain separator and handle reads.
open ZkSdk.Bridge.Unfold ZkSdk.Bridge.Validity
-- Keep `challenge_scalar`'s pair explicit (`Model/TranscriptProtocol.lean`).
attribute [-simp] Prod.mk.eta

/-! ### The direct verifier

`verify_direct_eq` and `verify_direct_total` are separate from `verify_eq_verify` and
`verify_total`, as A2.6's verifier also runs `verify_direct`, on `lo + t·hi`
(`Bridge/Sigma/BatchedGroupedValidity3.lean`). -/

/-- `verify_direct`, on a transcript that has absorbed the instance, accepts exactly when the
    commitments decompress, and pass `spec.commitmentGuard` and `spec.protocol.verify`. -/
theorem ZkSdk.Bridge.GroupedValidity3.verify_direct_eq
    (proof : rust_extraction.GroupedCiphertext3HandlesValidityProof)
    (P₁ P₂ P₃ : Point) (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (t : State) :
    (∃ t', rust_extraction.verify_direct proof P₁ P₂ P₃ ct t = ok (.Ok (), t')) ↔
      ∃ Y_0 Y_1 Y_2 Y_3, decompress proof.Y_0 = some Y_0 ∧ decompress proof.Y_1 = some Y_1 ∧
        decompress proof.Y_2 = some Y_2 ∧ decompress proof.Y_3 = some Y_3 ∧
        let π : Proof 2 4 := ⟨![Y_0, Y_1, Y_2, Y_3], ![proof.z_r, proof.z_x]⟩
        spec.commitmentGuard π ∧ spec.protocol.verify t ![P₁, P₂, P₃, ct.commitment,
          ct.handles.val[0]!, ct.handles.val[1]!, ct.handles.val[2]!] π := by
  obtain ⟨c0, c1, c2, c3, zr, zx⟩ := proof
  obtain ⟨D₁, D₂, D₃, hD⟩ := List.length_eq_three.mp (by simp : ct.handles.val.length = 3)
  unfold rust_extraction.verify_direct
  simp only [spec.commitmentGuard, Protocol.verify, batch_eq]
  -- Reject identity bytes for `Y_0`, `Y_1`, `Y_2` in turn: both sides fail.
  by_cases h0 : c0 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  by_cases h1 : c1 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  by_cases h2 : c2 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  -- A commitment that does not decompress fails both sides; else all are encodings, and both
  -- sides run the transcript and compute the same `msm`.
  obtain hd0 | ⟨Y0, rfl⟩ := Bridge.decompress_cases c0 <;>
    obtain hd1 | ⟨Y1, rfl⟩ := Bridge.decompress_cases c1 <;>
    obtain hd2 | ⟨Y2, rfl⟩ := Bridge.decompress_cases c2 <;>
    obtain hd3 | ⟨Y3, rfl⟩ := Bridge.decompress_cases c3 <;>
    simp [*, decompress_compress, spec.protocol]
  split_ifs <;> simp_all [isIdentity_compress]

/-- `verify_direct` never panics. -/
theorem ZkSdk.Bridge.GroupedValidity3.verify_direct_total
    (proof : rust_extraction.GroupedCiphertext3HandlesValidityProof)
    (P₁ P₂ P₃ : Point) (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (t : State) :
    ∃ r t', rust_extraction.verify_direct proof P₁ P₂ P₃ ct t = ok (r, t') := by
  obtain ⟨c0, c1, c2, c3, zr, zx⟩ := proof
  obtain ⟨D₁, D₂, D₃, hD⟩ := List.length_eq_three.mp (by simp : ct.handles.val.length = 3)
  unfold rust_extraction.verify_direct
  -- Return `Err` on identity commitment bytes, in turn: the form of A2.4's
  -- `verify_direct_total`, one `simp` then `cases ... <;> split_ifs`, times out on four
  -- commitments.
  by_cases h0 : c0 = compressedZero
  · simp [*]
  by_cases h1 : c1 = compressedZero
  · simp [*]
  by_cases h2 : c2 = compressedZero
  · simp [*]
  simp [*]
  -- Return `Err` on a commitment that does not decompress.
  cases decompress c0 <;> cases decompress c1 <;> cases decompress c2 <;> cases decompress c3 <;>
    simp
  -- The batched check passes or fails.
  split_ifs <;> simp

/-! ### A2.5 -/

/-- A2.5, correctness: the Rust verifier accepts exactly when the commitments decompress and the
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.GroupedValidity3.verify_eq_verify
    (proof : rust_extraction.GroupedCiphertext3HandlesValidityProof)
    (P₁ P₂ P₃ : Point) (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (t : State) :
    (∃ t', rust_extraction.verify proof P₁ P₂ P₃ ct t = ok (.Ok (), t')) ↔
      ∃ Y_0 Y_1 Y_2 Y_3, decompress proof.Y_0 = some Y_0 ∧ decompress proof.Y_1 = some Y_1 ∧
        decompress proof.Y_2 = some Y_2 ∧ decompress proof.Y_3 = some Y_3 ∧
        spec.verify t ![P₁, P₂, P₃, ct.commitment, ct.handles.val[0]!, ct.handles.val[1]!,
          ct.handles.val[2]!] ⟨![Y_0, Y_1, Y_2, Y_3], ![proof.z_r, proof.z_x]⟩ := by
  unfold rust_extraction.verify
  -- Reject an identity input, else absorb the instance and run the direct verifier.
  simp [spec.verify, spec.inputGuard]
  split_ifs <;> simp_all [verify_direct_eq]

/-- A2.5, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.GroupedValidity3.verify_total
    (proof : rust_extraction.GroupedCiphertext3HandlesValidityProof)
    (P₁ P₂ P₃ : Point) (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (t : State) :
    ∃ r t', rust_extraction.verify proof P₁ P₂ P₃ ct t = ok (r, t') := by
  unfold rust_extraction.verify
  -- Return `Err` on an identity input, else run the direct verifier, which never panics.
  simp
  split_ifs <;> simp [verify_direct_total]

/-- The spec's honest proof on the nonces `y`, compressed:
    `GroupedCiphertext3HandlesValidityProof::new` after its nonce draw (`new_eq_prove`). -/
noncomputable def ZkSdk.GroupedValidity3.newWithNonces (P₁ P₂ P₃ : Point)
    (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (x r : Scalar) (t : State)
    (y : ScalarVec 2) : Result (rust_extraction.GroupedCiphertext3HandlesValidityProof × State) :=
  let X := instanceOf P₁ P₂ P₃ ct
  let π := spec.prove t X ![r, x] y
  ok (⟨compress (π.Y 0), compress (π.Y 1), compress (π.Y 2), compress (π.Y 3), π.z 0,
    π.z 1⟩, (spec.protocol.challengeCAndW (absorbContext spec.context X t) π.Y π.z).2.2)

/-- A2.5, refinement: `GroupedCiphertext3HandlesValidityProof::new` is the spec's honest proof
    `spec.prove`, compressed, on the nonces `y` drawn by `random_nonces` (`newWithNonces y`). -/
theorem ZkSdk.GroupedValidity3.new_eq_prove {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ P₃ : Point)
    (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (amount : T) (x r : Scalar)
    -- The amount as a scalar.
    (hx : into.into amount = ok x) (t : State) :
    rust_extraction.new into P₁ P₂ P₃ ct amount r t =
      (do let y ← rust_extraction.random_nonces 2#usize
          newWithNonces P₁ P₂ P₃ ct x r t ![y.val[0]!, y.val[1]!]) := by
  obtain ⟨D₁, D₂, D₃, hD⟩ := List.length_eq_three.mp (by simp : ct.handles.val.length = 3)
  unfold rust_extraction.new rust_extraction.new_direct
  -- Unfold both provers, reading the two nonces out of the drawn array.
  simp [hD, hx, Array.index_usize, msm, newWithNonces, instanceOf, spec.prove, spec.protocol]

/-- A2.5, completeness under the commitment guard on the Rust: for an honest input passing the
    input guard, if the nonces `random_nonces` draws pass the commitment guard, the sdk accepts
    the proof of `new`. -/
theorem ZkSdk.GroupedValidity3.new_verify_of_commitmentGuard {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ P₃ : Point)
    (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (amount : T) (x r : Scalar) (t : State)
    (y : Array Scalar 2#usize)
    -- The amount as a scalar.
    (hx : into.into amount = ok x)
    -- The witness satisfies the constraints: `(C, Dᵢ)` encrypts `x` under `Pᵢ` with randomness `r`.
    (h : spec.IsValidGroupedCiphertext3 (instanceOf P₁ P₂ P₃ ct) ![r, x])
    -- The input and commitment guards.
    (hX : spec.inputGuard (instanceOf P₁ P₂ P₃ ct))
    (hY : spec.commitmentGuard (spec.prove t (instanceOf P₁ P₂ P₃ ct) ![r, x]
      ![y.val[0]!, y.val[1]!]))
    -- The nonces `random_nonces` draws.
    (hrand : rust_extraction.random_nonces 2#usize = ok y) :
    ∃ proof t₁, rust_extraction.new into P₁ P₂ P₃ ct amount r t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof P₁ P₂ P₃ ct t = ok (.Ok (), t₂) := by
  simp only [new_eq_prove (hx := hx), hrand, bind_ok]
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify ..).mpr ⟨_, _, _, _, decompress_compress _,
    decompress_compress _, decompress_compress _, decompress_compress _, ?_⟩⟩
  convert (spec.completeness_iff t _ _ _ h hX).mpr hY using 2 <;> (ext i; fin_cases i <;> rfl)

/-- A2.5, completeness on the Rust is not perfect: for every input, honest ones included, if
    `random_nonces` draws `y = 0`, the sdk rejects the proof of `new` with `Err`. -/
theorem ZkSdk.GroupedValidity3.new_verify_fails {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ P₃ : Point)
    (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (amount : T) (x r : Scalar) (t : State)
    -- The amount as a scalar.
    (hx : into.into amount = ok x)
    -- `random_nonces` draws `y = 0`.
    (hrand : rust_extraction.random_nonces 2#usize = ok (Array.make 2#usize [0, 0])) :
    ∃ proof t₁, rust_extraction.new into P₁ P₂ P₃ ct amount r t = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof P₁ P₂ P₃ ct t = ok (.Err e, t₂) := by
  simp only [new_eq_prove (hx := hx), hrand, bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The verifier returns a result: `Err`, or `Ok`, which the commitment guard rules out.
  obtain ⟨res, t₂, hv⟩ := verify_total ..
  cases res with
  | Err e => exact ⟨e, t₂, hv⟩
  | Ok _ =>
    -- `Ok` gives `spec.verify`, whose guard needs `Y_0 = y_r·H + y_x·G ≠ 0`; but `y = 0`.
    obtain ⟨_, _, _, _, h0, -, -, -, hv'⟩ := (verify_eq_verify ..).mp ⟨t₂, hv⟩
    cases (decompress_compress _).symm.trans h0
    exact (hv'.2.1.1 (by simp [spec.prove, Protocol.prove, spec.protocol])).elim

/-! ### Completeness probability

`new_verify_prob`: `verify` rejects the proof of `new` with probability `≤ 2/ℓ`, so accepts it
with probability `≥ 1 - 2/ℓ`, since:
- `new` is `newWithNonces y` on its drawn nonces `y` (`new_eq_prove`), assumed uniform
  (`uniformNonces`);
- a rejected proof fails `spec.verify` (`verify_eq_verify`), with probability `≤ 2/ℓ`
  (`spec.completeness_prob`);
- `verify` never panics (`verify_total`): a proof it does not reject, it accepts.
-/

open scoped ENNReal in
/-- A2.5, completeness with high probability on the Rust: for an honest input passing the input
    guard, the sdk rejects the proof of `new` with `Err` with probability `≤ 2/ℓ`, if
    `random_nonces` draws uniformly (trusted base: the nonces of `random_nonces` are uniform).
    As `new` returns and `verify` never panics (`verify_total`), the sdk accepts with probability
    `≥ 1 - 2/ℓ`. -/
theorem ZkSdk.GroupedValidity3.new_verify_prob (P₁ P₂ P₃ : Point)
    (ct : rust_extraction.GroupedElGamalCiphertext 3#usize) (x r : Scalar) (t : State)
    -- The witness satisfies the constraints, and the input guard holds.
    (h : spec.IsValidGroupedCiphertext3 (instanceOf P₁ P₂ P₃ ct) ![r, x])
    (hX : spec.inputGuard (instanceOf P₁ P₂ P₃ ct)) :
    -- `Pr_{y uniform} [verify (newWithNonces y) = Err] ≤ 2/ℓ`.
    uniformNonces 2 {y | ∃ proof t₁, newWithNonces P₁ P₂ P₃ ct x r t y = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof P₁ P₂ P₃ ct t = ok (.Err e, t₂)} ≤
      2 / (ell : ℝ≥0∞) := by
  -- A rejected proof fails `spec.verify` (`verify_eq_verify`), which happens with probability
  -- `≤ 2/ℓ` (`spec.completeness_prob`).
  refine le_trans (MeasureTheory.measure_mono ?_) (spec.completeness_prob t _ _ h hX)
  rintro y ⟨proof, t₁, hn, e, t₂, hv⟩ hok
  -- The proof decompresses, so `spec.verify` would make the sdk return `Ok`, not `Err`.
  refine (verify_eq_verify proof P₁ P₂ P₃ ct t).not.mp (by simp [hv]) ?_
  simp only [newWithNonces, ok.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, -⟩ := hn
  exact ⟨_, _, _, _, decompress_compress _, decompress_compress _, decompress_compress _,
    decompress_compress _, by
    convert hok using 2 <;> (ext i; fin_cases i <;> rfl)⟩

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.GroupedValidity3.verify_eq_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity3.verify_eq_verify

/--
info: 'ZkSdk.GroupedValidity3.verify_total' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity3.verify_total

/--
info: 'ZkSdk.GroupedValidity3.new_eq_prove' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity3.new_eq_prove

/--
info: 'ZkSdk.GroupedValidity3.new_verify_of_commitmentGuard' depends on axioms:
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
#print axioms ZkSdk.GroupedValidity3.new_verify_of_commitmentGuard

/--
info: 'ZkSdk.GroupedValidity3.new_verify_fails' depends on axioms:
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
#print axioms ZkSdk.GroupedValidity3.new_verify_fails

/--
info: 'ZkSdk.GroupedValidity3.new_verify_prob' depends on axioms:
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
#print axioms ZkSdk.GroupedValidity3.new_verify_prob
