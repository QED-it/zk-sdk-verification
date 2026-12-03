/-
`Bridge/Sigma/BatchedGroupedValidity3.lean` - the extracted batched grouped ciphertext validity
proof with three handles against `Spec/Sigma/BatchedGroupedValidity3.lean`. Per proof, built by
the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `BatchedGroupedCiphertext3HandlesValidityProof::verify` is equivalent
to the spec's `verify`. The Rust proof holds `Y_0`, `Y_1`, `Y_2`, `Y_3` as compressed bytes and
rejects any that do not decompress; the spec's proof holds the decompressed points.

The Rust `verify` absorbs both grouped ciphertexts and the batched separator, draws `t`, and runs
the grouped proof's `verify_direct` on `lo + t·hi`: A2.5's commitment guard, then
`GroupedValidity3.protocol.verify`, by `verify_direct_eq` (`Bridge/Sigma/GroupedValidity3.lean`).

`new_eq_prove`: the Rust `BatchedGroupedCiphertext3HandlesValidityProof::new` is the spec's
`prove`, on the two nonces of `random_nonces` (opaque randomness, `sigma-nonces.patch`).

A2.6 on the Rust (three handles):
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- the challenges are bound to both grouped ciphertexts the verifier is given, the scope's
  `grouped_elgamal` obligation (`hash_context_eq`, via `grouped_ciphertext_to_bytes`);
- completeness holds under the commitment guard (`new_verify_of_commitmentGuard`, from the spec's
  `completeness_of_commitmentGuard`), but is not perfect (`new_verify_err`). For uniform nonces,
  it fails with probability `≤ 2/ℓ` (the spec's `completeness_whp`); this is not proven on the
  Rust, as `random_nonces` is opaque.
-/
import ZkSdk.Bridge.Sigma.GroupedValidity3
import ZkSdk.Spec.Sigma.BatchedGroupedValidity3

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge.BatchedGroupedValidity3

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.batched_grouped_ciphertext_validity.handles_3
  (BatchedGroupedCiphertext3HandlesValidityProof)
export sigma_proofs.batched_grouped_ciphertext_validity.handles_3.BatchedGroupedCiphertext3HandlesValidityProof
  (verify new hash_context_into_transcript)
export sigma_proofs.grouped_ciphertext_validity.handles_3.GroupedCiphertext3HandlesValidityProof
  (verify_direct new_direct)
export encryption.grouped_elgamal (GroupedElGamalCiphertext)
export sigma_proofs (random_nonces)
end rust_extraction

namespace spec
export ZkSdk.BatchedGroupedValidity3
  (IsValidBatchedGroupedCiphertext3 context challengeT batchInstance prove inputGuard verify
    completeness_of_commitmentGuard)
-- The grouped ciphertext validity proof and its commitment guard, which the batched proof runs on
-- `lo + t·hi`.
export ZkSdk.GroupedValidity3 (protocol commitmentGuard)
end spec

/-! ### Context -/

open ZkSdk.Bridge.Encode in
/-- `hash_context_into_transcript` is the spec's context absorption: `P₁`, `P₂`, `P₃`, then
    `C_lo ‖ D₁_lo ‖ D₂_lo ‖ D₃_lo`, then `C_hi ‖ D₁_hi ‖ D₂_hi ‖ D₃_hi`. -/
@[simp] theorem hash_context_eq (P₁ P₂ P₃ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) (t : State) :
    rust_extraction.hash_context_into_transcript P₁ P₂ P₃ lo hi t =
      ok (absorbContext spec.context ![P₁, P₂, P₃, lo.commitment, lo.handles.val[0]!,
        lo.handles.val[1]!, lo.handles.val[2]!, hi.commitment, hi.handles.val[0]!,
        hi.handles.val[1]!, hi.handles.val[2]!] t) := by
  obtain ⟨D₁_lo, D₂_lo, D₃_lo, hlo⟩ :=
    List.length_eq_three.mp (by simp : lo.handles.val.length = 3)
  obtain ⟨D₁_hi, D₂_hi, D₃_hi, hhi⟩ :=
    List.length_eq_three.mp (by simp : hi.handles.val.length = 3)
  simp [rust_extraction.hash_context_into_transcript,
    grouped_ciphertext_to_bytes lo (by scalar_tac), grouped_ciphertext_to_bytes hi (by scalar_tac),
    absorbContext, spec.context, hlo, hhi]

end ZkSdk.Bridge.BatchedGroupedValidity3

open ZkSdk.Bridge.BatchedGroupedValidity3

/-! ### A2.6 -/

-- Unfold the model (`Bridge/Sigma/Common.lean`), with the validity proofs' error conversions,
-- domain separators, handle reads and batching arithmetic.
open ZkSdk.Bridge.Unfold ZkSdk.Bridge.Validity
-- Keep `challenge_scalar`'s pair explicit (`Model/TranscriptProtocol.lean`).
attribute [-simp] Prod.mk.eta

/-- A2.6, correctness: the Rust verifier accepts exactly when the commitments decompress and the
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.BatchedGroupedValidity3.verify_eq_verify
    (proof : rust_extraction.BatchedGroupedCiphertext3HandlesValidityProof)
    (P₁ P₂ P₃ : Point) (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) (t : State) :
    (∃ t', rust_extraction.verify proof P₁ P₂ P₃ lo hi t = ok (.Ok (), t')) ↔
      ∃ Y_0 Y_1 Y_2 Y_3, decompress proof.Y_0 = some Y_0 ∧ decompress proof.Y_1 = some Y_1 ∧
        decompress proof.Y_2 = some Y_2 ∧ decompress proof.Y_3 = some Y_3 ∧
        spec.verify t ![P₁, P₂, P₃, lo.commitment, lo.handles.val[0]!, lo.handles.val[1]!,
            lo.handles.val[2]!, hi.commitment, hi.handles.val[0]!, hi.handles.val[1]!,
            hi.handles.val[2]!]
          ⟨![Y_0, Y_1, Y_2, Y_3], ![proof.z_r, proof.z_x]⟩ := by
  obtain ⟨D₁_lo, D₂_lo, D₃_lo, hlo⟩ :=
    List.length_eq_three.mp (by simp : lo.handles.val.length = 3)
  obtain ⟨D₁_hi, D₂_hi, D₃_hi, hhi⟩ :=
    List.length_eq_three.mp (by simp : hi.handles.val.length = 3)
  unfold rust_extraction.verify
  -- Reject an identity input, else absorb the instance and the batched separator, draw `t`, and
  -- run the direct verifier on `lo + t·hi`.
  simp [spec.verify, spec.inputGuard]
  split_ifs <;> simp_all [spec.challengeT, spec.batchInstance, spec.commitmentGuard,
    Bridge.GroupedValidity3.verify_direct_eq]

/-- A2.6, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.BatchedGroupedValidity3.verify_total
    (proof : rust_extraction.BatchedGroupedCiphertext3HandlesValidityProof)
    (P₁ P₂ P₃ : Point) (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) (t : State) :
    ∃ r t', rust_extraction.verify proof P₁ P₂ P₃ lo hi t = ok (r, t') := by
  obtain ⟨D₁_lo, D₂_lo, D₃_lo, hlo⟩ :=
    List.length_eq_three.mp (by simp : lo.handles.val.length = 3)
  obtain ⟨D₁_hi, D₂_hi, D₃_hi, hhi⟩ :=
    List.length_eq_three.mp (by simp : hi.handles.val.length = 3)
  unfold rust_extraction.verify
  -- Return `Err` on an identity input, else draw `t` and run the direct verifier on `lo + t·hi`,
  -- which never panics.
  simp
  split_ifs <;> simp [hlo, hhi, Bridge.GroupedValidity3.verify_direct_total]

/-- A2.6, refinement: `BatchedGroupedCiphertext3HandlesValidityProof::new` is the spec's honest
    proof `spec.prove`, compressed, on the nonces `y` drawn by `random_nonces`. -/
theorem ZkSdk.BatchedGroupedValidity3.new_eq_prove {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ P₃ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) (amount_lo amount_hi : T)
    (x_lo x_hi r_lo r_hi : Scalar)
    -- The amounts as scalars.
    (hx_lo : into.into amount_lo = ok x_lo) (hx_hi : into.into amount_hi = ok x_hi) (t : State) :
    rust_extraction.new into P₁ P₂ P₃ lo hi amount_lo amount_hi r_lo r_hi t =
      (do let y ← rust_extraction.random_nonces 2#usize
          let X := ![P₁, P₂, P₃, lo.commitment, lo.handles.val[0]!, lo.handles.val[1]!,
            lo.handles.val[2]!, hi.commitment, hi.handles.val[0]!, hi.handles.val[1]!,
            hi.handles.val[2]!]
          let π := spec.prove t X ![r_lo, x_lo] ![r_hi, x_hi] ![y.val[0]!, y.val[1]!]
          ok (⟨compress (π.Y 0), compress (π.Y 1), compress (π.Y 2), compress (π.Y 3), π.z 0,
            π.z 1⟩, (spec.protocol.challengeCAndW (spec.challengeT t X).2 π.Y π.z).2.2)) := by
  obtain ⟨D₁_lo, D₂_lo, D₃_lo, hlo⟩ :=
    List.length_eq_three.mp (by simp : lo.handles.val.length = 3)
  obtain ⟨D₁_hi, D₂_hi, D₃_hi, hhi⟩ :=
    List.length_eq_three.mp (by simp : hi.handles.val.length = 3)
  unfold rust_extraction.new rust_extraction.new_direct
  -- Unfold both provers, reading the two nonces out of the drawn array. The Rust batches the
  -- witnesses as `s_lo + s_hi·t`, the spec as `s_lo + t·s_hi`.
  simp [hlo, hhi, hx_lo, hx_hi, Array.index_usize, msm, spec.prove, spec.challengeT,
    spec.protocol, spec.batchInstance, mul_comm r_hi, mul_comm x_hi]

/-- A2.6, completeness under the commitment guard on the Rust: for an honest input passing the
    input guard, if the nonces `random_nonces` draws pass the commitment guard, the sdk accepts
    the proof of `new`. -/
theorem ZkSdk.BatchedGroupedValidity3.new_verify_of_commitmentGuard {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ P₃ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) (amount_lo amount_hi : T)
    (x_lo x_hi r_lo r_hi : Scalar) (t : State) (y : Array Scalar 2#usize)
    -- The amounts as scalars.
    (hx_lo : into.into amount_lo = ok x_lo) (hx_hi : into.into amount_hi = ok x_hi)
    -- Define the instance `X = [P₁, P₂, P₃, C_lo, D₁_lo, D₂_lo, D₃_lo, C_hi, D₁_hi, D₂_hi, D₃_hi]`
    -- and the witnesses `s_lo = [r_lo, x_lo]`, `s_hi = [r_hi, x_hi]`.
    (X : PointVec 11) (s_lo s_hi : ScalarVec 2)
    (hX_def : X = ![P₁, P₂, P₃, lo.commitment, lo.handles.val[0]!, lo.handles.val[1]!,
      lo.handles.val[2]!, hi.commitment, hi.handles.val[0]!, hi.handles.val[1]!,
      hi.handles.val[2]!])
    (hs_lo : s_lo = ![r_lo, x_lo]) (hs_hi : s_hi = ![r_hi, x_hi])
    -- The witnesses satisfy the constraints: at the challenge `τ`, the batch `lo + τ·hi`
    -- encrypts `x_lo + τ·x_hi` under `P₁`, `P₂` and `P₃` with randomness `r_lo + τ·r_hi`.
    (h : spec.IsValidBatchedGroupedCiphertext3 (spec.challengeT t X).1 X s_lo s_hi)
    -- The input and commitment guards.
    (hX : spec.inputGuard X)
    (hY : spec.commitmentGuard (spec.prove t X s_lo s_hi ![y.val[0]!, y.val[1]!]))
    -- The nonces `random_nonces` draws.
    (hrand : rust_extraction.random_nonces 2#usize = ok y) :
    ∃ proof t₁, rust_extraction.new into P₁ P₂ P₃ lo hi amount_lo amount_hi r_lo r_hi t =
        ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof P₁ P₂ P₃ lo hi t = ok (.Ok (), t₂) := by
  subst hX_def hs_lo hs_hi
  simp only [new_eq_prove (hx_lo := hx_lo) (hx_hi := hx_hi), hrand, bind_ok]
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify ..).mpr ⟨_, _, _, _, decompress_compress _,
    decompress_compress _, decompress_compress _, decompress_compress _, ?_⟩⟩
  convert spec.completeness_of_commitmentGuard t _ _ _ _ h hX hY using 2 <;>
    (ext i; fin_cases i <;> rfl)

/-- A2.6, completeness on the Rust is not perfect: even for an honest input, if `random_nonces`
    draws `y = 0`, the sdk rejects the proof of `new` with `Err`. -/
theorem ZkSdk.BatchedGroupedValidity3.new_verify_err {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ P₃ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) (amount_lo amount_hi : T)
    (x_lo x_hi r_lo r_hi : Scalar) (t : State)
    -- The amounts as scalars.
    (hx_lo : into.into amount_lo = ok x_lo) (hx_hi : into.into amount_hi = ok x_hi)
    -- Define the instance `X = [P₁, P₂, P₃, C_lo, D₁_lo, D₂_lo, D₃_lo, C_hi, D₁_hi, D₂_hi, D₃_hi]`
    -- and the witnesses `s_lo = [r_lo, x_lo]`, `s_hi = [r_hi, x_hi]`.
    (X : PointVec 11) (s_lo s_hi : ScalarVec 2)
    (hX_def : X = ![P₁, P₂, P₃, lo.commitment, lo.handles.val[0]!, lo.handles.val[1]!,
      lo.handles.val[2]!, hi.commitment, hi.handles.val[0]!, hi.handles.val[1]!,
      hi.handles.val[2]!])
    (hs_lo : s_lo = ![r_lo, x_lo]) (hs_hi : s_hi = ![r_hi, x_hi])
    -- The witnesses satisfy the constraints, and the input guard holds (unused in the proof).
    (_h : spec.IsValidBatchedGroupedCiphertext3 (spec.challengeT t X).1 X s_lo s_hi)
    (_hX : spec.inputGuard X)
    -- `random_nonces` draws `y = 0`.
    (hrand : rust_extraction.random_nonces 2#usize = ok (Array.make 2#usize [0, 0])) :
    ∃ proof t₁, rust_extraction.new into P₁ P₂ P₃ lo hi amount_lo amount_hi r_lo r_hi t =
        ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof P₁ P₂ P₃ lo hi t = ok (.Err e, t₂) := by
  subst hX_def hs_lo hs_hi
  simp only [new_eq_prove (hx_lo := hx_lo) (hx_hi := hx_hi), hrand, bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  -- The verifier returns a result: `Err`, or `Ok`, which the commitment guard rules out.
  obtain ⟨res, t₂, hv⟩ := verify_total ..
  cases res with
  | Err e => exact ⟨e, t₂, hv⟩
  | Ok _ =>
    -- `Ok` gives `spec.verify`, whose commitment guard needs `Y_0 = y_r·H + y_x·G ≠ 0`; but
    -- `y = 0`.
    obtain ⟨_, _, _, _, h0, -, -, -, hv'⟩ := (verify_eq_verify ..).mp ⟨t₂, hv⟩
    rw [decompress_compress, Option.some_inj] at h0
    subst h0
    exfalso
    exact hv'.2.1.1 (by simp [spec.prove, Protocol.prove, spec.protocol])

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.BatchedGroupedValidity3.verify_eq_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.BatchedGroupedValidity3.verify_eq_verify

/--
info: 'ZkSdk.BatchedGroupedValidity3.verify_total' depends on axioms: [propext,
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
#print axioms ZkSdk.BatchedGroupedValidity3.verify_total

/--
info: 'ZkSdk.BatchedGroupedValidity3.new_eq_prove' depends on axioms: [propext,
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
#print axioms ZkSdk.BatchedGroupedValidity3.new_eq_prove

/--
info: 'ZkSdk.BatchedGroupedValidity3.new_verify_of_commitmentGuard' depends on axioms:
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
#print axioms ZkSdk.BatchedGroupedValidity3.new_verify_of_commitmentGuard

/--
info: 'ZkSdk.BatchedGroupedValidity3.new_verify_err' depends on axioms:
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
#print axioms ZkSdk.BatchedGroupedValidity3.new_verify_err
