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
`prove`, on the two nonces of `random_nonces` (opaque randomness, `sigma-nonces.patch`): `new`
draws them, then runs `newWithNonces`.

A2.6 on the Rust (three handles):
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- the challenges are bound to both grouped ciphertexts the verifier is given, the scope's
  `grouped_elgamal` obligation (`hash_context_eq`, via `grouped_ciphertext_to_bytes`);
- completeness holds with high probability only: the sdk accepts the proof of `new` if its nonces
  pass the commitment guard (`new_verify_of_commitmentGuard`), and rejects it with `Err` for some
  nonces (`new_verify_fails`), with probability `≤ 2/ℓ` for uniform nonces (`new_verify_prob`).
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
    completeness_iff completeness_prob)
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

/-! ### Instance -/

/-- The spec's instance `X = [P₁, P₂, P₃, C_lo, D₁_lo, D₂_lo, D₃_lo, C_hi, D₁_hi, D₂_hi, D₃_hi]`
    from `new`'s arguments. -/
noncomputable def instanceOf (P₁ P₂ P₃ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) : PointVec 11 :=
  ![P₁, P₂, P₃, lo.commitment, lo.handles.val[0]!, lo.handles.val[1]!,
    lo.handles.val[2]!, hi.commitment, hi.handles.val[0]!, hi.handles.val[1]!,
    hi.handles.val[2]!]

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

/-- The spec's honest proof on the nonces `y`, compressed:
    `BatchedGroupedCiphertext3HandlesValidityProof::new` after its nonce draw (`new_eq_prove`). -/
noncomputable def ZkSdk.BatchedGroupedValidity3.newWithNonces (P₁ P₂ P₃ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) (x_lo x_hi r_lo r_hi : Scalar)
    (t : State) (y : ScalarVec 2) :
    Result (rust_extraction.BatchedGroupedCiphertext3HandlesValidityProof × State) :=
  let X := instanceOf P₁ P₂ P₃ lo hi
  let π := spec.prove t X ![r_lo, x_lo] ![r_hi, x_hi] y
  ok (⟨compress (π.Y 0), compress (π.Y 1), compress (π.Y 2), compress (π.Y 3), π.z 0,
    π.z 1⟩, (spec.protocol.challengeCAndW (spec.challengeT t X).2 π.Y π.z).2.2)

/-- A2.6, refinement: `BatchedGroupedCiphertext3HandlesValidityProof::new` is the spec's honest
    proof `spec.prove`, compressed, on the nonces `y` drawn by `random_nonces`
    (`newWithNonces y`). -/
theorem ZkSdk.BatchedGroupedValidity3.new_eq_prove {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ P₃ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) (amount_lo amount_hi : T)
    (x_lo x_hi r_lo r_hi : Scalar)
    -- The amounts as scalars.
    (hx_lo : into.into amount_lo = ok x_lo) (hx_hi : into.into amount_hi = ok x_hi) (t : State) :
    rust_extraction.new into P₁ P₂ P₃ lo hi amount_lo amount_hi r_lo r_hi t =
      (do let y ← rust_extraction.random_nonces 2#usize
          newWithNonces P₁ P₂ P₃ lo hi x_lo x_hi r_lo r_hi t ![y.val[0]!, y.val[1]!]) := by
  obtain ⟨D₁_lo, D₂_lo, D₃_lo, hlo⟩ :=
    List.length_eq_three.mp (by simp : lo.handles.val.length = 3)
  obtain ⟨D₁_hi, D₂_hi, D₃_hi, hhi⟩ :=
    List.length_eq_three.mp (by simp : hi.handles.val.length = 3)
  unfold rust_extraction.new rust_extraction.new_direct
  -- Unfold both provers, reading the two nonces out of the drawn array. The Rust batches the
  -- witnesses as `s_lo + s_hi·t`, the spec as `s_lo + t·s_hi`.
  simp [hlo, hhi, hx_lo, hx_hi, Array.index_usize, msm, newWithNonces, instanceOf, spec.prove,
    spec.challengeT, spec.protocol, spec.batchInstance, mul_comm r_hi, mul_comm x_hi]

/-- A2.6, completeness under the commitment guard on the Rust: for an honest input passing the
    input guard, if the nonces `random_nonces` draws pass the commitment guard, the sdk accepts
    the proof of `new`. -/
theorem ZkSdk.BatchedGroupedValidity3.new_verify_of_commitmentGuard {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ P₃ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) (amount_lo amount_hi : T)
    (x_lo x_hi r_lo r_hi : Scalar) (t : State) (y : Array Scalar 2#usize)
    -- The amounts as scalars.
    (hx_lo : into.into amount_lo = ok x_lo) (hx_hi : into.into amount_hi = ok x_hi)
    -- The witnesses satisfy the constraints: `lo` and `hi` are grouped encryptions of `x_lo` and
    -- `x_hi` with randomness `r_lo` and `r_hi`.
    (h : spec.IsValidBatchedGroupedCiphertext3 (instanceOf P₁ P₂ P₃ lo hi) ![r_lo, x_lo]
      ![r_hi, x_hi])
    -- The input and commitment guards.
    (hX : spec.inputGuard (instanceOf P₁ P₂ P₃ lo hi))
    (hY : spec.commitmentGuard (spec.prove t (instanceOf P₁ P₂ P₃ lo hi) ![r_lo, x_lo] ![r_hi, x_hi]
      ![y.val[0]!, y.val[1]!]))
    -- The nonces `random_nonces` draws.
    (hrand : rust_extraction.random_nonces 2#usize = ok y) :
    ∃ proof t₁, rust_extraction.new into P₁ P₂ P₃ lo hi amount_lo amount_hi r_lo r_hi t =
        ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof P₁ P₂ P₃ lo hi t = ok (.Ok (), t₂) := by
  simp only [new_eq_prove (hx_lo := hx_lo) (hx_hi := hx_hi), hrand, bind_ok]
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify ..).mpr ⟨_, _, _, _, decompress_compress _,
    decompress_compress _, decompress_compress _, decompress_compress _, ?_⟩⟩
  convert (spec.completeness_iff t _ _ _ _ h hX).mpr hY using 2 <;> (ext i; fin_cases i <;> rfl)

/-- A2.6, completeness on the Rust is not perfect: for every input, honest ones included, if
    `random_nonces` draws `y = 0`, the sdk rejects the proof of `new` with `Err`. -/
theorem ZkSdk.BatchedGroupedValidity3.new_verify_fails {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ P₃ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) (amount_lo amount_hi : T)
    (x_lo x_hi r_lo r_hi : Scalar) (t : State)
    -- The amounts as scalars.
    (hx_lo : into.into amount_lo = ok x_lo) (hx_hi : into.into amount_hi = ok x_hi)
    -- `random_nonces` draws `y = 0`.
    (hrand : rust_extraction.random_nonces 2#usize = ok (Array.make 2#usize [0, 0])) :
    ∃ proof t₁, rust_extraction.new into P₁ P₂ P₃ lo hi amount_lo amount_hi r_lo r_hi t =
        ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof P₁ P₂ P₃ lo hi t = ok (.Err e, t₂) := by
  simp only [new_eq_prove (hx_lo := hx_lo) (hx_hi := hx_hi), hrand, bind_ok]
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
/-- A2.6, completeness with high probability on the Rust: for an honest input passing the input
    guard, the sdk rejects the proof of `new` with `Err` with probability `≤ 2/ℓ`, if
    `random_nonces` draws uniformly (trusted base: the nonces of `random_nonces` are uniform).
    As `new` returns and `verify` never panics (`verify_total`), the sdk accepts with probability
    `≥ 1 - 2/ℓ`. -/
theorem ZkSdk.BatchedGroupedValidity3.new_verify_prob (P₁ P₂ P₃ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 3#usize) (x_lo x_hi r_lo r_hi : Scalar)
    (t : State)
    -- The witnesses satisfy the constraints, and the input guard holds.
    (h : spec.IsValidBatchedGroupedCiphertext3 (instanceOf P₁ P₂ P₃ lo hi) ![r_lo, x_lo]
      ![r_hi, x_hi])
    (hX : spec.inputGuard (instanceOf P₁ P₂ P₃ lo hi)) :
    -- `Pr_{y uniform} [verify (newWithNonces y) = Err] ≤ 2/ℓ`.
    uniformNonces 2 {y | ∃ proof t₁,
      newWithNonces P₁ P₂ P₃ lo hi x_lo x_hi r_lo r_hi t y = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof P₁ P₂ P₃ lo hi t = ok (.Err e, t₂)} ≤
      2 / (ell : ℝ≥0∞) := by
  -- A rejected proof fails `spec.verify` (`verify_eq_verify`), which happens with probability
  -- `≤ 2/ℓ` (`spec.completeness_prob`).
  refine le_trans (MeasureTheory.measure_mono ?_) (spec.completeness_prob t _ _ _ h hX)
  rintro y ⟨proof, t₁, hn, e, t₂, hv⟩ hok
  -- The proof decompresses, so `spec.verify` would make the sdk return `Ok`, not `Err`.
  refine (verify_eq_verify proof P₁ P₂ P₃ lo hi t).not.mp (by simp [hv]) ?_
  simp only [newWithNonces, ok.injEq, Prod.mk.injEq] at hn
  obtain ⟨rfl, -⟩ := hn
  exact ⟨_, _, _, _, decompress_compress _, decompress_compress _, decompress_compress _,
    decompress_compress _, by
    convert hok using 2 <;> (ext i; fin_cases i <;> rfl)⟩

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
info: 'ZkSdk.BatchedGroupedValidity3.new_verify_fails' depends on axioms:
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
#print axioms ZkSdk.BatchedGroupedValidity3.new_verify_fails

/--
info: 'ZkSdk.BatchedGroupedValidity3.new_verify_prob' depends on axioms:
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
#print axioms ZkSdk.BatchedGroupedValidity3.new_verify_prob
