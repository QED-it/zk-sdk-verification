/-
`Bridge/Sigma/BatchedGroupedValidity2.lean` - the extracted batched grouped ciphertext validity
proof with two handles against `Spec/Sigma/BatchedGroupedValidity2.lean`. Per proof, built by the
lakefile glob, not imported from `libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `BatchedGroupedCiphertext2HandlesValidityProof::verify` is equivalent
to the spec's `verify`. The Rust proof holds `Y_0`, `Y_1`, `Y_2` as compressed bytes and rejects
any that do not decompress; the spec's proof holds the decompressed points.

`new_eq_prove`: the Rust `BatchedGroupedCiphertext2HandlesValidityProof::new` is the spec's
`prove`, on the two nonces of `random_nonces` (opaque randomness, `sigma-nonces.patch`).

A2.6 on the Rust (two handles):
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- the challenges are bound to both grouped ciphertexts the verifier is given, the scope's
  `grouped_elgamal` obligation (`hash_context_eq`, via `grouped_ciphertext_to_bytes`);
- completeness is `new_verify`, the spec's `completeness` through both refinements.
-/
import ZkSdk.Bridge.Sigma.GroupedValidity2
import ZkSdk.Spec.Sigma.BatchedGroupedValidity2

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge.BatchedGroupedValidity2

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.batched_grouped_ciphertext_validity.handles_2
  (BatchedGroupedCiphertext2HandlesValidityProof)
export sigma_proofs.batched_grouped_ciphertext_validity.handles_2.BatchedGroupedCiphertext2HandlesValidityProof
  (verify new hash_context_into_transcript)
export sigma_proofs.grouped_ciphertext_validity.handles_2.GroupedCiphertext2HandlesValidityProof
  (verify_direct new_direct)
export encryption.grouped_elgamal (GroupedElGamalCiphertext)
export sigma_proofs (random_nonces)
end rust_extraction

namespace spec
export ZkSdk.BatchedGroupedValidity2
  (protocol context absorbInstance challengeT batchInstance prove verify completeness)
end spec

/-! ### Context -/

open ZkSdk.Bridge.Encode in
/-- `hash_context_into_transcript` is the spec's context absorption: `P₁`, `P₂`, then
    `C_lo ‖ D₁_lo ‖ D₂_lo`, then `C_hi ‖ D₁_hi ‖ D₂_hi`. -/
@[simp] theorem hash_context_eq (P₁ P₂ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 2#usize) (t : State) :
    rust_extraction.hash_context_into_transcript P₁ P₂ lo hi t =
      ok (absorbContext spec.context ![P₁, P₂, lo.commitment, lo.handles.val[0]!,
        lo.handles.val[1]!, hi.commitment, hi.handles.val[0]!, hi.handles.val[1]!] t) := by
  obtain ⟨D₁_lo, D₂_lo, hlo⟩ := List.length_eq_two.mp (by simp : lo.handles.val.length = 2)
  obtain ⟨D₁_hi, D₂_hi, hhi⟩ := List.length_eq_two.mp (by simp : hi.handles.val.length = 2)
  simp [rust_extraction.hash_context_into_transcript,
    grouped_ciphertext_to_bytes lo (by scalar_tac), grouped_ciphertext_to_bytes hi (by scalar_tac),
    absorbContext, spec.context, hlo, hhi]

end ZkSdk.Bridge.BatchedGroupedValidity2

open ZkSdk.Bridge.BatchedGroupedValidity2

/-! ### A2.6 -/

-- Unfold the model (`Bridge/Sigma/Common.lean`), with the validity proofs' error conversions,
-- domain separators and handle reads.
open ZkSdk.Bridge.Unfold ZkSdk.Bridge.Validity
-- Keep `challenge_scalar`'s pair explicit (`Model/TranscriptProtocol.lean`).
attribute [-simp] Prod.mk.eta

/-- A2.6, correctness: the Rust verifier accepts exactly when the commitments decompress and the
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.BatchedGroupedValidity2.verify_eq_verify
    (proof : rust_extraction.BatchedGroupedCiphertext2HandlesValidityProof)
    (P₁ P₂ : Point) (lo hi : rust_extraction.GroupedElGamalCiphertext 2#usize) (t : State) :
    (∃ t', rust_extraction.verify proof P₁ P₂ lo hi t = ok (.Ok (), t')) ↔
      ∃ Y_0 Y_1 Y_2, decompress proof.Y_0 = some Y_0 ∧ decompress proof.Y_1 = some Y_1 ∧
        decompress proof.Y_2 = some Y_2 ∧
        spec.verify t ![P₁, P₂, lo.commitment, lo.handles.val[0]!, lo.handles.val[1]!,
            hi.commitment, hi.handles.val[0]!, hi.handles.val[1]!]
          ⟨![Y_0, Y_1, Y_2], ![proof.z_r, proof.z_x]⟩ := by
  obtain ⟨c0, c1, c2, zr, zx⟩ := proof
  obtain ⟨D₁_lo, D₂_lo, hlo⟩ := List.length_eq_two.mp (by simp : lo.handles.val.length = 2)
  obtain ⟨D₁_hi, D₂_hi, hhi⟩ := List.length_eq_two.mp (by simp : hi.handles.val.length = 2)
  unfold rust_extraction.verify rust_extraction.verify_direct
  simp only [spec.verify, spec.challengeT, spec.absorbInstance, spec.batchInstance,
    Protocol.verify, Bridge.GroupedValidity2.batch_eq]
  -- Reject an identity input: the guard fails both sides.
  by_cases hX : P₁ = 0 ∨ lo.commitment = 0 ∨ hi.commitment = 0
  · rcases hX with h | h | h <;> simp [h]
  simp only [not_or] at hX
  -- Reject identity bytes for `Y_0`, `Y_1` in turn: both sides fail. `Y_2` is appended
  -- unvalidated.
  by_cases h0 : c0 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  by_cases h1 : c1 = compressedZero
  · simp [*, Bridge.decompress_compressedZero]
  -- A commitment that does not decompress fails both sides; else all are encodings, and both
  -- sides run the transcript and compute the same `msm`.
  obtain hd0 | ⟨Y0, rfl⟩ := Bridge.decompress_cases c0 <;>
    obtain hd1 | ⟨Y1, rfl⟩ := Bridge.decompress_cases c1 <;>
    obtain hd2 | ⟨Y2, rfl⟩ := Bridge.decompress_cases c2 <;>
    simp [*, decompress_compress, Bridge.GroupedValidity2.challengeCAndW_eq,
      Bridge.GroupedValidity2.challengeC_eq]
  split_ifs <;> simp_all [isIdentity_compress]

/-- A2.6, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.BatchedGroupedValidity2.verify_total
    (proof : rust_extraction.BatchedGroupedCiphertext2HandlesValidityProof)
    (P₁ P₂ : Point) (lo hi : rust_extraction.GroupedElGamalCiphertext 2#usize) (t : State) :
    ∃ r t', rust_extraction.verify proof P₁ P₂ lo hi t = ok (r, t') := by
  obtain ⟨D₁_lo, D₂_lo, hlo⟩ := List.length_eq_two.mp (by simp : lo.handles.val.length = 2)
  obtain ⟨D₁_hi, D₂_hi, hhi⟩ := List.length_eq_two.mp (by simp : hi.handles.val.length = 2)
  unfold rust_extraction.verify rust_extraction.verify_direct
  -- Return `Err` on an identity input.
  by_cases hX : P₁ = 0 ∨ lo.commitment = 0 ∨ hi.commitment = 0
  · rcases hX with h | h | h <;> simp [h]
  simp only [not_or] at hX
  simp [hX, hlo, hhi]
  -- Return `Err` on identity commitment bytes or a commitment that does not decompress.
  cases decompress proof.Y_0 <;> cases decompress proof.Y_1 <;> cases decompress proof.Y_2 <;>
    split_ifs <;> simp
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.6, refinement: `BatchedGroupedCiphertext2HandlesValidityProof::new` is the spec's honest
    proof `spec.prove`, compressed, on the nonces `y` drawn by `random_nonces`. -/
theorem ZkSdk.BatchedGroupedValidity2.new_eq_prove {T : Type}
    (inst : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ : Point)
    (lo hi : rust_extraction.GroupedElGamalCiphertext 2#usize) (amount_lo amount_hi : T)
    (x_lo x_hi r_lo r_hi : Scalar)
    -- The amounts as scalars.
    (hx_lo : inst.into amount_lo = ok x_lo) (hx_hi : inst.into amount_hi = ok x_hi) (t : State) :
    rust_extraction.new inst P₁ P₂ lo hi amount_lo amount_hi r_lo r_hi t =
      (do let y ← rust_extraction.random_nonces 2#usize
          let X := ![P₁, P₂, lo.commitment, lo.handles.val[0]!, lo.handles.val[1]!,
            hi.commitment, hi.handles.val[0]!, hi.handles.val[1]!]
          let π := spec.prove t X ![r_lo, x_lo] ![r_hi, x_hi] ![y.val[0]!, y.val[1]!]
          ok (⟨compress (π.Y 0), compress (π.Y 1), compress (π.Y 2), π.z 0, π.z 1⟩,
            (spec.protocol.challengeCAndW (spec.challengeT t X).2 π.Y π.z).2.2)) := by
  obtain ⟨D₁_lo, D₂_lo, hlo⟩ := List.length_eq_two.mp (by simp : lo.handles.val.length = 2)
  obtain ⟨D₁_hi, D₂_hi, hhi⟩ := List.length_eq_two.mp (by simp : hi.handles.val.length = 2)
  unfold rust_extraction.new rust_extraction.new_direct
  -- Unfold the spec prover, rewriting its transcript before `spec.protocol` is unfolded.
  simp only [spec.prove, spec.challengeT, spec.absorbInstance, Protocol.prove,
    Bridge.GroupedValidity2.challengeCAndW_eq, Bridge.GroupedValidity2.challengeC_eq]
  -- Unfold the Rust prover, reading the two nonces out of the drawn array. It batches the
  -- witnesses as `s_lo + s_hi·t`, the spec as `s_lo + t·s_hi`.
  simp [hlo, hhi, hx_lo, hx_hi, Array.index_usize, msm, GroupedValidity2.protocol,
    spec.batchInstance, mul_comm r_hi, mul_comm x_hi]

open ZkSdk.Pedersen ZkSdk.ElGamal in
/-- A2.6, completeness on the Rust: the sdk accepts the proof its `new` returns, for grouped
    encryptions `lo` of `x_lo` and `hi` of `x_hi` under `P₁ ≠ 0` and `P₂`, and drawn nonces
    `y = [y_r, y_x]`, provided neither `C_lo`, `C_hi` nor the commitments `Y_0`, `Y_1` is the
    identity (which `spec.verify` rejects). -/
theorem ZkSdk.BatchedGroupedValidity2.new_verify {T : Type}
    (inst : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ : Point) (t : State)
    (amount_lo amount_hi : T) (x_lo x_hi r_lo r_hi : Scalar) (y : Array Scalar 2#usize)
    -- The amounts as scalars.
    (hx_lo : inst.into amount_lo = ok x_lo) (hx_hi : inst.into amount_hi = ok x_hi)
    -- `spec.completeness`'s hypotheses.
    (hP₁ : P₁ ≠ 0) (hC_lo : commit x_lo r_lo ≠ 0) (hC_hi : commit x_hi r_hi ≠ 0)
    (hY₀ : y.val[0]! • H + y.val[1]! • G ≠ 0) (hy_r : y.val[0]! ≠ 0)
    -- The nonces `random_nonces` draws.
    (hrand : rust_extraction.random_nonces 2#usize = ok y) :
    let lo : rust_extraction.GroupedElGamalCiphertext 2#usize :=
      ⟨(encrypt P₁ x_lo r_lo).1,
        Array.make 2#usize [(encrypt P₁ x_lo r_lo).2, (encrypt P₂ x_lo r_lo).2]⟩
    let hi : rust_extraction.GroupedElGamalCiphertext 2#usize :=
      ⟨(encrypt P₁ x_hi r_hi).1,
        Array.make 2#usize [(encrypt P₁ x_hi r_hi).2, (encrypt P₂ x_hi r_hi).2]⟩
    ∃ proof t₁, rust_extraction.new inst P₁ P₂ lo hi amount_lo amount_hi r_lo r_hi t =
        ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof P₁ P₂ lo hi t = ok (.Ok (), t₂) := by
  intro lo hi
  simp only [new_eq_prove (hx_lo := hx_lo) (hx_hi := hx_hi), hrand, bind_ok]
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify ..).mpr ⟨_, _, _, decompress_compress _,
    decompress_compress _, decompress_compress _, ?_⟩⟩
  convert spec.completeness t P₁ P₂ x_lo r_lo x_hi r_hi y.val[0]! y.val[1]! hP₁ hC_lo hC_hi hY₀
    hy_r using 2 <;> (ext i; fin_cases i <;> rfl)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.BatchedGroupedValidity2.verify_eq_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.BatchedGroupedValidity2.verify_eq_verify

/--
info: 'ZkSdk.BatchedGroupedValidity2.verify_total' depends on axioms: [propext,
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
#print axioms ZkSdk.BatchedGroupedValidity2.verify_total

/--
info: 'ZkSdk.BatchedGroupedValidity2.new_eq_prove' depends on axioms: [propext,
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
#print axioms ZkSdk.BatchedGroupedValidity2.new_eq_prove

/--
info: 'ZkSdk.BatchedGroupedValidity2.new_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.BatchedGroupedValidity2.new_verify
