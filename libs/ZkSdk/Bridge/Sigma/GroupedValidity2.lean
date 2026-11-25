/-
`Bridge/Sigma/GroupedValidity2.lean` - the extracted grouped ciphertext validity proof with two
handles against `Spec/Sigma/GroupedValidity2.lean`. Per proof, built by the lakefile glob, not
imported from `libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `GroupedCiphertext2HandlesValidityProof::verify` is equivalent to
the spec's `verify`. The Rust proof holds `Y_0`, `Y_1`, `Y_2` as compressed bytes and rejects any
that do not decompress; the spec's proof holds the decompressed points.

`hash_context_eq`: the challenges are bound to the grouped ciphertext the verifier is given:
`GroupedElGamalCiphertext::to_bytes` is the concatenated encodings `C ‖ D₁ ‖ D₂`
(`grouped_ciphertext_to_bytes`).

`new_eq_prove`: the Rust `GroupedCiphertext2HandlesValidityProof::new` is the spec's
`protocol.prove`, on the two nonces of `random_nonces` (opaque randomness, `sigma-nonces.patch`).

A2.4 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- completeness is `new_verify`, the spec's `completeness` through both refinements.
-/
import ZkSdk.Bridge.Sigma.Common
import ZkSdk.Spec.Sigma.GroupedValidity2

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge.GroupedValidity2

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.grouped_ciphertext_validity.handles_2 (GroupedCiphertext2HandlesValidityProof)
export sigma_proofs.grouped_ciphertext_validity.handles_2.GroupedCiphertext2HandlesValidityProof
  (verify verify_direct new new_direct hash_context_into_transcript)
export encryption.grouped_elgamal (GroupedElGamalCiphertext)
export sigma_proofs (random_nonces)
end rust_extraction

namespace spec
export ZkSdk.GroupedValidity2 (protocol verify completeness)
end spec

/-! ### Context -/

/-- `expected_byte_length` for two handles: `(2 + 1)·32`. -/
theorem expected_byte_length_two :
    encryption.grouped_elgamal.GroupedElGamalCiphertext.expected_byte_length 2#usize =
      ok 96#usize := by
  -- Compute `2 + 1`, then `3·32`: neither overflows.
  have ha := Usize.checked_add_bv_spec 2#usize 1#usize
  rcases h1 : Usize.checked_add 2#usize 1#usize with _ | z
  · simp [h1] at ha; scalar_tac
  have hm := Usize.checked_mul_bv_spec z 32#usize
  rcases h2 : Usize.checked_mul z 32#usize with _ | z'
  · simp [h1, h2] at ha hm; scalar_tac
  simp [h1, h2] at ha hm
  simp [encryption.grouped_elgamal.GroupedElGamalCiphertext.expected_byte_length,
    encryption.grouped_elgamal.GroupedElGamalCiphertext.expected_byte_length.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    core.option.Option.and_then, core.option.Option.unwrap, solana_zk_sdk_pod.RISTRETTO_POINT_LEN,
    h1, h2, lift]
  scalar_tac

/-- `GroupedElGamalCiphertext::to_bytes` for two handles: the commitment's bytes, then each
    handle's. -/
theorem grouped_ciphertext_to_bytes
    (ct : rust_extraction.GroupedElGamalCiphertext 2#usize) (D₁ D₂ : Point)
    (hD : ct.handles.val = [D₁, D₂]) :
    ct.to_bytes = ok (alloc.vec.Vec.from
      ((pointBytes ct.commitment ++ pointBytes D₁ ++ pointBytes D₂).map u8)
      (by simp [pointBytes, cpBytes, CompressedPoint.length_eq]; scalar_tac)) := by
  simp only [encryption.grouped_elgamal.GroupedElGamalCiphertext.to_bytes,
    expected_byte_length_two, bind_ok]
  simp [encryption.pedersen.PedersenCommitment.to_bytes,
    curve25519_dalek.ristretto.RistrettoPoint.compress, alloc.vec.Vec.extend_from_slice,
    core.slice.Slice.iter, alloc.vec.Vec.with_capacity, clone_u8,
    curve25519_dalek.ristretto.CompressedRistretto.to_bytes, liftFun1, lift, Array.to_slice,
    cpArray, arrayOf]
  unfold encryption.grouped_elgamal.GroupedElGamalCiphertext.to_bytes_loop
  have h64 : 64 ≤ Usize.max := by scalar_tac
  have h96 : 96 ≤ Usize.max := by scalar_tac
  -- Run the loop: one iteration per handle, then the exit.
  iterate 3
    rw [loop]
    simp [CompressedPoint.length_eq, h64, h96,
      encryption.grouped_elgamal.GroupedElGamalCiphertext.to_bytes_loop.body,
      core.slice.iter.IteratorSliceIter.next, hD, encryption.elgamal.DecryptHandle.to_bytes,
      curve25519_dalek.ristretto.RistrettoPoint.compress, alloc.vec.Vec.extend_from_slice,
      curve25519_dalek.ristretto.CompressedRistretto.to_bytes, clone_u8, liftFun1, lift,
      Array.to_slice, cpArray, arrayOf]
  rfl

open ZkSdk.Bridge.Encode in
/-- `hash_context_into_transcript` absorbs `P₁`, `P₂`, then `C ‖ D₁ ‖ D₂`. -/
theorem hash_context_eq (P₁ P₂ : Point)
    (ct : rust_extraction.GroupedElGamalCiphertext 2#usize) (D₁ D₂ : Point)
    (hD : ct.handles.val = [D₁, D₂]) (t : State) :
    rust_extraction.hash_context_into_transcript P₁ P₂ ct t =
      ok (absorb (absorb (absorb t b!"first-pubkey" (pointBytes P₁)) b!"second-pubkey"
        (pointBytes P₂)) b!"grouped-ciphertext"
        (pointBytes ct.commitment ++ pointBytes D₁ ++ pointBytes D₂)) := by
  simp [rust_extraction.hash_context_into_transcript, grouped_ciphertext_to_bytes ct D₁ D₂ hD,
    alloc.vec.Vec.deref, bytesOf_append]

/-! ### The spec's challenges -/

/-- `c` is drawn after `P₁`, `P₂`, `C ‖ D₁ ‖ D₂`, the domain separator, `Y_0`, `Y_1` and
    `Y_2`. -/
theorem challengeC_eq (t : State) (P₁ P₂ C D₁ D₂ : Point) (Y : PointVec 3) :
    spec.protocol.challengeC t ![P₁, P₂, C, D₁, D₂] Y =
      challengeScalar (appendPoint (appendPoint (appendPoint (validitySep
        (absorb (absorb (absorb t b!"first-pubkey" (pointBytes P₁)) b!"second-pubkey"
          (pointBytes P₂)) b!"grouped-ciphertext" (pointBytes C ++ pointBytes D₁ ++ pointBytes D₂))
        2) b!"Y_0" (compress (Y 0))) b!"Y_1" (compress (Y 1))) b!"Y_2" (compress (Y 2))) b!"c" := by
  simp [Protocol.challengeC, spec.protocol, validitySep, List.finRange_succ]

/-- `w` is drawn after `c`, `z_r` and `z_x`. -/
theorem challengeCAndW_eq (t : State) (X : PointVec 5) (Y : PointVec 3) (z : ScalarVec 2) :
    spec.protocol.challengeCAndW t X Y z =
      ((spec.protocol.challengeC t X Y).1,
        challengeScalar (appendScalar (appendScalar (spec.protocol.challengeC t X Y).2
          b!"z_r" (z 0)) b!"z_x" (z 1)) b!"w") :=
  rfl

/-! ### The batched check -/

/-- The spec's batched check is the sdk's ten-term `vartime_multiscalar_mul`. -/
theorem batch_eq (P₁ P₂ C D₁ D₂ : Point) (Y : PointVec 3) (c w z_r z_x : Scalar) :
    batch w (spec.protocol.lhs ![P₁, P₂, C, D₁, D₂] ![z_r, z_x] -
        (c • spec.protocol.rhs ![P₁, P₂, C, D₁, D₂] + Y)) =
      msm [z_r, z_x, -c, -1, w * z_r, -w * c, -w, w * w * z_r, -(w * w) * c, -(w * w)]
        [H, G, C, Y 0, P₁, D₁, Y 1, P₂, D₂, Y 2] := by
  simp [batch, Fin.sum_univ_three, msm, spec.protocol, Matrix.vecHead, Matrix.vecTail]
  module

end ZkSdk.Bridge.GroupedValidity2

open ZkSdk.Bridge.GroupedValidity2

/-! ### A2.4 -/

-- Unfold the model (`Bridge/Sigma/Common.lean`), and this proof's error conversions and
-- handle reads.
open ZkSdk.Bridge.Unfold
attribute [local simp]
  sigma_proofs.errors.ValidityProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from
  sigma_proofs.errors.ValidityProofVerificationError.Insts.CoreConvertFromTranscriptError.from
  core.slice.Slice.first core.option.Option.unwrap core.slice.Slice.get Array.to_slice lift
-- Keep `challenge_scalar`'s pair explicit (`Model/TranscriptProtocol.lean`).
attribute [-simp] Prod.mk.eta

/-- A2.4, correctness: the Rust verifier accepts exactly when the commitments decompress and the
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.GroupedValidity2.verify_eq_verify
    (proof : rust_extraction.GroupedCiphertext2HandlesValidityProof)
    (P₁ P₂ : Point) (ct : rust_extraction.GroupedElGamalCiphertext 2#usize)
    (D₁ D₂ : Point) (hD : ct.handles.val = [D₁, D₂]) (t : State) :
    (∃ t', rust_extraction.verify proof P₁ P₂ ct t = ok (.Ok (), t')) ↔
      ∃ Y_0 Y_1 Y_2, decompress proof.Y_0 = some Y_0 ∧ decompress proof.Y_1 = some Y_1 ∧
        decompress proof.Y_2 = some Y_2 ∧
        spec.verify t ![P₁, P₂, ct.commitment, D₁, D₂]
          ⟨![Y_0, Y_1, Y_2], ![proof.z_r, proof.z_x]⟩ := by
  obtain ⟨c0, c1, c2, zr, zx⟩ := proof
  unfold rust_extraction.verify rust_extraction.verify_direct
  simp only [spec.verify, Protocol.verify, batch_eq, hash_context_eq P₁ P₂ ct D₁ D₂ hD]
  -- Reject an identity input: the guard fails both sides.
  by_cases hX : P₁ = 0 ∨ ct.commitment = 0
  · rcases hX with h | h <;> simp [h]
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
    simp [*, decompress_compress, challengeCAndW_eq, challengeC_eq]
  split_ifs <;> simp_all [isIdentity_compress]

/-- A2.4, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.GroupedValidity2.verify_total
    (proof : rust_extraction.GroupedCiphertext2HandlesValidityProof)
    (P₁ P₂ : Point) (ct : rust_extraction.GroupedElGamalCiphertext 2#usize)
    (D₁ D₂ : Point) (hD : ct.handles.val = [D₁, D₂]) (t : State) :
    ∃ r t', rust_extraction.verify proof P₁ P₂ ct t = ok (r, t') := by
  unfold rust_extraction.verify rust_extraction.verify_direct
  simp only [hash_context_eq P₁ P₂ ct D₁ D₂ hD]
  -- Return `Err` on an identity input.
  by_cases hX : P₁ = 0 ∨ ct.commitment = 0
  · rcases hX with h | h <;> simp [h]
  simp only [not_or] at hX
  simp [hX, hD]
  -- Return `Err` on identity commitment bytes or a commitment that does not decompress.
  cases decompress proof.Y_0 <;> cases decompress proof.Y_1 <;> cases decompress proof.Y_2 <;>
    split_ifs <;> simp
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.4, refinement: `GroupedCiphertext2HandlesValidityProof::new` is the spec's honest proof
    `spec.protocol.prove`, compressed, on the nonces `y` drawn by `random_nonces`. -/
theorem ZkSdk.GroupedValidity2.new_eq_prove {T : Type}
    (inst : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ : Point)
    (ct : rust_extraction.GroupedElGamalCiphertext 2#usize) (D₁ D₂ : Point)
    (hD : ct.handles.val = [D₁, D₂]) (amount : T) (x r : Scalar)
    -- The amount as a scalar.
    (hx : inst.into amount = ok x) (t : State) :
    rust_extraction.new inst P₁ P₂ ct amount r t =
      (do let y ← rust_extraction.random_nonces 2#usize
          let X := ![P₁, P₂, ct.commitment, D₁, D₂]
          let π := spec.protocol.prove t X ![r, x] ![y.val[0]!, y.val[1]!]
          ok (⟨compress (π.Y 0), compress (π.Y 1), compress (π.Y 2), π.z 0, π.z 1⟩,
            (spec.protocol.challengeCAndW t X π.Y π.z).2.2)) := by
  unfold rust_extraction.new rust_extraction.new_direct
  -- Unfold the spec prover, rewriting its transcript before `spec.protocol` is unfolded.
  simp only [Protocol.prove, challengeCAndW_eq, challengeC_eq]
  -- Unfold the Rust prover, reading the two nonces out of the drawn array.
  simp [hash_context_eq P₁ P₂ ct D₁ D₂ hD, hx, Array.index_usize, msm, spec.protocol]

open ZkSdk.Pedersen ZkSdk.ElGamal in
/-- A2.4, completeness on the Rust: the sdk accepts the proof its `new` returns, for a grouped
    encryption of `x` under `P₁ ≠ 0` and `P₂` with one randomness `r`, and drawn nonces
    `y = [y_r, y_x]`, provided neither `C` nor the commitments `Y_0`, `Y_1` is the identity
    (which `spec.verify` rejects). -/
theorem ZkSdk.GroupedValidity2.new_verify {T : Type}
    (inst : core.convert.Into T curve25519_dalek.scalar.Scalar) (P₁ P₂ : Point) (t : State)
    (amount : T) (x r : Scalar) (y : Array Scalar 2#usize)
    -- The amount as a scalar.
    (hx : inst.into amount = ok x)
    -- `spec.completeness`'s hypotheses.
    (hP₁ : P₁ ≠ 0) (hC : commit x r ≠ 0) (hY₀ : y.val[0]! • H + y.val[1]! • G ≠ 0)
    (hy_r : y.val[0]! ≠ 0)
    -- The nonces `random_nonces` draws.
    (hrand : rust_extraction.random_nonces 2#usize = ok y) :
    let ct : rust_extraction.GroupedElGamalCiphertext 2#usize :=
      ⟨(encrypt P₁ x r).1, Array.make 2#usize [(encrypt P₁ x r).2, (encrypt P₂ x r).2]⟩
    ∃ proof t₁, rust_extraction.new inst P₁ P₂ ct amount r t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof P₁ P₂ ct t = ok (.Ok (), t₂) := by
  intro ct
  have hD : ct.handles.val = [(encrypt P₁ x r).2, (encrypt P₂ x r).2] := rfl
  simp only [new_eq_prove inst P₁ P₂ ct _ _ hD amount x r hx, hrand, bind_ok]
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify _ _ _ _ _ _ hD _).mpr ⟨_, _, _, decompress_compress _,
    decompress_compress _, decompress_compress _, ?_⟩⟩
  convert spec.completeness t P₁ P₂ x r y.val[0]! y.val[1]! hP₁ hC hY₀ hy_r using 2 <;>
    (ext i; fin_cases i <;> rfl)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.GroupedValidity2.verify_eq_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity2.verify_eq_verify

/--
info: 'ZkSdk.GroupedValidity2.verify_total' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity2.verify_total

/--
info: 'ZkSdk.GroupedValidity2.new_eq_prove' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity2.new_eq_prove

/--
info: 'ZkSdk.GroupedValidity2.new_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.GroupedValidity2.new_verify
