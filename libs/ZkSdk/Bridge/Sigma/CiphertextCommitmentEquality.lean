/-
`Bridge/Sigma/CiphertextCommitmentEquality.lean` - the extracted ciphertext-commitment equality
proof against `Spec/Sigma/CiphertextCommitmentEquality.lean`. Per proof, built by the lakefile
glob, not imported from `libs/ZkSdk.lean` (see there).

`verify_eq_verify`: the Rust `CiphertextCommitmentEqualityProof::verify` is equivalent to the
spec's `verify`. The Rust proof holds `Y_0`, `Y_1`, `Y_2` as compressed bytes and rejects any that
do not decompress; the spec's proof holds the decompressed points.

`new_eq_prove`: the Rust `CiphertextCommitmentEqualityProof::new` is the spec's `prove`,
on the three nonces of `random_nonces` (opaque randomness, `sigma-nonces.patch`): `new` draws
them, then runs `newWithNonces`.

`from_bytes_ok_iff`, `from_bytes_err`: `CiphertextCommitmentEqualityProof::from_bytes` returns
`Ok proof` exactly on its encoding `proofBytes proof`, else `Err Deserialization`.

A2.1 on the Rust:
- correctness is `verify_eq_verify`, with `verify_total` (no panic);
- deserialization is `from_bytes_ok_iff` and `from_bytes_err` (no panic);
- completeness holds with high probability only: the sdk accepts the proof of `new` if its nonces
  pass the commitment guard (`new_verify_of_commitmentGuard`), and rejects it with `Err` for some
  nonces (`new_verify_fails`), with probability `≤ 3/ℓ` for uniform nonces (`new_verify_prob`).
-/
import ZkSdk.Bridge.Sigma.Common
import ZkSdk.Spec.Sigma.CiphertextCommitmentEquality

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Transcript
open ZkSdk.Sigma

namespace ZkSdk.Bridge.CiphertextCommitmentEquality

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
export sigma_proofs.ciphertext_commitment_equality (CiphertextCommitmentEqualityProof)
export sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof
  (verify new hash_context_into_transcript from_bytes)
export encryption.elgamal (ElGamalCiphertext ElGamalKeypair)
export sigma_proofs (random_nonces)
end rust_extraction

namespace spec
export ZkSdk.CiphertextCommitmentEquality (labels protocol IsCiphertextCommitmentEqual context
  prove inputGuard commitmentGuard verify completeness_iff completeness_prob)
end spec

/-! ### Context -/

open ZkSdk.Bridge.Encode in
/-- `hash_context_into_transcript` is the spec's context absorption: `P`, then `C ‖ D`, then
    `C'`. -/
@[simp] theorem hash_context_eq (P : Point) (ct : rust_extraction.ElGamalCiphertext)
    (C' : Point) (t : State) :
    rust_extraction.hash_context_into_transcript P ct C' t =
      ok (absorbContext spec.context ![P, ct.commitment, ct.handle, C'] t) := by
  simp [rust_extraction.hash_context_into_transcript, absorbContext, spec.context]

/-! ### The batched check -/

/-- The spec's batched check is the sdk's eleven-term `vartime_multiscalar_mul`. -/
theorem batch_eq (P C D C' : Point) (Y : PointVec 3) (c w z_s z_x z_r : Scalar) :
    batch w (spec.protocol.lhs ![P, C, D, C'] ![z_s, z_x, z_r] -
        (c • spec.protocol.rhs ![P, C, D, C'] + Y)) =
      msm [z_s, -c, -1, w * z_x, w * z_s, -w * c, -w, w * w * z_x, w * w * z_r, -(w * w) * c,
        -(w * w)] [P, H, Y 0, G, D, C, Y 1, G, H, C', Y 2] := by
  simp [batch, Fin.sum_univ_three, msm, spec.protocol, Matrix.vecHead, Matrix.vecTail]
  module

/-! ### Instance and witness -/

/-- The spec's instance `X = [P, C, D, C']` from `new`'s arguments. -/
def instanceOf (kp : rust_extraction.ElGamalKeypair) (ct : rust_extraction.ElGamalCiphertext)
    (C' : Point) : PointVec 4 :=
  ![kp.public, ct.commitment, ct.handle, C']

/-- The spec's witness `s = [s, x, r]` from `new`'s arguments. -/
def witnessOf (kp : rust_extraction.ElGamalKeypair) (amount : Std.U64) (r : Scalar) : ScalarVec 3 :=
  ![kp.secret, ofNat amount.val, r]

/-! ### Deserialization -/

/-- A proof's encoding, as `to_bytes` writes it: `Y_0 ‖ Y_1 ‖ Y_2 ‖ z_s ‖ z_x ‖ z_r`, 32 bytes
    each, the scalars canonical. -/
def proofBytes (proof : rust_extraction.CiphertextCommitmentEqualityProof) : Bytes :=
  cpBytes proof.Y_0 ++ cpBytes proof.Y_1 ++ cpBytes proof.Y_2 ++ scalarBytes proof.z_s ++
    scalarBytes proof.z_x ++ scalarBytes proof.z_r

theorem proof_len :
    sigma_proofs.ciphertext_commitment_equality.CIPHERTEXT_COMMITMENT_EQUALITY_PROOF_LEN =
      ok 192#usize := by
  have h : 192 < 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [h]
  unfold sigma_proofs.ciphertext_commitment_equality.CIPHERTEXT_COMMITMENT_EQUALITY_PROOF_LEN
  simp [solana_zk_sdk_pod.UNIT_LEN, HMul.hMul, UScalar.mul, UScalar.tryMk, UScalar.tryMkOpt,
    Result.ofOption, show Mul.mul 32 6 = 192 from rfl, h]

theorem from_bytes_of_length_ne {b : Slice Std.U8} (hb : b.val.length ≠ 192) :
    rust_extraction.from_bytes b = ok (.Err .Deserialization) := by
  unfold rust_extraction.from_bytes
  simp [Slice.len, proof_len, hb, core.convert.IntoFrom.into,
    sigma_proofs.errors.EqualityProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from]

theorem exists_chunks {l : List Std.U8} (hl : l.length = 192) :
    ∃ l0 l1 l2 l3 l4 l5 : List Std.U8, l0.length = 32 ∧ l1.length = 32 ∧ l2.length = 32 ∧
      l3.length = 32 ∧ l4.length = 32 ∧ l5.length = 32 ∧
      l = l0 ++ (l1 ++ (l2 ++ (l3 ++ (l4 ++ l5)))) := by
  have h (m : Nat) : (l.drop m).take 32 ++ l.drop (m + 32) = l.drop m := by
    rw [← List.drop_drop, List.take_append_drop]
  refine ⟨l.take 32, (l.drop 32).take 32, (l.drop 64).take 32, (l.drop 96).take 32,
    (l.drop 128).take 32, l.drop 160, ?_⟩
  simp [h, hl]

/-- On six 32-byte chunks, `from_bytes` reads three compressed points, then three scalars, and
    returns `Err` unless each scalar's value is below `ell`. -/
theorem from_bytes_chunks {b : Slice Std.U8} {l0 l1 l2 l3 l4 l5 : List Std.U8}
    (h0 : l0.length = 32) (h1 : l1.length = 32) (h2 : l2.length = 32) (h3 : l3.length = 32)
    (h4 : l4.length = 32) (h5 : l5.length = 32)
    (hb : b.val = l0 ++ (l1 ++ (l2 ++ (l3 ++ (l4 ++ l5))))) :
    rust_extraction.from_bytes b =
      ok (if leNat (bytesOf l3) < ell ∧ leNat (bytesOf l4) < ell ∧ leNat (bytesOf l5) < ell then
          .Ok ⟨⟨bytesOf l0, by simp [h0]⟩, ⟨bytesOf l1, by simp [h1]⟩, ⟨bytesOf l2, by simp [h2]⟩,
            ofNat (leNat (bytesOf l3)), ofNat (leNat (bytesOf l4)), ofNat (leNat (bytesOf l5))⟩
        else .Err .Deserialization) := by
  rw [← Slice.val_from b b.property]
  simp only [hb]
  unfold rust_extraction.from_bytes
  by_cases c3 : leNat (bytesOf l3) < ell <;> by_cases c4 : leNat (bytesOf l4) < ell <;>
    by_cases c5 : leNat (bytesOf l5) < ell <;>
    simp [c3, c4, c5, Slice.len, proof_len, h0, h1, h2, h3, h4, h5, solana_zk_sdk_pod.UNIT_LEN,
      core.slice.Slice.chunks, chunks_next_append, chunks_next_last,
      ristretto_point_from_optional_slice_some, canonical_scalar_from_optional_slice_some,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      sigma_proofs.errors.EqualityProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from]

end ZkSdk.Bridge.CiphertextCommitmentEquality

open ZkSdk.Bridge.CiphertextCommitmentEquality

/-! ### A2.1 -/

-- Unfold the model (`Bridge/Sigma/Common.lean`), and this proof's error conversions and
-- domain separator.
open ZkSdk.Bridge.Unfold
attribute [local simp]
  sigma_proofs.errors.EqualityProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from
  sigma_proofs.errors.EqualityProofVerificationError.Insts.CoreConvertFromTranscriptError.from
  ciphertextCommitmentEqualitySep
-- Keep `challenge_scalar`'s pair explicit (`Model/TranscriptProtocol.lean`).
attribute [-simp] Prod.mk.eta

/-- A2.1, correctness: the Rust verifier accepts exactly when the commitments decompress and the
    spec verifier `spec.verify` accepts. -/
theorem ZkSdk.CiphertextCommitmentEquality.verify_eq_verify
    (proof : rust_extraction.CiphertextCommitmentEqualityProof)
    (P : Point) (ct : rust_extraction.ElGamalCiphertext) (C' : Point) (t : State) :
    (∃ t', rust_extraction.verify proof P ct C' t = ok (.Ok (), t')) ↔
      ∃ Y_0 Y_1 Y_2, decompress proof.Y_0 = some Y_0 ∧ decompress proof.Y_1 = some Y_1 ∧
        decompress proof.Y_2 = some Y_2 ∧
        spec.verify t ![P, ct.commitment, ct.handle, C'] ⟨![Y_0, Y_1, Y_2],
          ![proof.z_s, proof.z_x, proof.z_r]⟩ := by
  obtain ⟨c0, c1, c2, zs, zx, zr⟩ := proof
  unfold rust_extraction.verify
  simp only [spec.verify, spec.inputGuard, spec.commitmentGuard, Protocol.verify, batch_eq,
    and_assoc]
  -- Reject an identity input: the guard fails both sides.
  by_cases hX : P = 0 ∨ ct.commitment = 0 ∨ ct.handle = 0 ∨ C' = 0
  · rcases hX with h | h | h | h <;> simp [h]
  simp only [not_or] at hX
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
    simp [*, decompress_compress, spec.protocol, spec.labels]
  split_ifs <;> simp_all [isIdentity_compress]

/-- A2.1, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when a commitment does not decompress or `spec.verify` rejects. -/
theorem ZkSdk.CiphertextCommitmentEquality.verify_total
    (proof : rust_extraction.CiphertextCommitmentEqualityProof)
    (P : Point) (ct : rust_extraction.ElGamalCiphertext) (C' : Point) (t : State) :
    ∃ r t', rust_extraction.verify proof P ct C' t = ok (r, t') := by
  obtain ⟨c0, c1, c2, zs, zx, zr⟩ := proof
  unfold rust_extraction.verify
  -- Return `Err` on an identity input.
  by_cases hX : P = 0 ∨ ct.commitment = 0 ∨ ct.handle = 0 ∨ C' = 0
  · rcases hX with h | h | h | h <;> simp [h]
  simp only [not_or] at hX
  simp [hX]
  -- Return `Err` on identity commitment bytes or a commitment that does not decompress.
  cases decompress c0 <;> cases decompress c1 <;> cases decompress c2 <;> split_ifs <;> simp
  -- The batched check passes or fails.
  split_ifs <;> simp

/-- A2.1, deserialization: `CiphertextCommitmentEqualityProof::from_bytes` returns `Ok proof`
    exactly on `proof`'s encoding. -/
theorem ZkSdk.CiphertextCommitmentEquality.from_bytes_ok_iff (b : Slice Std.U8)
    (proof : rust_extraction.CiphertextCommitmentEqualityProof) :
    rust_extraction.from_bytes b = ok (.Ok proof) ↔ bytesOf b.val = proofBytes proof := by
  by_cases hl : b.val.length = 192
  · obtain ⟨l0, l1, l2, l3, l4, l5, h0, h1, h2, h3, h4, h5, hb⟩ := exists_chunks hl
    obtain ⟨c0, c1, c2, zs, zx, zr⟩ := proof
    rw [from_bytes_chunks h0 h1 h2 h3 h4 h5 hb, hb]
    split_ifs <;> simp [proofBytes, bytesOf_append, List.append_eq_append_iff_of_size_eq_left,
      Bridge.eq_scalarBytes_iff, h0, h1, h2, h3, h4, h5, cpBytes, CompressedPoint.length_eq,
      scalarBytes_length, CompressedPoint.ext_iff] <;> tauto
  · rw [from_bytes_of_length_ne hl]
    simpa using fun h => hl (by
      simpa [proofBytes, cpBytes, CompressedPoint.length_eq, scalarBytes_length] using
        congrArg List.length h)

/-- A2.1, deserialization: `from_bytes` returns `Err Deserialization` on bytes that encode no
    proof; with `from_bytes_ok_iff`, it never panics. -/
theorem ZkSdk.CiphertextCommitmentEquality.from_bytes_err (b : Slice Std.U8)
    (h : ∀ proof, bytesOf b.val ≠ proofBytes proof) :
    rust_extraction.from_bytes b = ok (.Err .Deserialization) := by
  by_cases hl : b.val.length = 192
  · obtain ⟨l0, l1, l2, l3, l4, l5, h0, h1, h2, h3, h4, h5, hb⟩ := exists_chunks hl
    have hc := from_bytes_chunks h0 h1 h2 h3 h4 h5 hb
    split_ifs at hc
    exacts [absurd ((from_bytes_ok_iff b _).mp hc) (h _), hc]
  · exact from_bytes_of_length_ne hl

/-- The spec's honest proof on the nonces `y`, compressed: `CiphertextCommitmentEqualityProof::new`
    after its nonce draw (`new_eq_prove`). -/
noncomputable def ZkSdk.CiphertextCommitmentEquality.newWithNonces
    (kp : rust_extraction.ElGamalKeypair) (ct : rust_extraction.ElGamalCiphertext) (C' : Point)
    (r : Scalar) (amount : Std.U64) (t : State) (y : ScalarVec 3) :
    Result (rust_extraction.CiphertextCommitmentEqualityProof × State) :=
  let X := instanceOf kp ct C'
  let π := spec.prove t X (witnessOf kp amount r) y
  ok (⟨compress (π.Y 0), compress (π.Y 1), compress (π.Y 2), π.z 0, π.z 1, π.z 2⟩,
    (spec.protocol.challengeCAndW (absorbContext spec.context X t) π.Y π.z).2.2)

/-- A2.1, refinement: `CiphertextCommitmentEqualityProof::new` is the spec's honest proof
    `spec.prove`, compressed, on the nonces `y` drawn by `random_nonces` (`newWithNonces y`). -/
theorem ZkSdk.CiphertextCommitmentEquality.new_eq_prove (kp : rust_extraction.ElGamalKeypair)
    (ct : rust_extraction.ElGamalCiphertext) (C' : Point) (r : Scalar) (amount : Std.U64)
    (t : State) :
    rust_extraction.new kp ct C' r amount t =
      (do let y ← rust_extraction.random_nonces 3#usize
          newWithNonces kp ct C' r amount t ![y.val[0]!, y.val[1]!, y.val[2]!]) := by
  unfold rust_extraction.new
  -- Unfold both provers, reading the three nonces out of the drawn array.
  simp [Array.index_usize, msm, newWithNonces, instanceOf, witnessOf, spec.prove, spec.protocol,
    spec.labels]

/-- A2.1, completeness under the commitment guard on the Rust: for an honest input passing the
    input guard, if the nonces `random_nonces` draws pass the commitment guard, the sdk accepts
    the proof of `new`. -/
theorem ZkSdk.CiphertextCommitmentEquality.new_verify_of_commitmentGuard
    (kp : rust_extraction.ElGamalKeypair) (ct : rust_extraction.ElGamalCiphertext) (C' : Point)
    (r : Scalar) (amount : Std.U64) (t : State) (y : Array Scalar 3#usize)
    -- The witness satisfies the constraints: `s` is the key of `P`, `(C, D)` decrypts to
    -- `amount·G` under `s` and `C'` commits to `amount` with opening `r`.
    (h : spec.IsCiphertextCommitmentEqual (instanceOf kp ct C') (witnessOf kp amount r))
    -- The input and commitment guards.
    (hX : spec.inputGuard (instanceOf kp ct C'))
    (hY : spec.commitmentGuard (spec.prove t (instanceOf kp ct C') (witnessOf kp amount r)
      ![y.val[0]!, y.val[1]!, y.val[2]!]))
    -- The nonces `random_nonces` draws.
    (hrand : rust_extraction.random_nonces 3#usize = ok y) :
    ∃ proof t₁, rust_extraction.new kp ct C' r amount t = ok (proof, t₁) ∧
      ∃ t₂, rust_extraction.verify proof kp.public ct C' t = ok (.Ok (), t₂) := by
  simp only [new_eq_prove, hrand, bind_ok]
  -- The commitments decompress: `decompress (compress Y) = some Y`.
  refine ⟨_, _, rfl, (verify_eq_verify ..).mpr ⟨_, _, _, decompress_compress _,
    decompress_compress _, decompress_compress _, ?_⟩⟩
  convert (spec.completeness_iff t _ _ _ h hX).mpr hY using 2 <;> (ext i; fin_cases i <;> rfl)

/-- A2.1, completeness on the Rust is not perfect: for every input, honest ones included, if
    `random_nonces` draws `y = 0`, the sdk rejects the proof of `new` with `Err`. -/
theorem ZkSdk.CiphertextCommitmentEquality.new_verify_fails
    (kp : rust_extraction.ElGamalKeypair) (ct : rust_extraction.ElGamalCiphertext) (C' : Point)
    (r : Scalar) (amount : Std.U64) (t : State)
    -- `random_nonces` draws `y = 0`.
    (hrand : rust_extraction.random_nonces 3#usize = ok (Array.make 3#usize [0, 0, 0])) :
    ∃ proof t₁, rust_extraction.new kp ct C' r amount t = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof kp.public ct C' t = ok (.Err e, t₂) := by
  simp only [new_eq_prove, hrand, bind_ok]
  -- `verify` returns `Err`, or `Ok` (`verify_total`), which the commitment guard rules out.
  refine ⟨_, _, rfl, Bridge.err_of_not_ok (verify_total ..) fun hv => ?_⟩
  -- `Ok` gives `spec.verify`, whose commitment guard needs `Y_0 = y_s·P ≠ 0`; but `y_s = 0`.
  obtain ⟨_, _, _, h0, -, -, hv'⟩ := (verify_eq_verify ..).mp hv
  cases (decompress_compress _).symm.trans h0
  exact hv'.2.1.1 (by simp [spec.prove, Protocol.prove, spec.protocol])

open scoped ENNReal in
/-- A2.1, completeness with high probability on the Rust: for an honest input passing the input
    guard, the sdk rejects the proof of `new` with `Err` with probability `≤ 3/ℓ`, if
    `random_nonces` draws uniformly (trusted base: the nonces of `random_nonces` are uniform).
    As `new` returns and `verify` never panics (`verify_total`), the sdk accepts with probability
    `≥ 1 - 3/ℓ`. -/
theorem ZkSdk.CiphertextCommitmentEquality.new_verify_prob
    (kp : rust_extraction.ElGamalKeypair) (ct : rust_extraction.ElGamalCiphertext) (C' : Point)
    (r : Scalar) (amount : Std.U64) (t : State)
    -- The witness satisfies the constraints, and the input guard holds.
    (h : spec.IsCiphertextCommitmentEqual (instanceOf kp ct C') (witnessOf kp amount r))
    (hX : spec.inputGuard (instanceOf kp ct C')) :
    -- `Pr_{y uniform} [verify (newWithNonces y) = Err] ≤ 3/ℓ`.
    uniformNonces 3 {y | ∃ proof t₁, newWithNonces kp ct C' r amount t y = ok (proof, t₁) ∧
      ∃ e t₂, rust_extraction.verify proof kp.public ct C' t = ok (.Err e, t₂)} ≤
      3 / (ell : ℝ≥0∞) := by
  -- A rejected proof fails `spec.verify` (`verify_eq_verify`), which happens with probability
  -- `≤ 3/ℓ` (`spec.completeness_prob`).
  refine le_trans (MeasureTheory.measure_mono ?_) (spec.completeness_prob t _ _ h hX)
  refine Bridge.err_subset fun y hok => ⟨_, _, rfl, ?_⟩
  -- The proof decompresses, so `spec.verify` makes the sdk return `Ok`.
  exact (verify_eq_verify ..).mpr ⟨_, _, _, decompress_compress _, decompress_compress _,
    decompress_compress _, by convert hok using 2 <;> (ext i; fin_cases i <;> rfl)⟩

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.CiphertextCommitmentEquality.verify_eq_verify' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCommitmentEquality.verify_eq_verify

/--
info: 'ZkSdk.CiphertextCommitmentEquality.verify_total' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCommitmentEquality.verify_total

/--
info: 'ZkSdk.CiphertextCommitmentEquality.from_bytes_ok_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 cpFromSlice,
 cpFromSlice_spec,
 ell_prime]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.CiphertextCommitmentEquality.from_bytes_ok_iff

/--
info: 'ZkSdk.CiphertextCommitmentEquality.from_bytes_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 cpFromSlice,
 cpFromSlice_spec,
 ell_prime]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.CiphertextCommitmentEquality.from_bytes_err

/--
info: 'ZkSdk.CiphertextCommitmentEquality.new_eq_prove' depends on axioms: [propext,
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
#print axioms ZkSdk.CiphertextCommitmentEquality.new_eq_prove

/--
info: 'ZkSdk.CiphertextCommitmentEquality.new_verify_of_commitmentGuard' depends on axioms:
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
#print axioms ZkSdk.CiphertextCommitmentEquality.new_verify_of_commitmentGuard

/--
info: 'ZkSdk.CiphertextCommitmentEquality.new_verify_fails' depends on axioms:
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
#print axioms ZkSdk.CiphertextCommitmentEquality.new_verify_fails

/--
info: 'ZkSdk.CiphertextCommitmentEquality.new_verify_prob' depends on axioms:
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
#print axioms ZkSdk.CiphertextCommitmentEquality.new_verify_prob
