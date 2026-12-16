/-
`Bridge/Sigma/Common.lean` - what the sigma bridges share, over the one `Sigma` model. Built by
the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).

- `multiscalar_mul_array`, `vartime_multiscalar_mul_array`: dalek's multiscalar multiplications
  over two arrays are the interface's `msm`; their `_blanket` variants, with the scalars passed by
  value (`Borrow::Blanket`);
- `ciphertext_to_bytes`: `ElGamalCiphertext::to_bytes` is the commitment's bytes, then the handle's;
- `grouped_ciphertext_to_bytes`: `GroupedElGamalCiphertext::to_bytes` is the commitment's bytes,
  then each handle's; the bridges read a handle as `ct.handles.val[i]!` (`Inhabited Point`);
- `labels`: the extracted labels are the spec's;
- `decompress_compressedZero`, `decompress_cases`: the cases of decompressing a commitment's bytes;
- `chunks_next_*`, `*_from_optional_slice_some`, `eq_scalarBytes_iff`: a proof's `from_bytes`,
  one 32-byte chunk at a time;
- `err_of_not_ok`, `err_subset`: the steps of each `new_verify_fails` and `new_verify_prob`;
- `open ZkSdk.Bridge.Encode`: unfolds the model's encodings in each bridge's `hash_context_eq`;
- `open ZkSdk.Bridge.Unfold`: unfolds the model's getters, arithmetic, trait shims, conversions and
  labels, the spec's `validateAndAppendPoint` and `Protocol`'s prover and challenges, in the proofs
  of `verify` and `new`; each bridge adds its proof's error conversions and separator;
- `open ZkSdk.Bridge.Validity`: those of the validity proofs (A2.4-A2.6), with their handle reads
  and A2.6's batching arithmetic.

A bridge's own lemmas go in `ZkSdk.Bridge.<Proof>`, so that the bridges can be imported together.
-/
import ZkSdk.Model.Sigma.Funs
import ZkSdk.Spec.Sigma.Protocol

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model ZkSdk.Sigma

namespace ZkSdk.Bridge

/-! ### Multiscalar multiplications -/

/-- `multiscalar_mul_arrays` on the model's instances. -/
@[simp] theorem multiscalar_mul_array {n : Usize} (ss : Array Scalar n)
    (ps : Array Point n) :
    curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _)
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _) ss ps = ok (msm ss.val ps.val) :=
  multiscalar_mul_arrays _ _ _ _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl
    ss ps

/-- `vartime_multiscalar_mul` over two arrays of one length is the interface's `msm`. -/
@[simp] theorem vartime_multiscalar_mul_array {n : Usize} (ss : Array Scalar n)
    (ps : Array Point n) :
    curve25519_dalek.traits.VartimeMultiscalarMul.vartime_multiscalar_mul.default
      curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsVartimeMultiscalarMulRistrettoPoint
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _)
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _)
      curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreCloneClone ss ps =
      ok (msm ss.val ps.val) := by
  simp only [curve25519_dalek.traits.VartimeMultiscalarMul.vartime_multiscalar_mul.default,
    Shared0T.Insts.CoreBorrowBorrow, Shared0T.Insts.CoreBorrowBorrow.borrow,
    collect_array (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n) (fun _ => rfl)
      (fun _ => rfl) ps, bind_ok]
  rw [optional_multiscalar_mul_some (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
    { borrow := ok } (fun _ => rfl) (fun _ => rfl) rfl ss ps.val (by simp [ps.property]), bind_ok]

/-- `multiscalar_mul_array`, with the scalars passed by value (`Borrow::Blanket`): the same by
    definition. -/
@[simp] theorem multiscalar_mul_array_blanket {n : Usize} (ss : Array Scalar n)
    (ps : Array Point n) :
    curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (core.borrow.Borrow.Blanket _)
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _) ss ps = ok (msm ss.val ps.val) :=
  multiscalar_mul_array ss ps

/-- `vartime_multiscalar_mul_array`, with the scalars passed by value (`Borrow::Blanket`): the
    same by definition. -/
@[simp] theorem vartime_multiscalar_mul_array_blanket {n : Usize} (ss : Array Scalar n)
    (ps : Array Point n) :
    curve25519_dalek.traits.VartimeMultiscalarMul.vartime_multiscalar_mul.default
      curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsVartimeMultiscalarMulRistrettoPoint
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (core.borrow.Borrow.Blanket _)
      (Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter _ n)
      (Shared0T.Insts.CoreBorrowBorrow _)
      curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreCloneClone ss ps =
      ok (msm ss.val ps.val) :=
  vartime_multiscalar_mul_array ss ps

/-! ### Encodings -/

/-- `ElGamalCiphertext::to_bytes`: the commitment's bytes, then the handle's. -/
theorem ciphertext_to_bytes (ct : encryption.elgamal.ElGamalCiphertext) :
    ct.to_bytes = ok (arrayOf (pointBytes ct.commitment ++ pointBytes ct.handle)
      (by simp [pointBytes, cpBytes, CompressedPoint.length_eq])) := by
  simp [encryption.elgamal.ElGamalCiphertext.to_bytes,
    solana_zk_sdk_pod.encryption.PEDERSEN_COMMITMENT_LEN, core.array.Array.index_mut,
    core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut, core.slice.Slice.copy_from_slice,
    encryption.pedersen.PedersenCommitment.to_bytes, encryption.elgamal.DecryptHandle.to_bytes,
    curve25519_dalek.ristretto.RistrettoPoint.compress,
    curve25519_dalek.ristretto.CompressedRistretto.to_bytes, liftFun1, lift, Array.to_slice,
    cpArray, Slice.len, arrayOf, Array.from_slice, Array.repeat]
  congr 1
  simp [List.setSlice!, pointBytes, cpBytes, List.take_of_length_le, (compress _).length_eq]

/-- For a grouped ciphertext's `i`-th handle, `ct.handles.val[i]!`. -/
noncomputable instance : Inhabited Point := ⟨0⟩

open encryption.grouped_elgamal.GroupedElGamalCiphertext in
/-- `GroupedElGamalCiphertext::to_bytes`: the commitment's bytes, then each handle's. -/
theorem grouped_ciphertext_to_bytes {N : Usize}
    (ct : encryption.grouped_elgamal.GroupedElGamalCiphertext N)
    (hN : (N.val + 1) * 32 ≤ Usize.max) :
    ct.to_bytes = ok (alloc.vec.Vec.from
      ((pointBytes ct.commitment ++ ct.handles.val.flatMap pointBytes).map u8)
      (by simp [pointBytes, cpBytes, CompressedPoint.length_eq, List.length_flatMap]; omega)) := by
  -- `expected_byte_length` succeeds: neither `N + 1` nor `(N + 1)·32` overflows.
  have ha := Usize.checked_add_bv_spec N 1#usize
  rcases h1 : Usize.checked_add N 1#usize with _ | z
  · simp [h1] at ha; scalar_tac
  have hm := Usize.checked_mul_bv_spec z 32#usize
  rcases h2 : Usize.checked_mul z 32#usize with _ | z'
  · simp [h1, h2] at ha hm; scalar_tac
  -- The loop: from the `i`-th handle on, each handle's bytes are appended to `buf`. By
  -- induction on the number `k` of handles left.
  have hloop (s : Slice encryption.elgamal.DecryptHandle) (k i : Nat) (buf : alloc.vec.Vec Std.U8)
      (hk : s.val.length - i = k) (hb : buf.val.length + 32 * k ≤ Usize.max) :
      ∃ v, to_bytes_loop ⟨s, i⟩ buf = ok v ∧
        v.val = buf.val ++ ((s.val.drop i).flatMap pointBytes).map u8 := by
    induction k generalizing i buf <;> unfold to_bytes_loop <;> rw [loop] <;> dsimp only <;>
      rw [to_bytes_loop.body]
    case zero =>
      -- No handle is left: the loop exits.
      simp [core.slice.iter.IteratorSliceIter.next, Slice.len, show ¬ i < s.val.length by omega,
        List.drop_eq_nil_of_le (show s.val.length ≤ i by omega)]
    case succ k ih =>
      -- Append the `i`-th handle's bytes, then run the rest of the loop.
      have hi : i < s.val.length ∧ buf.val.length + 32 ≤ Usize.max := by omega
      simp [core.slice.iter.IteratorSliceIter.next, Slice.len, hi, clone_u8, liftFun1, lift,
        encryption.elgamal.DecryptHandle.to_bytes, alloc.vec.Vec.extend_from_slice, cpArray,
        curve25519_dalek.ristretto.RistrettoPoint.compress, Array.to_slice, arrayOf,
        curve25519_dalek.ristretto.CompressedRistretto.to_bytes]
      refine (ih (i + 1) _ (by omega) (by simp [CompressedPoint.length_eq]; omega)).imp
        fun v ⟨hv, hval⟩ => ⟨hv, ?_⟩
      rw [hval, List.drop_eq_getElem_cons hi.1, List.flatMap_cons]
      simp [pointBytes, cpBytes]; rfl
  -- Append the commitment's bytes, then run the loop over the handles.
  simp [to_bytes, expected_byte_length, h1, h2, core.option.Option.and_then, clone_u8, liftFun1,
    expected_byte_length.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
    core.option.Option.unwrap, solana_zk_sdk_pod.RISTRETTO_POINT_LEN, core.slice.Slice.iter, lift,
    encryption.pedersen.PedersenCommitment.to_bytes, alloc.vec.Vec.with_capacity, Array.to_slice,
    curve25519_dalek.ristretto.RistrettoPoint.compress, alloc.vec.Vec.extend_from_slice, cpArray,
    curve25519_dalek.ristretto.CompressedRistretto.to_bytes, arrayOf]
  exact (hloop _ N.val 0 _ (by simp) (by simp [CompressedPoint.length_eq]; omega)).elim
    fun v ⟨hv, hval⟩ => hv.trans (by simp [alloc.vec.Vec.eq_iff, hval, pointBytes, cpBytes])

/-- The identity's bytes, which `validate_and_append_point` rejects, decompress to it. -/
theorem decompress_compressedZero : decompress compressedZero = some 0 := by
  rw [← compress_zero, decompress_compress]

/-- Bytes do not decompress, or are a point's encoding. -/
theorem decompress_cases (c : CompressedPoint) : decompress c = none ∨ ∃ Y, compress Y = c := by
  cases h : decompress c
  exacts [.inl rfl, .inr ⟨_, compress_decompress h⟩]

/-! ### Deserialization -/

@[simp] theorem bytesOf_length (l : List Std.U8) : (bytesOf l).length = l.length := by
  simp [bytesOf]

/-- 32 bytes encode a scalar exactly when their value is below `ell`, and then encode that
    value. -/
theorem eq_scalarBytes_iff {b : Bytes} (hb : b.length = 32) (z : Scalar) :
    b = scalarBytes z ↔ leNat b < ell ∧ ofNat (leNat b) = z := by
  constructor
  · rintro rfl
    rw [scalarBytes_spec]
    exact ⟨z.val_lt, by simp [ofNat]⟩
  · rintro ⟨hlt, rfl⟩
    rw [scalarBytes, ofNat, ZMod.val_natCast_of_lt hlt, leBytes_leNat hb]

/-- `chunks(32)` yields the first 32 bytes, then iterates over the rest. -/
theorem chunks_next_append {a r : List Std.U8} (ha : a.length = 32)
    (h : (a ++ r).length ≤ Usize.max) :
    core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
        ⟨Slice.from (a ++ r) h, 32#usize⟩ =
      ok (some (Slice.from a (by simp at h; omega)),
        ⟨Slice.from r (by simp at h; omega), 32#usize⟩) := by
  have hne : a ≠ [] := List.ne_nil_of_length_pos (by omega)
  simp [core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next, hne,
    Slice.drop, ha]

/-- `chunks(32)` on its last 32 bytes yields them. -/
theorem chunks_next_last {a : List Std.U8} (ha : a.length = 32) (h : a.length ≤ Usize.max) :
    core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
        ⟨Slice.from a h, 32#usize⟩ =
      ok (some (Slice.from a h), ⟨Slice.from [] (by simp), 32#usize⟩) := by
  simpa using chunks_next_append (r := []) ha (by simpa using h)

/-- `ristretto_point_from_optional_slice` on a 32-byte chunk: its bytes. -/
theorem ristretto_point_from_optional_slice_some {s : Slice Std.U8} (h : s.val.length = 32) :
    sigma_proofs.ristretto_point_from_optional_slice (some s) =
      ok (.Ok ⟨bytesOf s.val, by simp [h]⟩) := by
  have hc : cpFromSlice (bytesOf s.val) = some ⟨bytesOf s.val, by simp [h]⟩ :=
    (cpFromSlice_spec _ _).mpr rfl
  simp [sigma_proofs.ristretto_point_from_optional_slice, h, Slice.len, hc,
    solana_zk_sdk_pod.RISTRETTO_POINT_LEN, core.result.Result.map_err,
    curve25519_dalek.ristretto.CompressedRistretto.from_slice]

/-- `canonical_scalar_from_optional_slice` on a 32-byte chunk: its scalar, if its value is below
    `ell`. -/
theorem canonical_scalar_from_optional_slice_some {s : Slice Std.U8} (h : s.val.length = 32) :
    sigma_proofs.canonical_scalar_from_optional_slice (some s) =
      ok (if leNat (bytesOf s.val) < ell then .Ok (ofNat (leNat (bytesOf s.val)))
        else .Err .Deserialization) := by
  simp [sigma_proofs.canonical_scalar_from_optional_slice, h, Slice.len,
    solana_zk_sdk_pod.SCALAR_LEN, lift, Array.to_slice_mut, Array.to_slice, Array.from_slice,
    core.slice.Slice.copy_from_slice, curve25519_dalek.scalar.Scalar.from_canonical_bytes,
    subtle.CtOption.into_option]
  split_ifs <;> rfl

/-! ### Completeness -/

/-- A verifier that returns (`verify_total`) but not `Ok` returns `Err`. -/
theorem err_of_not_ok {E S : Type} {v : Result (core.result.Result Unit E × S)}
    (h : ∃ r s, v = ok (r, s)) (hok : ¬ ∃ s, v = ok (.Ok (), s)) : ∃ e s, v = ok (.Err e, s) := by
  obtain ⟨_ | e, s, rfl⟩ := h
  exacts [(hok ⟨s, rfl⟩).elim, ⟨e, s, rfl⟩]

/-- If `verify` accepts the proof of `newWithNonces y` whenever the spec's honest proof passes
    (`good y`), it rejects it only when the honest proof fails. -/
theorem err_subset {β α E S T : Type} {newWithNonces : β → Result (α × S)}
    {verify : α → Result (core.result.Result Unit E × T)} {good : β → Prop}
    (hacc : ∀ y, good y → ∃ p s, newWithNonces y = ok (p, s) ∧ ∃ s', verify p = ok (.Ok (), s')) :
    {y | ∃ p s, newWithNonces y = ok (p, s) ∧ ∃ e s', verify p = ok (.Err e, s')} ⊆
      {y | ¬ good y} := by
  rintro y ⟨p, s, hn, e, s', hv⟩ hg
  obtain ⟨_, _, hn', _, hv'⟩ := hacc y hg
  simp_all

/-! ### Labels -/

/-- The extracted labels are the spec's. -/
theorem labels :
    bytesOf sigma_proofs.labels.PUBKEY.val = b!"pubkey" ∧
      bytesOf sigma_proofs.labels.FIRST_PUBKEY.val = b!"first-pubkey" ∧
      bytesOf sigma_proofs.labels.SECOND_PUBKEY.val = b!"second-pubkey" ∧
      bytesOf sigma_proofs.labels.THIRD_PUBKEY.val = b!"third-pubkey" ∧
      bytesOf sigma_proofs.labels.CIPHERTEXT.val = b!"ciphertext" ∧
      bytesOf sigma_proofs.labels.FIRST_CIPHERTEXT.val = b!"first-ciphertext" ∧
      bytesOf sigma_proofs.labels.SECOND_CIPHERTEXT.val = b!"second-ciphertext" ∧
      bytesOf sigma_proofs.labels.GROUPED_CIPHERTEXT.val = b!"grouped-ciphertext" ∧
      bytesOf sigma_proofs.labels.GROUPED_CIPHERTEXT_LO.val = b!"grouped-ciphertext-lo" ∧
      bytesOf sigma_proofs.labels.GROUPED_CIPHERTEXT_HI.val = b!"grouped-ciphertext-hi" ∧
      bytesOf sigma_proofs.labels.COMMITMENT.val = b!"commitment" ∧
      bytesOf sigma_proofs.labels.PERCENTAGE_COMMITMENT.val = b!"percentage-commitment" ∧
      bytesOf sigma_proofs.labels.DELTA_COMMITMENT.val = b!"delta-commitment" ∧
      bytesOf sigma_proofs.labels.CLAIMED_COMMITMENT.val = b!"claimed-commitment" ∧
      bytesOf sigma_proofs.labels.MAX_VALUE.val = b!"max-value" ∧
      bytesOf sigma_proofs.labels.Y.val = b!"Y" ∧
      bytesOf sigma_proofs.labels.Y_P.val = b!"Y_P" ∧
      bytesOf sigma_proofs.labels.Y_D.val = b!"Y_D" ∧
      bytesOf sigma_proofs.labels.Y_0.val = b!"Y_0" ∧
      bytesOf sigma_proofs.labels.Y_1.val = b!"Y_1" ∧
      bytesOf sigma_proofs.labels.Y_2.val = b!"Y_2" ∧
      bytesOf sigma_proofs.labels.Y_3.val = b!"Y_3" ∧
      bytesOf sigma_proofs.labels.Y_MAX_PROOF.val = b!"Y_max_proof" ∧
      bytesOf sigma_proofs.labels.Y_DELTA.val = b!"Y_delta" ∧
      bytesOf sigma_proofs.labels.Y_CLAIMED.val = b!"Y_claimed" ∧
      bytesOf sigma_proofs.labels.T.val = b!"t" ∧
      bytesOf sigma_proofs.labels.C.val = b!"c" ∧
      bytesOf sigma_proofs.labels.C_MAX_PROOF.val = b!"c_max_proof" ∧
      bytesOf sigma_proofs.labels.W.val = b!"w" ∧
      bytesOf sigma_proofs.labels.Z.val = b!"z" ∧
      bytesOf sigma_proofs.labels.Z_S.val = b!"z_s" ∧
      bytesOf sigma_proofs.labels.Z_X.val = b!"z_x" ∧
      bytesOf sigma_proofs.labels.Z_R.val = b!"z_r" ∧
      bytesOf sigma_proofs.labels.Z_MAX.val = b!"z_max" ∧
      bytesOf sigma_proofs.labels.Z_DELTA_REAL.val = b!"z_delta_real" ∧
      bytesOf sigma_proofs.labels.Z_CLAIMED.val = b!"z_claimed" := by
  decide +kernel

end ZkSdk.Bridge

/-! ### Unfolding the model

Scoped, so a bridge's lemmas see neither set unless they open it. -/

namespace ZkSdk.Bridge.Encode

attribute [scoped simp] encryption.elgamal.ElGamalPubkey.to_bytes
  encryption.pedersen.PedersenCommitment.to_bytes ciphertext_to_bytes core.convert.IntoFrom.into
  ArrayU832.Insts.CoreConvertFromShared0ElGamalPubkey.from
  curve25519_dalek.ristretto.RistrettoPoint.compress
  curve25519_dalek.ristretto.CompressedRistretto.to_bytes liftFun1 lift Array.to_slice cpArray
  merlin.transcript.Transcript.append_message merlin.transcript.Transcript.append_u64 labels
  pointBytes cpBytes alloc.vec.Vec.deref bytesOf_append

end ZkSdk.Bridge.Encode

namespace ZkSdk.Bridge.Unfold

attribute [scoped simp] encryption.elgamal.ElGamalPubkey.get_point
  encryption.pedersen.PedersenCommitment.get_point encryption.elgamal.DecryptHandle.get_point
  curve25519_dalek.traits.IsIdentity.Blanket.is_identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity
  curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq liftFun1 liftFun2
  core.convert.IntoFrom.into core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
  core.option.Option.ok_or curve25519_dalek.ristretto.CompressedRistretto.decompress
  Shared0Scalar.Insts.CoreOpsArithNegScalar.neg
  Shared0Scalar.Insts.CoreOpsArithMulSharedAScalarScalar.mul curve25519_dalek.scalar.Scalar.ONE
  encryption.pedersen.pedersen_h encryption.pedersen.G
  curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT labels Transcript.validateAndAppendPoint
  encryption.elgamal.ElGamalKeypair.pubkey encryption.elgamal.ElGamalKeypair.impl.secret
  encryption.elgamal.ElGamalSecretKey.get_scalar encryption.pedersen.PedersenOpening.get_scalar
  curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from
  Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul
  SharedAScalar.Insts.CoreOpsArithMulScalarScalar.mul
  Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add
  curve25519_dalek.ristretto.RistrettoPoint.compress
  curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize
  Protocol.prove Protocol.challengeCAndW Protocol.challengeC List.finRange_succ

end ZkSdk.Bridge.Unfold

namespace ZkSdk.Bridge.Validity

attribute [scoped simp]
  sigma_proofs.errors.ValidityProofVerificationError.Insts.CoreConvertFromSigmaProofVerificationError.from
  sigma_proofs.errors.ValidityProofVerificationError.Insts.CoreConvertFromTranscriptError.from
  Transcript.validitySep Transcript.batchedValiditySep core.slice.Slice.first core.slice.Slice.get
  core.option.Option.unwrap Array.to_slice lift
  encryption.pedersen.PedersenCommitment.Insts.CoreOpsArithMulScalarPedersenCommitment.mul
  Shared0PedersenCommitment.Insts.CoreOpsArithMulSharedBScalarPedersenCommitment.mul
  encryption.pedersen.PedersenCommitment.Insts.CoreOpsArithAddPedersenCommitmentPedersenCommitment.add
  Shared0PedersenCommitment.Insts.CoreOpsArithAddSharedBPedersenCommitmentPedersenCommitment.add
  SharedADecryptHandle.Insts.CoreOpsArithMulScalarDecryptHandle.mul
  Shared0DecryptHandle.Insts.CoreOpsArithMulSharedBScalarDecryptHandle.mul
  SharedADecryptHandle.Insts.CoreOpsArithAddDecryptHandleDecryptHandle.add
  Shared0DecryptHandle.Insts.CoreOpsArithAddSharedBDecryptHandleDecryptHandle.add
  Shared0RistrettoPoint.Insts.CoreOpsArithAddSharedARistrettoPointRistrettoPoint.add
  Shared0RistrettoPoint.Insts.CoreOpsArithMulSharedAScalarRistrettoPoint.mul
  curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul
  curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add
  Shared0PedersenOpening.Insts.CoreOpsArithMulSharedBScalarPedersenOpening.mul
  Shared0PedersenOpening.Insts.CoreOpsArithAddSharedBPedersenOpeningPedersenOpening.add

end ZkSdk.Bridge.Validity
