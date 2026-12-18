/-
`Bridge/RangeProof/Range.lean` - the extracted range proof verifier against
`Spec/RangeProof/Range.lean`. Per target, built by the lakefile glob, not imported from
`libs/ZkSdk.lean` (see there).

Lemmas:
- `drain_take_exp`: `exp_iter(x)`'s first `n` powers, as `take(n)` yields them;
- `sum_of_powers_slow_eq`, `sum_of_powers_loop_eq`, `sum_of_powers_eq`:
  `sum_of_powers(x, n) = Σ_{i<n} xⁱ`, by doubling or term by term;
- `usize_foldlM_add`: a `usize` sum without overflow;
- `delta_loop_eq`, `delta_eq`: `delta(n, y, z) = (z - z²)·Σ_{i<nm} yⁱ - Σ_j z^(j+3)·Σ_{b<n_j} 2ᵇ`;
- `sum_slice_eq`, `any_identity`: the bit lengths' sum and the identity test on the
  commitments, at the head of `verify`;
- `concat_eq`, `gens_points`: `concat_z_and_2` and the generators, collected;
- `getElem_flatten_ofFn`, `finSigmaFinEquiv_val`, `getElem_flatten_block`, `concat_blocks`,
  `concat_zTwo`: `z²·concat_z_and_2` is the spec's `z2ⁿ`, block by block;
- `hs_list`, `delta_spec`, `mapM_id_ofFn_some`: the `H` scalars, `δ` and the points, in the
  spec's form;
- `msm_append`, `msm_ofFn`, `mega_check_eq`: the sdk's `mega_check`, its scalars and points in
  the sdk's order, is the spec's batched check `d·E_t + E_P`;
- `verify_ok`: `RangeProof::verify` on well-formed inputs that pass the guards returns the spec's
  batched check;
- `mapM_id_none`, `verify_err_decompress`: with a point that does not decompress, it errs;
- `verify_err_early`: it errs on a failing input guard, `k ≥ 32`, an identity `A`, `S`, `T_1` or
  `T_2`, or an error of `verification_scalars`;
- `decompress_cases`, `verify_shape`: a verifier that never errs has `0 < k < 32`, the input guard,
  and a proof that is the encoding of a `π` passing the guards;
- `decompressVec`, `proofOf`, `proofOf_eq_some`: a Rust proof decoded into the spec's, `none` when
  a point does not decompress or `|L|`, `|R|` is not `k`;
- `verify_eq_verify` (A3.1): the Rust verifier accepts iff `0 < k < 32`, `proofOf k proof` is some
  `π`, and `RangeProof.verify` accepts `π`; `verify_total`: it never panics.
-/
import Mathlib.Data.Fin.Tuple.Take
import ZkSdk.Bridge.RangeProof.Iter
import ZkSdk.Spec.RangeProof.Range

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model
open ZkSdk.Bridge.InnerProduct
open ZkSdk.Sigma (ScalarVec PointVec)
open ZkSdk.Vector (ipPoint)
open ZkSdk.RangeProof (Instance block zTwo δ tResidue ippInstance inputGuard pointGuard)
open ZkSdk.Transcript

namespace ZkSdk.Bridge.RangeProof

/-! ### Names

Aliases, not new definitions: the extracted Rust items are `rust_extraction.*`, the spec's
`spec.*`. -/

namespace rust_extraction
-- `RangeProof` names the Rust type, in the bridge's `RangeProof` namespace.
set_option linter.dupNamespace false in
export solana_zk_sdk.range_proof.range (RangeProof)
export solana_zk_sdk.range_proof.range.RangeProof (verify)
export solana_zk_sdk.encryption.pedersen (PedersenCommitment)
export solana_zk_sdk.range_proof.generators (gensG gensH)
end rust_extraction

namespace spec
export ZkSdk.RangeProof (Instance Proof challenges verify inputGuard pointGuard tResidue
  ippInstance)
end spec

/-! ### range_proof.util -/

/-- Draining `take(n)` of powers of `x` from `c`: `c, c·x, ..., c·x^(n-1)`. -/
theorem drain_take_exp (x : Scalar) : ∀ (m : ℕ) (n : Std.Usize) (c : Scalar) (fuel : ℕ),
    n.val = m → m < fuel →
    drain (core.iter.traits.iterator.IteratorTake
        range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar) fuel
        ⟨⟨x, c⟩, n⟩ = ok (List.ofFn fun i : Fin m => c * x ^ i.val) := by
  intro m
  induction m with
  | zero =>
    intro n c fuel hn hf
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [drain, core.iter.adapters.take.IteratorTake.next, hn]
  | succ m ih =>
    intro n c fuel hn hf
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    obtain ⟨n', hsub, hn', -⟩ :=
      spec_exists (Usize.sub_spec (x := n) (y := 1#usize) (by simp; omega))
    simp only [drain, core.iter.adapters.take.IteratorTake.next, hn, Nat.add_one_ne_zero, ite_false,
      hsub, bind_ok, range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar.next,
      curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulAssignScalar.mul_assign, liftFun2]
    simp [ih n' (c * x) fuel (by simp at hn'; omega) (by omega)]
    funext i; ring

/-- `sum_of_powers_slow x n = Σ_{i<n} xⁱ`. -/
theorem sum_of_powers_slow_eq (x : Scalar) (n : Std.Usize) :
    range_proof.util.sum_of_powers_slow x n = ok (∑ i ∈ Finset.range n.val, x ^ i) := by
  simp only [range_proof.util.sum_of_powers_slow, range_proof.util.exp_iter,
    curve25519_dalek.scalar.Scalar.ONE, bind_ok,
    core.iter.traits.iterator.Iterator.take.trait_default,
    core.iter.traits.iterator.Iterator.take.default, core.iter.traits.iterator.Iterator.sum.default]
  have hb : (core.borrow.Borrow.Blanket.borrow : Scalar → Result Scalar) = ok := rfl
  simp [curve25519_dalek.scalar.Scalar.Insts.CoreIterTraitsAccumSum.sum, hb,
    drain_take_exp x n.val n 1 (Usize.max + 1) rfl (by scalar_tac), mapM_ok,
    List.sum_ofFn, Finset.sum_range]

/-- The doubling loop: from `Σ_{i<2t} xⁱ` and `x^t`, with `m = 2^q`, it reaches
    `Σ_{i<2^q·t} xⁱ`. -/
theorem sum_of_powers_loop_eq (x : Scalar) : ∀ (q : ℕ) (m : Std.Usize) (t : ℕ), 1 ≤ q →
    m.val = 2 ^ q →
    range_proof.util.sum_of_powers_loop m (∑ i ∈ Finset.range (2 * t), x ^ i) (x ^ t) =
      ok (∑ i ∈ Finset.range (2 ^ q * t), x ^ i) := by
  intro q
  induction q with
  | zero => intro m t h; omega
  | succ q ih =>
    intro m t _ hm
    unfold range_proof.util.sum_of_powers_loop; rw [loop]; dsimp only
    rw [range_proof.util.sum_of_powers_loop.body]
    by_cases hq : q = 0
    · subst hq
      have : ¬ m > 2#usize := by scalar_tac
      simp [this]
    · have hgt : m > 2#usize := by
        have : 2 ^ 1 < 2 ^ (q + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        scalar_tac
      obtain ⟨m', hdiv, hm'⟩ :=
        spec_exists (Usize.div_spec m (y := 2#usize) (by simp))
      simp only [hgt, ite_true, liftFun2, bind_ok, hdiv,
        curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul,
        curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add]
      have hm'v : m'.val = 2 ^ q := by
        simp at hm'; rw [hm', hm, pow_succ]; simp
      have hstep : ∑ i ∈ Finset.range (2 * t), x ^ i +
          x ^ t * x ^ t * ∑ i ∈ Finset.range (2 * t), x ^ i =
          ∑ i ∈ Finset.range (2 * (2 * t)), x ^ i := by
        rw [show 2 * (2 * t) = 2 * t + 2 * t by ring, Finset.sum_range_add, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => ?_; ring
      rw [hstep, show x ^ t * x ^ t = x ^ (2 * t) by ring,
        show 2 ^ (q + 1) * t = 2 ^ q * (2 * t) by ring]
      exact ih m' (2 * t) (by omega) hm'v

/-- `sum_of_powers x n = Σ_{i<n} xⁱ`: by doubling for a power of two, else term by term. -/
theorem sum_of_powers_eq (x : Scalar) (n : Std.Usize) :
    range_proof.util.sum_of_powers x n = ok (∑ i ∈ Finset.range n.val, x ^ i) := by
  unfold range_proof.util.sum_of_powers
  simp only [core.num.Usize.is_power_of_two, UScalar.is_power_of_two, bind_ok]
  split_ifs with hp h0 h1
  · subst h0
    simp [lift, curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from, liftFun1, ofNat]
  · subst h1
    simp [lift, curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from, liftFun1, ofNat]
  · -- `n = 2^q` with `q ≥ 1`: start from `Σ_{i<2} xⁱ = 1 + x` and `x¹`.
    obtain ⟨q, hq⟩ := of_decide_eq_true hp
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using hq)) h1
      · exact h
    have h2 : (1 : Scalar) + x = ∑ i ∈ Finset.range (2 * 1), x ^ i := by
      simp [Finset.sum_range_succ]
    simp only [curve25519_dalek.scalar.Scalar.ONE, bind_ok,
      curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddSharedBScalarScalar.add, liftFun2, h2]
    have := sum_of_powers_loop_eq x q n 1 hq1 hq
    rw [pow_one, mul_one, ← hq, mul_one] at this
    exact this
  · exact sum_of_powers_slow_eq x n

/-- `delta`'s loop over the bit lengths `l` left: it subtracts `e·zᵗ·Σ_{b<l_t} 2ᵇ` for each. -/
theorem delta_loop_eq (z : Scalar) (s : Slice Std.Usize) : ∀ (l : List Std.Usize) (i : ℕ)
    (agg e : Scalar), s.val.drop i = l →
    range_proof.range.delta_loop ⟨s, i⟩ z agg e =
      ok (agg - ∑ t : Fin l.length,
        e * z ^ t.val * ∑ b ∈ Finset.range l[t].val, (2 : Scalar) ^ b) := by
  intro l
  induction l with
  | nil =>
    intro i agg e h
    have hi : ¬ i < s.val.length := by have := congrArg List.length h; simp at this; omega
    unfold range_proof.range.delta_loop; rw [loop]; dsimp only
    rw [range_proof.range.delta_loop.body]
    simp [core.slice.iter.IteratorSliceIter.next, hi]
  | cons n l ih =>
    intro i agg e h
    have hi : i < s.val.length := by have := congrArg List.length h; simp at this; omega
    rw [List.drop_eq_getElem_cons hi] at h
    obtain ⟨h0, ht⟩ := List.cons.inj h
    unfold range_proof.range.delta_loop; rw [loop]; dsimp only
    rw [range_proof.range.delta_loop.body]
    simp only [core.slice.iter.IteratorSliceIter.next, Slice.len_val, hi, _root_.dite_true, bind_ok]
    have hs : ∀ h, s[i]'h = n := fun h => (Slice.getElem_Nat_eq s i h).trans h0
    erw [hs]
    simp only [curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from, liftFun1,
      sum_of_powers_eq, curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul,
      curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithSubAssignScalar.sub_assign,
      curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulAssignSharedAScalar.mul_assign,
      liftFun2, bind_ok]
    -- The rest of the loop is the tail's (induction).
    have h2 : (ofNat (2#u64).val : Scalar) = 2 := by simp [ofNat]
    simp only [h2]
    simp
    refine (ih (i + 1) (agg - e * ∑ b ∈ Finset.range n.val, (2 : Scalar) ^ b) (e * z)
      ht).trans ?_
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ]
    congr 1
    rw [sub_sub]
    congr 1
    refine congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    simp [Fin.getElem_fin, mul_assoc, pow_succ, mul_comm, mul_left_comm]

/-- Summing `usize`s without overflow: the sum. -/
theorem usize_foldlM_add : ∀ (l : List Std.Usize) (acc : Std.Usize),
    acc.val + (l.map (·.val)).sum ≤ Usize.max →
    ∃ r, l.foldlM (· + ·) acc = ok r ∧ r.val = acc.val + (l.map (·.val)).sum := by
  intro l
  induction l with
  | nil => intro acc _; exact ⟨acc, rfl, by simp⟩
  | cons a l ih =>
    intro acc h
    simp only [List.map_cons, List.sum_cons] at h
    obtain ⟨c, hc, hcv⟩ := spec_exists (Usize.add_spec (x := acc) (y := a)
      (by omega))
    obtain ⟨r, hr, hrv⟩ := ih c (by omega)
    exact ⟨r, by simp [List.foldlM_cons, hc, hr], by simp; omega⟩

/-- `delta(bit_lengths, y, z) = (z - z²)·Σ_{i<nm} yⁱ - Σ_j z^(j+3)·Σ_{b<n_j} 2ᵇ`, `nm = Σ_j n_j`. -/
theorem delta_eq (bl : Slice Std.Usize) (y z : Scalar)
    (hsum : (bl.val.map (·.val)).sum ≤ Usize.max) :
    range_proof.range.delta bl y z =
      ok ((z - z ^ 2) * ∑ i ∈ Finset.range (bl.val.map (·.val)).sum, y ^ i -
        ∑ t : Fin bl.val.length,
          z ^ (t.val + 3) * ∑ b ∈ Finset.range bl.val[t].val, (2 : Scalar) ^ b) := by
  obtain ⟨nm, hnm, hnmv⟩ := usize_foldlM_add bl.val 0#usize (by simpa using hsum)
  unfold range_proof.range.delta
  simp only [core.slice.Slice.iter, bind_ok, core.iter.traits.iterator.Iterator.sum.default,
    Usize.Insts.CoreIterTraitsAccumSumSharedAUsize.sum,
    drain_slice bl (Usize.max + 1) 0 (by simp [Slice.length]), List.drop_zero, hnm,
    sum_of_powers_eq, Shared0Scalar.Insts.CoreOpsArithMulSharedAScalarScalar.mul,
    SharedAScalar.Insts.CoreOpsArithSubScalarScalar.sub,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBScalarScalar.mul, liftFun2,
    delta_loop_eq z bl bl.val 0 _ _ (by simp), hnmv]
  simp only [sq, show (0#usize).val = 0 from rfl, zero_add]
  congr 2
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- `sum` of a slice of `usize`, without overflow. -/
theorem sum_slice_eq (bl : Slice Std.Usize) (hsum : (bl.val.map (·.val)).sum ≤ Usize.max) :
    ∃ nm, core.iter.traits.iterator.Iterator.sum.default
        (core.iter.traits.iterator.IteratorSliceIter Std.Usize)
        Usize.Insts.CoreIterTraitsAccumSumSharedAUsize ⟨bl, 0⟩ = ok nm ∧
      nm.val = (bl.val.map (·.val)).sum := by
  obtain ⟨nm, hnm, hnmv⟩ := usize_foldlM_add bl.val 0#usize (by simpa using hsum)
  refine ⟨nm, ?_, by simpa using hnmv⟩
  simp only [core.iter.traits.iterator.Iterator.sum.default,
    Usize.Insts.CoreIterTraitsAccumSumSharedAUsize.sum,
    drain_slice bl (Usize.max + 1) 0 (by simp [Slice.length]), List.drop_zero, bind_ok, hnm]

open range_proof.range.RangeProof.verify.closure.Insts
  core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT in
/-- `comms.iter().any(|c| c.get_point().is_identity())`: whether some commitment is the
    identity. -/
theorem any_identity (sl : Slice Point) : ∀ (k i : ℕ), sl.val.length - i = k → ∃ it',
    any CoreOpsFunctionFnMutTupleShared0Shared1PedersenCommitmentBool ⟨sl, i⟩ () =
      ok (decide ((0 : Point) ∈ sl.val.drop i), it') := by
  -- The closure is the identity test.
  have hcall : ∀ x, CoreOpsFunctionFnMutTupleShared0Shared1PedersenCommitmentBool.call_mut () x =
      ok (decide (x = 0), ()) := fun x => by
    simp [CoreOpsFunctionFnMutTupleShared0Shared1PedersenCommitmentBool.call_mut,
      encryption.pedersen.PedersenCommitment.get_point,
      curve25519_dalek.traits.IsIdentity.Blanket.is_identity,
      curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity,
      curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq, liftFun2]
  intro k
  induction k with
  | zero =>
    intro i h
    refine ⟨⟨sl, i⟩, ?_⟩
    rw [any, loop]
    simp [core.slice.iter.IteratorSliceIter.next, show ¬ i < sl.val.length by omega,
      List.drop_eq_nil_of_le (show sl.val.length ≤ i by omega)]
  | succ k ih =>
    intro i h
    have hi : i < sl.val.length := by omega
    have hd : sl.val.drop i = sl.val[i] :: sl.val.drop (i + 1) := List.drop_eq_getElem_cons hi
    by_cases h0 : sl.val[i] = 0
    · refine ⟨⟨sl, i + 1⟩, ?_⟩
      rw [any, loop]
      simp only [core.slice.iter.IteratorSliceIter.next, Slice.len_val, hi, _root_.dite_true,
        bind_ok, hcall]
      erw [Slice.getElem_Nat_eq sl i hi]
      simp [hd, h0]
    · obtain ⟨it', hit⟩ := ih (i + 1) (by omega)
      refine ⟨it', ?_⟩
      rw [any, loop]
      simp only [core.slice.iter.IteratorSliceIter.next, Slice.len_val, hi, _root_.dite_true,
        bind_ok, hcall]
      erw [Slice.getElem_Nat_eq sl i hi]
      have hdec : decide ((0 : Point) ∈ sl.val.drop i) =
          decide ((0 : Point) ∈ sl.val.drop (i + 1)) := by
        simp only [hd, List.mem_cons, Ne.symm h0, false_or]
      simp [h0, hdec]
      rw [any] at hit
      simpa [core.slice.iter.IteratorSliceIter.next, hcall] using hit

open range_proof.range.RangeProof.verify range_proof.range.RangeProof.verify.closure_2.Insts
  range_proof.range.RangeProof.verify.closure_2.closure.Insts in
/-- `concat_z_and_2`: block `j` is `z^j·(1, 2, ..., 2^(n_j-1))`. -/
theorem concat_eq (z : Scalar) (bl : Slice Std.Usize)
    (hmax : (bl.val.map (·.val)).sum ≤ Usize.max) :
    ∃ cz, core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsIteratorIterator
        (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
          range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar
          (core.iter.traits.iterator.IteratorSliceIter Std.Usize))
        (core.iter.traits.collect.IntoIterator.Blanket
          (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
            (core.iter.traits.iterator.IteratorTake
              range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar)
            closure_2.closure.Insts.CoreOpsFunctionFnMutTupleScalarScalar))
        closure_2.Insts.CoreOpsFunctionFnMutTuplePairScalarShared0UsizeMapTakeScalarExpclosure)
      (core.iter.traits.collect.FromIteratorVec Scalar)
      ⟨⟨⟨z, 1⟩, ⟨bl, 0⟩⟩, (), none⟩ = ok cz ∧
    cz.val = ((List.ofFn fun i : Fin bl.val.length => 1 * z ^ i.val).zip bl.val).flatMap
      (fun p => (List.ofFn fun i : Fin p.2.val => 1 * (2 : Scalar) ^ i.val).map (· * p.1)) := by
  have h2 : ∀ (f : Unit) (p : Scalar × Std.Usize),
      CoreOpsFunctionFnMutTuplePairScalarShared0UsizeMapTakeScalarExpclosure.call_mut f p =
        ok (⟨⟨⟨2, 1⟩, p.2⟩, p.1⟩, f) := by
    intro f ⟨e, n⟩
    simp [CoreOpsFunctionFnMutTuplePairScalarShared0UsizeMapTakeScalarExpclosure.call_mut,
      curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from, liftFun1,
      range_proof.util.exp_iter, curve25519_dalek.scalar.Scalar.ONE,
      core.iter.traits.iterator.Iterator.take.trait_default,
      core.iter.traits.iterator.Iterator.take.default,
      core.iter.traits.iterator.Iterator.map.default, ZkSdk.Curve.ofNat]
  have hin : ∀ e : Scalar, ∀ x,
      CoreOpsFunctionFnMutTupleScalarScalar.call_mut e x = ok (x * e, e) := by
    intro e x
    simp [CoreOpsFunctionFnMutTupleScalarScalar.call_mut,
      curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul, liftFun2]
  -- Each outer item `(e, n)` opens `take(n)` of `exp_iter(2)`, times `e`.
  have hli : ∀ p : Scalar × Std.Usize, Yields
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorTake
          range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar)
        closure_2.closure.Insts.CoreOpsFunctionFnMutTupleScalarScalar)
      ⟨⟨⟨2, 1⟩, p.2⟩, p.1⟩
      ((List.ofFn fun i : Fin p.2.val => 1 * (2 : Scalar) ^ i.val).map (· * p.1)) := by
    intro ⟨e, n⟩
    exact yields_map _ _ (· * e) e (hin e)
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl
      (yields_take_exp 2 n.val n 1 rfl)
  have ho := yields_exp_zip (core.iter.traits.iterator.IteratorSliceIter Std.Usize) z
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair _ _) rfl
    (yields_slice bl bl.val.length 0 (by simp)) 1
  simp only [List.drop_zero] at ho
  have hfm := yields_flat_map _ (core.iter.traits.collect.IntoIterator.Blanket _)
    closure_2.Insts.CoreOpsFunctionFnMutTuplePairScalarShared0UsizeMapTakeScalarExpclosure _ h2 _
    (fun _ => rfl) _ hli
    (core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsIteratorIterator _ _ _) rfl () ho
  obtain ⟨cz, hcz, hczv⟩ := collect_vec _ hfm (by
    have hz : ∀ a : List Scalar, bl.val.length ≤ a.length →
        (a.zip bl.val).map (fun p => p.2.val) = bl.val.map (·.val) := by
      intro a ha
      rw [show (fun p : Scalar × Std.Usize => p.2.val) = (fun x : Std.Usize => x.val) ∘ Prod.snd
        from rfl, ← List.map_map, List.map_snd_zip ha]
    simp only [List.length_flatMap, List.length_map, List.length_ofFn]
    rw [hz _ (by simp)]
    exact hmax)
  exact ⟨cz, hcz, hczv⟩

open range_proof.generators.GensIter.Insts in
/-- `G_points`, `H_points`: the first `n` generators, as `Some`. -/
theorem gens_points (arr : ℕ → Point) (n : Std.Usize) {F : Type}
    (fn : core.ops.function.FnMut F Point (Option Point)) (f : F)
    (hfn : ∀ x, fn.call_mut f x = ok (some x, f)) :
    ∃ v, core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        CoreIterTraitsIteratorIteratorSharedARistrettoPoint fn)
      (core.iter.traits.collect.FromIteratorVec (Option Point)) ⟨⟨arr, n, n, 0#usize⟩, f⟩ = ok v ∧
    v.val = List.ofFn fun i : Fin n.val => some (arr i.val) := by
  have hy := yields_map _ fn some f hfn
    (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl
    (yields_gens arr n n le_rfl n.val 0#usize (by simp))
  obtain ⟨v, hv, hvv⟩ := collect_vec _ hy (by simp; scalar_tac)
  exact ⟨v, hv, by rw [hvv]; simp [List.map_ofFn, Function.comp_def]⟩

/-- Entry `Σ_{i<j} n_i + b` of the blocks `f j`, flattened, is `f j b`. -/
theorem getElem_flatten_ofFn {α : Type} : ∀ {m : ℕ} (n : Fin m → ℕ)
    (f : (j : Fin m) → Fin (n j) → α) (j : Fin m) (b : Fin (n j)) (h),
    (List.ofFn fun j => List.ofFn (f j)).flatten[((List.ofFn n).take j).sum + b]'h = f j b := by
  intro m
  induction m with
  | zero => intro n f j; exact j.elim0
  | succ m ih =>
    intro n f j b h
    simp only [List.ofFn_succ, List.flatten_cons]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.val_zero, List.take_zero, List.sum_nil, zero_add]
      rw [List.getElem_append_left (by simp)]
      simp
    | succ j =>
      simp only [Fin.val_succ, List.take_succ_cons, List.sum_cons]
      rw [List.getElem_append_right (by simp; omega)]
      have := ih (fun i => n i.succ) (fun i => f i.succ) j b
      simp only [List.length_ofFn] at this ⊢
      simpa [Nat.add_assoc, Nat.add_sub_cancel_left] using this (by
        simp only [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
          Fin.val_succ, List.take_succ_cons, List.sum_cons] at h
        omega)

/-- The index of entry `b` of block `j`: `Σ_{i<j} n_i + b`. -/
theorem finSigmaFinEquiv_val {m : ℕ} (n : Fin m → ℕ) (p : (j : Fin m) × Fin (n j)) :
    (finSigmaFinEquiv p : ℕ) = ((List.ofFn n).take p.1).sum + p.2 := by
  rw [finSigmaFinEquiv_apply, ← Fin.ofFn_take_eq_take_ofFn p.1.2.le, List.sum_ofFn]
  rfl

/-- Entry `i` of the blocks `f j`, flattened, is `f` at `block X i`. -/
theorem getElem_flatten_block {α : Type} {k m : ℕ} (X : Instance k m)
    (f : (j : Fin m) → Fin (X.n j) → α) (i : Fin (2 ^ k)) (h) :
    (List.ofFn fun j => List.ofFn (f j)).flatten[i.val]'h = f (block X i).1 (block X i).2 := by
  have hi : i.val = ((List.ofFn X.n).take (block X i).1).sum + (block X i).2 := by
    rw [← finSigmaFinEquiv_val, block, Equiv.apply_symm_apply]; rfl
  simp only [hi]
  exact getElem_flatten_ofFn X.n f _ _ _

theorem ofFn_congr_len {α : Type} {a b : ℕ} (h : a = b) (g : ℕ → α) :
    (List.ofFn fun i : Fin a => g i.val) = List.ofFn fun i : Fin b => g i.val := by
  subst h; rfl

/-- `concat_z_and_2` in the sdk's form is the blocks `z^j·2^b`. -/
theorem concat_blocks {k m : ℕ} (X : Instance k m) (z : Scalar) (bl : List Aeneas.Std.Usize)
    (hn : bl.map (·.val) = List.ofFn X.n) :
    ((List.ofFn fun i : Fin bl.length => 1 * z ^ i.val).zip bl).flatMap
        (fun p => (List.ofFn fun i : Fin p.2.val => 1 * (2 : Scalar) ^ i.val).map (· * p.1)) =
      (List.ofFn fun j =>
        List.ofFn fun b : Fin (X.n j) => (2 : Scalar) ^ b.val * z ^ j.val).flatten := by
  have hlen : bl.length = m := by simpa using congrArg List.length hn
  rw [List.flatMap_def]
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro j h1 h2
  have hjm : j < m := by simpa using h2
  have hjb : j < bl.length := by omega
  have hj : bl[j].val = X.n ⟨j, hjm⟩ := by
    have := congrArg (fun l => l[j]?) hn
    simp [List.getElem?_eq_getElem hjb, hjm] at this
    exact this
  simp only [List.getElem_map, List.getElem_zip, List.getElem_ofFn, List.map_ofFn]
  simp only [Function.comp_def, Fin.val_cast, one_mul]
  exact ofFn_congr_len hj (fun b => (2 : Scalar) ^ b * z ^ j)

/-- `z²·concat_z_and_2` is `z2ⁿ`. -/
theorem concat_zTwo {k m : ℕ} (X : Instance k m) (z : Scalar) (bl : List Aeneas.Std.Usize)
    (hn : bl.map (·.val) = List.ofFn X.n) (cz : List Scalar)
    (hcz : cz = ((List.ofFn fun i : Fin bl.length => 1 * z ^ i.val).zip bl).flatMap
        (fun p => (List.ofFn fun i : Fin p.2.val => 1 * (2 : Scalar) ^ i.val).map (· * p.1)))
    (i : Fin (2 ^ k)) (h : i.val < cz.length) : z * z * cz[i.val] = zTwo X z i := by
  subst hcz
  simp only [concat_blocks X z bl hn]
  rw [getElem_flatten_block X (fun j b => (2 : Scalar) ^ b.val * z ^ j.val) i, zTwo]
  ring

/-- The `H` scalars: `z + y⁻ⁱ·(z²·c_i - b·s_i⁻¹)`, with `s` read backwards for `s⁻¹`. -/
theorem hs_list {k : ℕ} (u : ScalarVec k) (z y b : Scalar) (cz e : List Scalar)
    (hcz : cz.length = 2 ^ k) (he : e = List.ofFn fun i : Fin (2 ^ k) => 1 * y ^ i.val) :
    List.map (fun p => z + p.1.2 * (z * z * p.2 - b * p.1.1))
        (((List.ofFn (InnerProduct.s u)).reverse.zip e).zip cz) =
      List.ofFn fun i : Fin (2 ^ k) =>
        z + y ^ i.val * (z * z * cz[i.val]'(by omega) - b * (InnerProduct.s u i)⁻¹) := by
  subst he
  apply List.ext_getElem (by simp [hcz])
  intro i h1 h2
  simp only [List.length_ofFn] at h2
  simp only [List.getElem_map, List.getElem_zip, List.getElem_reverse, List.getElem_ofFn,
    List.length_ofFn, one_mul]
  have := s_rev u ⟨i, h2⟩
  simp only at this
  rw [this]

/-- The sdk's `delta` value is the spec's `δ`. -/
theorem delta_spec {k m : ℕ} (X : Instance k m) (bl : List Aeneas.Std.Usize)
    (hn : bl.map (·.val) = List.ofFn X.n) (y z : Scalar) :
    (z - z ^ 2) * ∑ x ∈ Finset.range (bl.map (·.val)).sum, y ^ x -
        ∑ x : Fin bl.length, z ^ (x.val + 3) * ∑ b ∈ Finset.range bl[x].val, (2 : Scalar) ^ b =
      δ X y z := by
  have hlen : bl.length = m := by simpa using congrArg List.length hn
  have hj : ∀ j (h : j < bl.length), bl[j].val = X.n ⟨j, by omega⟩ := by
    intro j h
    have := congrArg (fun l => l[j]?) hn
    simp [List.getElem?_eq_getElem h, show j < m by omega] at this
    exact this
  rw [δ, hn, List.sum_ofFn, X.sum_n, ← Fin.sum_univ_eq_sum_range (fun i => y ^ i)]
  congr 1
  refine Fintype.sum_equiv (finCongr hlen) _ _ fun x => ?_
  simp only [finCongr_apply, Fin.val_cast]
  rw [Fin.getElem_fin, hj x.val x.2, ← Fin.sum_univ_eq_sum_range (fun b => (2 : Scalar) ^ b)]
  rfl

theorem mapM_id_ofFn_some {α : Type} : ∀ {n : ℕ} (f : Fin n → α),
    List.mapM id (List.ofFn fun i => some (f i)) = some (List.ofFn f) := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih => intro f; simp [List.ofFn_succ, List.mapM_cons, ih]

/-- `msm` splits over equal-length prefixes. -/
theorem msm_append (s₁ s₂ : List Scalar) (p₁ p₂ : List Point) (h : s₁.length = p₁.length) :
    msm (s₁ ++ s₂) (p₁ ++ p₂) = msm s₁ p₁ + msm s₂ p₂ := by
  simp [msm, List.zipWith_append h]

/-- `msm` of two `ofFn`s: `Σᵢ fᵢ·Pᵢ`. -/
theorem msm_ofFn {n : ℕ} (f : Fin n → Scalar) (P : Fin n → Point) :
    msm (List.ofFn f) (List.ofFn P) = ∑ i, f i • P i := by
  induction n with
  | zero => simp [msm]
  | succ n ih =>
    simp only [msm] at ih ⊢
    simp [List.ofFn_succ, Fin.sum_univ_succ, ih]

/-- The sdk's `mega_check`, its scalars and points in the sdk's order (`cz`: `concat_z_and_2`, the
    `zTwo` without its `z²`), is the spec's batched check `d·E_t + E_P`. -/
theorem mega_check_eq {k m : ℕ} (X : Instance k m) (π : RangeProof.Proof k)
    (y z x w d : Scalar) (u : ScalarVec k) (cz : ScalarVec (2 ^ k))
    (hcz : ∀ i, z * z * cz i = zTwo X z i) :
    msm ([1, x, d * x, d * x * x, -π.μ - d * π.τ_x,
          w * (π.t_x - π.ipp.a * π.ipp.b) + d * (δ X y z - π.t_x)] ++
        List.ofFn (fun j => u j ^ 2) ++ List.ofFn (fun j => InnerProduct.batchInv u j ^ 2) ++
        List.ofFn (fun i => -z - π.ipp.a * InnerProduct.s u i) ++
        List.ofFn (fun i : Fin (2 ^ k) =>
          z + y⁻¹ ^ i.val * (z * z * cz i - π.ipp.b * (InnerProduct.s u i)⁻¹)) ++
        List.ofFn (fun j : Fin m => d * (z * z) * z ^ j.val))
      ([π.A, π.S, π.T_1, π.T_2, H, G] ++ List.ofFn π.ipp.L ++ List.ofFn π.ipp.R ++
        List.ofFn X.Gs ++ List.ofFn X.Hs ++ List.ofFn X.V) =
      d • tResidue X π y z x +
        InnerProduct.residue (ippInstance X π.A π.S π.t_x π.μ y z x w) π.ipp u := by
  simp only [List.append_assoc]
  rw [msm_append _ _ _ _ (by simp), msm_append _ _ _ _ (by simp), msm_append _ _ _ _ (by simp),
    msm_append _ _ _ _ (by simp), msm_append _ _ _ _ (by simp), msm_ofFn, msm_ofFn, msm_ofFn,
    msm_ofFn, msm_ofFn]
  simp only [msm, List.zipWith, List.sum_cons, List.sum_nil, tResidue, InnerProduct.residue,
    ippInstance, ipPoint]
  -- Each family's sum, as the spec's sums of the same atoms.
  have hG : ∑ i, (-z - π.ipp.a * InnerProduct.s u i) • X.Gs i =
      -(z • ∑ i, X.Gs i) - ∑ i, (π.ipp.a * InnerProduct.s u i) • X.Gs i := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, neg_smul]
  have hH : ∑ i : Fin (2 ^ k),
      (z + y⁻¹ ^ i.val * (z * z * cz i - π.ipp.b * (InnerProduct.s u i)⁻¹)) • X.Hs i =
      ∑ i : Fin (2 ^ k), (z + y⁻¹ ^ i.val * zTwo X z i) • X.Hs i -
        ∑ i : Fin (2 ^ k), (π.ipp.b * (InnerProduct.s u i)⁻¹) • y⁻¹ ^ i.val • X.Hs i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_smul, ← sub_smul, hcz i]
    congr 1; ring
  have hV : ∑ j : Fin m, (d * (z * z) * z ^ j.val) • X.V j = d • ∑ j, z ^ (j.val + 2) • X.V j := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_smul]; congr 1; ring
  rw [hG, hH, hV, Finset.sum_add_distrib]
  module

set_option allowUnsafeReducibility true in
attribute [local reducible] range_proof.range.RangeProof.verify.closure_3
  range_proof.range.RangeProof.verify.closure_4 range_proof.range.RangeProof.verify.closure_5
  alloc.vec.into_iter.IntoIter

open range_proof.range.RangeProof.verify curve25519_dalek.scalar.Scalar.Insts
  core.iter.traits.iterator merlin.transcript.Transcript.Insts curve25519_dalek.ristretto
  core.iter.adapters.zip core.iter.adapters.map in
set_option maxRecDepth 100000 in
/-- `RangeProof::verify` on well-formed inputs that pass the guards: the size checks, the
    transcript and `verification_scalars` go through, and the result is the spec's batched check
    `d·E_t + E_P = 0` at the spec's challenges. `hsize` bounds the `mega_check` points by
    `usize::MAX`, as the model's `collect` needs. -/
theorem verify_ok {k m : ℕ} (hk0 : 0 < k) (hk : k < 32)
    (proof : rust_extraction.RangeProof)
    (comms : alloc.vec.Vec rust_extraction.PedersenCommitment) (bl : alloc.vec.Vec Std.Usize)
    (t : merlin.transcript.Transcript) (X : spec.Instance k m) (π : spec.Proof k)
    (hV : comms.val = List.ofFn X.V) (hn : bl.val.map (·.val) = List.ofFn X.n)
    (hGs : X.Gs = fun i => rust_extraction.gensG i.val)
    (hHs : X.Hs = fun i => rust_extraction.gensH i.val)
    (hA : proof.A = compress π.A) (hS : proof.S = compress π.S)
    (hT1 : proof.T_1 = compress π.T_1) (hT2 : proof.T_2 = compress π.T_2)
    (htx : proof.t_x = π.t_x) (hτ : proof.t_x_blinding = π.τ_x) (hμ : proof.e_blinding = π.μ)
    (hL : proof.ipp_proof.L_vec.val = List.ofFn fun j => compress (π.ipp.L j))
    (hR : proof.ipp_proof.R_vec.val = List.ofFn fun j => compress (π.ipp.R j))
    (ha : proof.ipp_proof.a = π.ipp.a) (hb : proof.ipp_proof.b = π.ipp.b)
    (hguard : spec.inputGuard X ∧ spec.pointGuard π ∧ InnerProduct.roundGuard π.ipp)
    (hsize : 6 + 2 * k + 2 * 2 ^ k + m ≤ Usize.max) :
    let ch := spec.challenges t π
    ∃ t', rust_extraction.verify proof comms bl t =
      ok (if ch.d • spec.tResidue X π ch.y ch.z ch.x +
          InnerProduct.residue (spec.ippInstance X π.A π.S π.t_x π.μ ch.y ch.z ch.x ch.w) π.ipp
            ch.u = 0
        then .Ok () else .Err .AlgebraicRelation, t') := by
  intro ch
  -- The size checks pass: equal lengths, no identity commitment, `nm = 2^k`.
  have hm : comms.val.length = m := by simp [hV]
  have hbm : bl.val.length = m := by simpa using congrArg List.length hn
  have hlen : alloc.vec.Vec.len comms = alloc.vec.Vec.len bl := by
    apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hm, hbm]
  have hany : (0 : Point) ∉ comms.val := by
    rw [hV, List.mem_ofFn]; rintro ⟨j, hj⟩; exact hguard.1 j hj
  obtain ⟨it', hit⟩ := any_identity comms.deref comms.val.length 0 (by simp [alloc.vec.Vec.deref])
  have hsum : (bl.val.map (·.val)).sum = 2 ^ k := by rw [hn, List.sum_ofFn, X.sum_n]
  have h32 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hk
  have hmax : 2 ^ 32 ≤ Usize.max + 1 := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;>
      simp [U32.max, U64.max, U32.numBits, U64.numBits]
  obtain ⟨nm, hnm, hnmv⟩ := sum_slice_eq bl.deref (by simp [alloc.vec.Vec.deref]; omega)
  have hdv : ∀ {T : Type} (v : alloc.vec.Vec T), v.deref.val = v.val := fun v =>
    Slice.from_val _ v.property
  rw [hdv, hsum] at hnmv
  simp only [hdv, List.drop_zero, hany, decide_false] at hit
  unfold range_proof.range.RangeProof.verify
  have hpow : core.num.Usize.is_power_of_two nm = ok true := by
    simp only [core.num.Usize.is_power_of_two, UScalar.is_power_of_two, hnmv]
    simp [show (2 ^ k).isPowerOfTwo from ⟨k, rfl⟩]
  have hgens : range_proof.generators.RangeProofGens.new nm = ok (.Ok ⟨nm⟩) := by
    simp only [range_proof.generators.RangeProofGens.new,
      show ¬ nm.val > U32.max by simp [U32.max, U32.numBits, UScalarTy.numBits]; omega, ite_false]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ite_false, core.slice.Slice.iter, bind_ok,
    hit, hnm, hpow, ite_true, hgens, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch]
  have hu : (UScalar.cast UScalarTy.U64 nm).val = 2 ^ k := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hnmv]; simp; omega)]; exact hnmv
  obtain ⟨lA, lS, ly, lz, lT1, lT2, lx, ltx, ltxb, leb, lw, lc, la, lb, ld, lL, lR, lu⟩ := labels
  obtain ⟨hA0, hS0, hT10, hT20⟩ := hguard.2.1
  simp only [ite_false, lift, bind_ok,
    TranscriptProtocol.range_proof_domain_separator, hu,
    Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point,
    TranscriptProtocol.validate_and_append_point, validateAndAppendPoint, hA, hS,
    isIdentity_compress,
    hA0, hS0, ite_false, lA, lS, TranscriptProtocol.challenge_scalar, ly, lz]
  simp
  generalize hcy : challengeScalar _ [121] = cy
  obtain ⟨y, t4⟩ := cy
  simp
  generalize hcz : challengeScalar t4 [122] = cz
  obtain ⟨z, t5⟩ := cz
  simp [hT1, hT2, isIdentity_compress, hT10, hT20, lT1, lT2, lx, ltx, ltxb, leb, lw, lc]
  generalize hcx : challengeScalar _ [120] = cx
  obtain ⟨x, t8⟩ := cx
  simp
  generalize hcw : challengeScalar _ [119] = cw
  obtain ⟨w, t12⟩ := cw
  simp
  generalize hcc : challengeScalar t12 [99] = cc
  obtain ⟨c, t13⟩ := cc
  simp
  obtain ⟨xsq, xisq, sv, hvs, hxsq, hxisq, hsv⟩ :=
    (verification_scalars_eq hk0 hk proof.ipp_proof π.ipp hL hR nm hnmv t13).1 hguard.2.2
  simp [hvs, la, lb, ld]
  generalize hcd : challengeScalar _ [100] = cd
  obtain ⟨d, t17⟩ := cd
  simp
  -- The named challenges are the spec's.
  have hch : RangeProof.challenges t π = ⟨y, z, x, w, InnerProduct.challenges t13 π.ipp, d⟩ := by
    rw [htx, hτ, hμ] at hcw
    rw [ha, hb] at hcd
    simp only [RangeProof.challenges, RangeProof.challengeYZ, RangeProof.challengeX,
      RangeProof.challengeW, InnerProduct.challenges]
    simp only [hcy, hcz, hcx, hcw, hcc, hcd]
  simp only [range_proof.util.exp_iter, curve25519_dalek.scalar.Scalar.ONE, bind_ok,
    Iterator.zip.trait_default,
    Iterator.zip.default,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Iterator.flat_map.default,
    Iterator.map.default,
    Iterator.rev.trait_default, Iterator.rev.default,
    Iterator.take.trait_default,
    Iterator.take.default,
    Iterator.chain.default, core.iter.sources.once.once,
    alloc.vec.IntoIteratorVec.into_iter]
  obtain ⟨cz, hczr, hczv⟩ := concat_eq z bl.deref (by rw [hdv, hsum]; omega)
  have hdelta : range_proof.range.delta bl.deref y z = ok (δ X y z) := by
    rw [delta_eq bl.deref y z (by rw [hdv, hsum]; omega),
      delta_spec X bl.deref.val (by rw [hdv]; exact hn) y z]
  obtain ⟨Gv, hGv, hGvv⟩ := gens_points range_proof.generators.gensG nm
    closure_6.Insts.CoreOpsFunctionFnMutTupleShared0RistrettoPointOptionRistrettoPoint
    () (fun _ => rfl)
  obtain ⟨Hv, hHv, hHvv⟩ := gens_points range_proof.generators.gensH nm
    closure_7.Insts.CoreOpsFunctionFnMutTupleShared0RistrettoPointOptionRistrettoPoint
    () (fun _ => rfl)
  simp only [CoreOpsArithMulScalarScalar.mul,
    CoreOpsArithNegScalar.neg,
    CoreOpsArithSubScalarScalar.sub,
    CoreOpsArithAddScalarScalar.add,
    curve25519_dalek.scalar.Scalar.invert, liftFun1, liftFun2, bind_ok, hczr,
    hdelta,
    range_proof.generators.RangeProofGens.G, range_proof.generators.RangeProofGens.H, hGv, hHv,
    curve25519_dalek.ristretto.CompressedRistretto.decompress, decompress_compress,
    encryption.pedersen.pedersen_h, encryption.pedersen.G,
    curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT]
  have hczv' : cz.val = ((List.ofFn fun i : Fin bl.val.length => 1 * z ^ i.val).zip bl.val).flatMap
      (fun p => (List.ofFn fun i : Fin p.2.val => 1 * (2 : Scalar) ^ i.val).map (· * p.1)) := by
    rw [hczv, hdv]
  have hczlen : cz.val.length = 2 ^ k := by
    rw [hczv', concat_blocks X z bl.val hn]
    simp [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn, X.sum_n]
  rw [optional_msm_eq _ _ ?hs ?hp ?hlen ?hmax]
  case hs =>
    have hrev := yields_rev_slice
      (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Scalar))
      (fun _ => rfl)
      _ sv.deref 0 rfl
    have hz2 := yields_zip_exp _ y⁻¹ (Zip.Insts.CoreIterTraitsIteratorIteratorPair _ _)
      rfl hrev 1
    have hz3 := yields_zip _ _ (Zip.Insts.CoreIterTraitsIteratorIteratorPair _ _)
      rfl hz2 (yields_slice cz.deref _ 0 rfl) (by simp [hdv, hsv, hczlen])
    apply yields_chain _ _ _ rfl
    · apply yields_chain _ _ _ rfl
      · apply yields_chain _ _ _ rfl
        · apply yields_chain _ _ _ rfl
          · apply yields_chain _ _ _ rfl
            · apply yields_chain _ _ _ rfl
              · apply yields_chain _ _ _ rfl
                · apply yields_chain _ _ _ rfl
                  · apply yields_chain _ _ _ rfl
                    · apply yields_chain _ _ _ rfl
                      · exact yields_once _ rfl _
                      · exact yields_once _ rfl _
                    · exact yields_once _ rfl _
                  · exact yields_once _ rfl _
                · exact yields_once _ rfl _
              · exact yields_once _ rfl _
            · exact yields_map _ _ id () (fun _ => rfl) _ rfl (yields_slice _ _ 0 rfl)
          · exact yields_map _ _ id () (fun _ => rfl) _ rfl (yields_slice _ _ 0 rfl)
        · refine yields_map _ _ (fun x => -z - proof.ipp_proof.a * x) _ ?_
            (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl (yields_slice _ _ 0 rfl)
          intro _
          open closure_3.Insts in
          simp [CoreOpsFunctionFnMutTupleShared0ScalarScalar.call_mut,
            CoreOpsArithMulSharedBScalarScalar.mul, CoreOpsArithSubScalarScalar.sub, liftFun2]
      · refine yields_map _ _
          (fun p => z + p.1.2 * (z * z * p.2 - proof.ipp_proof.b * p.1.1)) _ ?_
          (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl hz3
        intro ⟨⟨_, _⟩, _⟩
        open closure_4.Insts in
        simp [CoreOpsFunctionFnMutTuplePairPairShared0ScalarScalarShared1ScalarScalar.call_mut,
          CoreOpsArithMulSharedBScalarScalar.mul, CoreOpsArithMulScalarScalar.mul,
          CoreOpsArithSubScalarScalar.sub, CoreOpsArithAddScalarScalar.add, liftFun2]
    · refine yields_map _ _ (fun x => d * (z * z) * x) _ ?_
        (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl (yields_take_exp z m _ 1 (by simp [hbm]))
      intro _
      open closure_5.Insts in
      simp [CoreOpsFunctionFnMutTupleScalarScalar.call_mut, CoreOpsArithMulScalarScalar.mul,
        liftFun2]
  case hp =>
    apply yields_chain _ _ _ rfl
    · apply yields_chain _ _ _ rfl
      · apply yields_chain _ _ _ rfl
        · apply yields_chain _ _ _ rfl
          · apply yields_chain _ _ _ rfl
            · apply yields_chain _ _ _ rfl
              · apply yields_chain _ _ _ rfl
                · apply yields_chain _ _ _ rfl
                  · apply yields_chain _ _ _ rfl
                    · apply yields_chain _ _ _ rfl
                      · exact yields_once _ rfl _
                      · exact yields_once _ rfl _
                    · exact yields_once _ rfl _
                  · exact yields_once _ rfl _
                · exact yields_once _ rfl _
              · exact yields_once _ rfl _
            · refine yields_map _ _ decompress () ?_
                (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl (yields_slice _ _ 0 rfl)
              intro _
              open closure_10.Insts in
              simp [
                CoreOpsFunctionFnMutTupleShared0CompressedRistrettoOptionRistrettoPoint.call_mut,
                CompressedRistretto.decompress, liftFun1]
          · refine yields_map _ _ decompress () ?_
              (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl (yields_slice _ _ 0 rfl)
            intro _
            open closure_11.Insts in
            simp [CoreOpsFunctionFnMutTupleShared0CompressedRistrettoOptionRistrettoPoint.call_mut,
              CompressedRistretto.decompress, liftFun1]
        · exact yields_vec Gv
      · exact yields_vec Hv
    · refine yields_map _ _ some () ?_ (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl
        (yields_slice _ _ 0 rfl)
      intro _
      open closure_12.Insts in
      simp [CoreOpsFunctionFnMutTupleShared0Shared1PedersenCommitmentOptionRistrettoPoint.call_mut,
        encryption.pedersen.PedersenCommitment.get_point]
  case hlen => simp [hdv, hxsq, hxisq, hsv, hczlen, hL, hR, hGvv, hHvv, hV, hnmv]
  case hmax =>
    simp [hdv, hL, hR, hGvv, hHvv, hV, hnmv]
    omega
  simp only [List.drop_zero, hdv, hL, hR, hxsq, hxisq, hsv, hV, hGvv, hHvv, List.map_ofFn,
    Function.comp_def, decompress_compress, id_eq, Fin.val_cast]
  simp only [List.mapM_append, mapM_id_ofFn_some, List.singleton_append, List.mapM_cons, id_eq,
    List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some]
  -- The generators, over `Fin (2^k)`.
  rw [ofFn_congr_len hnmv (fun i => range_proof.generators.gensG i),
    ofFn_congr_len hnmv (fun i => range_proof.generators.gensH i),
    show (List.ofFn fun i : Fin (2 ^ k) => rust_extraction.gensG i.val) = List.ofFn X.Gs
      by rw [hGs],
    show (List.ofFn fun i : Fin (2 ^ k) => rust_extraction.gensH i.val) = List.ofFn X.Hs
      by rw [hHs]]
  -- The scalars, in the spec's form.
  rw [hs_list _ z y⁻¹ proof.ipp_proof.b cz.val _ hczlen
      (List.ext_getElem (by simp) (fun i h1 h2 => by simp))]
  set u := InnerProduct.challenges t13 π.ipp
  have hm := mega_check_eq X π y z x w d u (fun i => cz.val[i.val]'(by omega))
    (fun i => concat_zTwo X z bl.val hn cz.val hczv' i _)
  simp only [ha, hb, htx, hτ, hμ, one_mul] at hm ⊢
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hm ⊢
  rw [hm]
  refine ⟨t17, ?_⟩
  simp only [ch, hch]
  simp [core.option.Option.ok_or, curve25519_dalek.traits.IsIdentity.Blanket.is_identity,
    RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity,
    RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq, liftFun2]
  split_ifs <;> rfl

/-- `mapM id` is `none` as soon as one item is. -/
theorem mapM_id_none {α : Type} : ∀ (l : List (Option α)), none ∈ l → l.mapM id = none := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    intro h
    cases a with
    | none => simp [List.mapM_cons]
    | some a =>
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      simp [List.mapM_cons, ih h]

open range_proof.range.RangeProof.verify curve25519_dalek.scalar.Scalar.Insts
  core.iter.traits.iterator merlin.transcript.Transcript.Insts curve25519_dalek.ristretto
  core.iter.adapters.zip core.iter.adapters.map in
set_option maxRecDepth 100000 in
/-- `RangeProof::verify` on inputs that pass the size checks and the guards, but with a point
    that does not decompress: an error (`mega_check`'s multiscalar multiplication is `None`). -/
theorem verify_err_decompress {k m : ℕ} (hk0 : 0 < k) (hk : k < 32)
    (proof : rust_extraction.RangeProof)
    (comms : alloc.vec.Vec rust_extraction.PedersenCommitment) (bl : alloc.vec.Vec Std.Usize)
    (t : merlin.transcript.Transcript) (X : spec.Instance k m)
    (hV : comms.val = List.ofFn X.V) (hn : bl.val.map (·.val) = List.ofFn X.n)
    (Lc Rc : Fin k → CompressedPoint)
    (hL : proof.ipp_proof.L_vec.val = List.ofFn Lc)
    (hR : proof.ipp_proof.R_vec.val = List.ofFn Rc)
    (hA0 : ¬ isIdentity proof.A) (hS0 : ¬ isIdentity proof.S)
    (hT10 : ¬ isIdentity proof.T_1) (hT20 : ¬ isIdentity proof.T_2)
    (hguard : inputGuard X ∧ ZkSdk.Bridge.InnerProduct.roundGuardC Lc Rc)
    (hnd : decompress proof.A = none ∨ decompress proof.S = none ∨ decompress proof.T_1 = none ∨
      decompress proof.T_2 = none ∨ (∃ j, decompress (Lc j) = none) ∨
      ∃ j, decompress (Rc j) = none)
    (hsize : 6 + 2 * k + 2 * 2 ^ k + m ≤ Usize.max) :
    ∃ e t', rust_extraction.verify proof comms bl t = ok (.Err e, t') := by
  -- The size checks pass: equal lengths, no identity commitment, `nm = 2^k`.
  have hm : comms.val.length = m := by simp [hV]
  have hbm : bl.val.length = m := by simpa using congrArg List.length hn
  have hlen : alloc.vec.Vec.len comms = alloc.vec.Vec.len bl := by
    apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hm, hbm]
  have hany : (0 : Point) ∉ comms.val := by
    rw [hV, List.mem_ofFn]; rintro ⟨j, hj⟩; exact hguard.1 j hj
  obtain ⟨it', hit⟩ := any_identity comms.deref comms.val.length 0 (by simp [alloc.vec.Vec.deref])
  have hsum : (bl.val.map (·.val)).sum = 2 ^ k := by rw [hn, List.sum_ofFn, X.sum_n]
  have h32 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hk
  have hmax : 2 ^ 32 ≤ Usize.max + 1 := by
    rcases Usize.bounds_eq with h | h <;> rw [h] <;>
      simp [U32.max, U64.max, U32.numBits, U64.numBits]
  obtain ⟨nm, hnm, hnmv⟩ := sum_slice_eq bl.deref (by simp [alloc.vec.Vec.deref]; omega)
  have hdv : ∀ {T : Type} (v : alloc.vec.Vec T), v.deref.val = v.val := fun v =>
    Slice.from_val _ v.property
  rw [hdv, hsum] at hnmv
  simp only [hdv, List.drop_zero, hany, decide_false] at hit
  unfold range_proof.range.RangeProof.verify
  have hpow : core.num.Usize.is_power_of_two nm = ok true := by
    simp only [core.num.Usize.is_power_of_two, UScalar.is_power_of_two, hnmv]
    simp [show (2 ^ k).isPowerOfTwo from ⟨k, rfl⟩]
  have hgens : range_proof.generators.RangeProofGens.new nm = ok (.Ok ⟨nm⟩) := by
    simp only [range_proof.generators.RangeProofGens.new,
      show ¬ nm.val > U32.max by simp [U32.max, U32.numBits, UScalarTy.numBits]; omega, ite_false]
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ite_false, core.slice.Slice.iter, bind_ok,
    hit, hnm, hpow, ite_true, hgens, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch]
  have hu : (UScalar.cast UScalarTy.U64 nm).val = 2 ^ k := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hnmv]; simp; omega)]; exact hnmv
  obtain ⟨lA, lS, ly, lz, lT1, lT2, lx, ltx, ltxb, leb, lw, lc, la, lb, ld, lL, lR, lu⟩ := labels
  simp only [ite_false, lift, bind_ok,
    TranscriptProtocol.range_proof_domain_separator, hu,
    Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point,
    TranscriptProtocol.validate_and_append_point, validateAndAppendPoint,
    hA0, hS0, ite_false, lA, lS, TranscriptProtocol.challenge_scalar, ly, lz]
  simp
  generalize hcy : challengeScalar _ [121] = cy
  obtain ⟨y, t4⟩ := cy
  simp
  generalize hcz : challengeScalar t4 [122] = cz
  obtain ⟨z, t5⟩ := cz
  simp [hT10, hT20, lT1, lT2, lx, ltx, ltxb, leb, lw, lc]
  generalize hcx : challengeScalar _ [120] = cx
  obtain ⟨x, t8⟩ := cx
  simp
  generalize hcw : challengeScalar _ [119] = cw
  obtain ⟨w, t12⟩ := cw
  simp
  generalize hcc : challengeScalar t12 [99] = cc
  obtain ⟨c, t13⟩ := cc
  simp
  obtain ⟨xsq, xisq, sv, hvs, hxsq, hxisq, hsv⟩ :=
    (verification_scalars_eqC hk0 hk proof.ipp_proof Lc Rc hL hR nm hnmv t13).1 hguard.2
  simp [hvs, la, lb, ld]
  generalize hcd : challengeScalar _ [100] = cd
  obtain ⟨d, t17⟩ := cd
  simp
  simp only [range_proof.util.exp_iter, curve25519_dalek.scalar.Scalar.ONE, bind_ok,
    Iterator.zip.trait_default,
    Iterator.zip.default,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    Iterator.flat_map.default,
    Iterator.map.default,
    Iterator.rev.trait_default, Iterator.rev.default,
    Iterator.take.trait_default,
    Iterator.take.default,
    Iterator.chain.default, core.iter.sources.once.once,
    alloc.vec.IntoIteratorVec.into_iter]
  obtain ⟨cz, hczr, hczv⟩ := concat_eq z bl.deref (by rw [hdv, hsum]; omega)
  have hdelta : range_proof.range.delta bl.deref y z = ok (δ X y z) := by
    rw [delta_eq bl.deref y z (by rw [hdv, hsum]; omega),
      delta_spec X bl.deref.val (by rw [hdv]; exact hn) y z]
  obtain ⟨Gv, hGv, hGvv⟩ := gens_points range_proof.generators.gensG nm
    closure_6.Insts.CoreOpsFunctionFnMutTupleShared0RistrettoPointOptionRistrettoPoint
    () (fun _ => rfl)
  obtain ⟨Hv, hHv, hHvv⟩ := gens_points range_proof.generators.gensH nm
    closure_7.Insts.CoreOpsFunctionFnMutTupleShared0RistrettoPointOptionRistrettoPoint
    () (fun _ => rfl)
  simp only [CoreOpsArithMulScalarScalar.mul,
    CoreOpsArithNegScalar.neg,
    CoreOpsArithSubScalarScalar.sub,
    CoreOpsArithAddScalarScalar.add,
    curve25519_dalek.scalar.Scalar.invert, liftFun1, liftFun2, bind_ok, hczr,
    hdelta,
    range_proof.generators.RangeProofGens.G, range_proof.generators.RangeProofGens.H, hGv, hHv,
    curve25519_dalek.ristretto.CompressedRistretto.decompress,
    encryption.pedersen.pedersen_h, encryption.pedersen.G,
    curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT]
  have hczv' : cz.val = ((List.ofFn fun i : Fin bl.val.length => 1 * z ^ i.val).zip bl.val).flatMap
      (fun p => (List.ofFn fun i : Fin p.2.val => 1 * (2 : Scalar) ^ i.val).map (· * p.1)) := by
    rw [hczv, hdv]
  have hczlen : cz.val.length = 2 ^ k := by
    rw [hczv', concat_blocks X z bl.val hn]
    simp [List.length_flatten, List.map_ofFn, Function.comp_def, List.sum_ofFn, X.sum_n]
  rw [optional_msm_eq _ _ ?hs ?hp ?hlen ?hmax]
  case hs =>
    have hrev := yields_rev_slice
      (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator
        (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT Scalar))
      (fun _ => rfl)
      _ sv.deref 0 rfl
    have hz2 := yields_zip_exp _ y⁻¹ (Zip.Insts.CoreIterTraitsIteratorIteratorPair _ _)
      rfl hrev 1
    have hz3 := yields_zip _ _ (Zip.Insts.CoreIterTraitsIteratorIteratorPair _ _)
      rfl hz2 (yields_slice cz.deref _ 0 rfl) (by simp [hdv, hsv, hczlen])
    apply yields_chain _ _ _ rfl
    · apply yields_chain _ _ _ rfl
      · apply yields_chain _ _ _ rfl
        · apply yields_chain _ _ _ rfl
          · apply yields_chain _ _ _ rfl
            · apply yields_chain _ _ _ rfl
              · apply yields_chain _ _ _ rfl
                · apply yields_chain _ _ _ rfl
                  · apply yields_chain _ _ _ rfl
                    · apply yields_chain _ _ _ rfl
                      · exact yields_once _ rfl _
                      · exact yields_once _ rfl _
                    · exact yields_once _ rfl _
                  · exact yields_once _ rfl _
                · exact yields_once _ rfl _
              · exact yields_once _ rfl _
            · exact yields_map _ _ id () (fun _ => rfl) _ rfl (yields_slice _ _ 0 rfl)
          · exact yields_map _ _ id () (fun _ => rfl) _ rfl (yields_slice _ _ 0 rfl)
        · refine yields_map _ _ (fun x => -z - proof.ipp_proof.a * x) _ ?_
            (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl (yields_slice _ _ 0 rfl)
          intro _
          open closure_3.Insts in
          simp [CoreOpsFunctionFnMutTupleShared0ScalarScalar.call_mut,
            CoreOpsArithMulSharedBScalarScalar.mul, CoreOpsArithSubScalarScalar.sub, liftFun2]
      · refine yields_map _ _
          (fun p => z + p.1.2 * (z * z * p.2 - proof.ipp_proof.b * p.1.1)) _ ?_
          (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl hz3
        intro ⟨⟨_, _⟩, _⟩
        open closure_4.Insts in
        simp [CoreOpsFunctionFnMutTuplePairPairShared0ScalarScalarShared1ScalarScalar.call_mut,
          CoreOpsArithMulSharedBScalarScalar.mul, CoreOpsArithMulScalarScalar.mul,
          CoreOpsArithSubScalarScalar.sub, CoreOpsArithAddScalarScalar.add, liftFun2]
    · refine yields_map _ _ (fun x => d * (z * z) * x) _ ?_
        (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl (yields_take_exp z m _ 1 (by simp [hbm]))
      intro _
      open closure_5.Insts in
      simp [CoreOpsFunctionFnMutTupleScalarScalar.call_mut, CoreOpsArithMulScalarScalar.mul,
        liftFun2]
  case hp =>
    apply yields_chain _ _ _ rfl
    · apply yields_chain _ _ _ rfl
      · apply yields_chain _ _ _ rfl
        · apply yields_chain _ _ _ rfl
          · apply yields_chain _ _ _ rfl
            · apply yields_chain _ _ _ rfl
              · apply yields_chain _ _ _ rfl
                · apply yields_chain _ _ _ rfl
                  · apply yields_chain _ _ _ rfl
                    · apply yields_chain _ _ _ rfl
                      · exact yields_once _ rfl _
                      · exact yields_once _ rfl _
                    · exact yields_once _ rfl _
                  · exact yields_once _ rfl _
                · exact yields_once _ rfl _
              · exact yields_once _ rfl _
            · refine yields_map _ _ decompress () ?_
                (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl (yields_slice _ _ 0 rfl)
              intro _
              open closure_10.Insts in
              simp [
                CoreOpsFunctionFnMutTupleShared0CompressedRistrettoOptionRistrettoPoint.call_mut,
                CompressedRistretto.decompress, liftFun1]
          · refine yields_map _ _ decompress () ?_
              (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl (yields_slice _ _ 0 rfl)
            intro _
            open closure_11.Insts in
            simp [CoreOpsFunctionFnMutTupleShared0CompressedRistrettoOptionRistrettoPoint.call_mut,
              CompressedRistretto.decompress, liftFun1]
        · exact yields_vec Gv
      · exact yields_vec Hv
    · refine yields_map _ _ some () ?_ (Map.Insts.CoreIterTraitsIteratorIterator _ _) rfl
        (yields_slice _ _ 0 rfl)
      intro _
      open closure_12.Insts in
      simp [CoreOpsFunctionFnMutTupleShared0Shared1PedersenCommitmentOptionRistrettoPoint.call_mut,
        encryption.pedersen.PedersenCommitment.get_point]
  case hlen => simp [hdv, hxsq, hxisq, hsv, hczlen, hL, hR, hGvv, hHvv, hV, hnmv]
  case hmax =>
    simp [hdv, hL, hR, hGvv, hHvv, hV, hnmv]
    omega
  simp only [List.drop_zero, hdv, hL, hR, hV, hGvv, hHvv, List.map_ofFn, Function.comp_def]
  -- A point that does not decompress makes the multiscalar multiplication `None`.
  rw [mapM_id_none _ (by
    simp only [List.mem_append, List.mem_cons, List.mem_ofFn, List.not_mem_nil, or_false]
    rcases hnd with h | h | h | h | ⟨j, h⟩ | ⟨j, h⟩
    · simp [h]
    · simp [h]
    · simp [h]
    · simp [h]
    · have hj : ∃ i, decompress (Lc i) = none := ⟨j, h⟩
      simp [hj]
    · have hj : ∃ i, decompress (Rc i) = none := ⟨j, h⟩
      simp [hj])]
  simp [core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

open merlin.transcript.Transcript.Insts range_proof.range.RangeProof.verify.closure_1.Insts in
set_option maxRecDepth 100000 in
/-- `RangeProof::verify` errs on an identity commitment, `nm = 2^k` past `u32::MAX`, an identity
    `A`, `S`, `T_1` or `T_2`, or when `verification_scalars` errs for `n = 2^k`. -/
theorem verify_err_early {k m : ℕ}
    (proof : rust_extraction.RangeProof)
    (comms : alloc.vec.Vec rust_extraction.PedersenCommitment) (bl : alloc.vec.Vec Std.Usize)
    (t : merlin.transcript.Transcript) (X : spec.Instance k m)
    (hV : comms.val = List.ofFn X.V) (hn : bl.val.map (·.val) = List.ofFn X.n)
    (hsize : 6 + 2 * k + 2 * 2 ^ k + m ≤ Usize.max)
    (h : ¬ inputGuard X ∨ 32 ≤ k ∨ isIdentity proof.A ∨ isIdentity proof.S ∨
      isIdentity proof.T_1 ∨ isIdentity proof.T_2 ∨
      ∀ (n : Std.Usize) (t' : merlin.transcript.Transcript), n.val = 2 ^ k →
        ∃ e t'', range_proof.inner_product.InnerProductProof.verification_scalars
          proof.ipp_proof n t' = ok (.Err e, t'')) :
    ∃ e t', rust_extraction.verify proof comms bl t = ok (.Err e, t') := by
  have hm : comms.val.length = m := by simp [hV]
  have hbm : bl.val.length = m := by simpa using congrArg List.length hn
  have hlen : alloc.vec.Vec.len comms = alloc.vec.Vec.len bl := by
    apply UScalar.eq_of_val_eq; simp [alloc.vec.Vec.len, hm, hbm]
  obtain ⟨it', hit⟩ := any_identity comms.deref comms.val.length 0 (by simp [alloc.vec.Vec.deref])
  have hsum : (bl.val.map (·.val)).sum = 2 ^ k := by rw [hn, List.sum_ofFn, X.sum_n]
  have hk2 : 2 ^ k ≤ Usize.max := by omega
  obtain ⟨nm, hnm, hnmv⟩ := sum_slice_eq bl.deref (by simp [alloc.vec.Vec.deref]; omega)
  have hdv : ∀ {T : Type} (v : alloc.vec.Vec T), v.deref.val = v.val := fun v =>
    Slice.from_val _ v.property
  rw [hdv, hsum] at hnmv
  simp only [hdv, List.drop_zero] at hit
  unfold range_proof.range.RangeProof.verify
  have hpow : core.num.Usize.is_power_of_two nm = ok true := by
    simp only [core.num.Usize.is_power_of_two, UScalar.is_power_of_two, hnmv]
    simp [show (2 ^ k).isPowerOfTwo from ⟨k, rfl⟩]
  -- An identity commitment: `any` finds it.
  by_cases hX : inputGuard X
  swap
  · have hz : (0 : Point) ∈ comms.val := by
      rw [hV, List.mem_ofFn]; simpa [inputGuard] using hX
    simp [hlen, core.slice.Slice.iter, hit, hz]
  have hany : (0 : Point) ∉ comms.val := by
    rw [hV, List.mem_ofFn]; rintro ⟨j, hj⟩; exact hX j hj
  -- `nm` past `u32::MAX`: the generators err.
  by_cases hk : 32 ≤ k
  · have hbig : nm.val > U32.max := by
      have : 2 ^ 32 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      simp [U32.max, U32.numBits, UScalarTy.numBits]; omega
    simp [hlen, core.slice.Slice.iter, hit, hany, hnm, hpow,
      range_proof.generators.RangeProofGens.new, hbig, core.result.Result.map_err,
      core.result.Result.Insts.CoreOpsTry.branch,
      CoreOpsFunctionFnOnceTupleRangeProofGeneratorErrorRangeProofVerificationError.call_once,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  push Not at hk
  have h32 : 2 ^ k < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) hk
  have hgens : range_proof.generators.RangeProofGens.new nm = ok (.Ok ⟨nm⟩) := by
    simp only [range_proof.generators.RangeProofGens.new,
      show ¬ nm.val > U32.max by simp [U32.max, U32.numBits, UScalarTy.numBits]; omega, ite_false]
  have hit' := hit
  simp only [hany, decide_false] at hit'
  simp only [hlen, bne_self_eq_false, Bool.false_eq_true, ite_false, core.slice.Slice.iter, bind_ok,
    hit', hnm, hpow, ite_true, hgens, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch]
  have hu : (UScalar.cast UScalarTy.U64 nm).val = 2 ^ k := by
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by rw [hnmv]; simp; omega)]; exact hnmv
  obtain ⟨lA, lS, ly, lz, lT1, lT2, lx, ltx, ltxb, leb, lw, lc, la, lb, ld, lL, lR, lu⟩ := labels
  -- An identity `A` or `S`.
  by_cases hA : isIdentity proof.A
  · simp [lift, hu, Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point,
      TranscriptProtocol.validate_and_append_point, validateAndAppendPoint, hA,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      range_proof.errors.RangeProofVerificationError.Insts.CoreConvertFromTranscriptError.from]
  by_cases hS : isIdentity proof.S
  · simp [lift, hu, Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point,
      TranscriptProtocol.validate_and_append_point, validateAndAppendPoint, hA, hS,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      range_proof.errors.RangeProofVerificationError.Insts.CoreConvertFromTranscriptError.from]
  simp only [ite_false, lift, bind_ok, TranscriptProtocol.range_proof_domain_separator, hu,
    Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point,
    TranscriptProtocol.validate_and_append_point, validateAndAppendPoint, hA, hS, lA, lS,
    TranscriptProtocol.challenge_scalar, ly, lz]
  simp
  generalize hcy : challengeScalar _ [121] = cy
  obtain ⟨y, t4⟩ := cy
  simp
  generalize hcz : challengeScalar t4 [122] = cz
  obtain ⟨z, t5⟩ := cz
  -- An identity `T_1` or `T_2`.
  by_cases hT1 : isIdentity proof.T_1
  · simp [hT1, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      range_proof.errors.RangeProofVerificationError.Insts.CoreConvertFromTranscriptError.from]
    simp [curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul,
      curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithNegScalar.neg, liftFun1, liftFun2]
  by_cases hT2 : isIdentity proof.T_2
  · simp [hT1, hT2, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      range_proof.errors.RangeProofVerificationError.Insts.CoreConvertFromTranscriptError.from]
    simp [curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul,
      curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithNegScalar.neg, liftFun1, liftFun2]
  simp [hT1, hT2, lT1, lT2, lx, ltx, ltxb, leb, lw, lc]
  generalize hcx : challengeScalar _ [120] = cx
  obtain ⟨x, t8⟩ := cx
  simp
  generalize hcw : challengeScalar _ [119] = cw
  obtain ⟨w, t12⟩ := cw
  simp
  generalize hcc : challengeScalar t12 [99] = cc
  obtain ⟨c, t13⟩ := cc
  simp
  -- `verification_scalars` errs.
  have hvs : ∃ e t'', range_proof.inner_product.InnerProductProof.verification_scalars
      proof.ipp_proof nm t13 = ok (.Err e, t'') := by
    rcases h with h | h | h | h | h | h | h
    · exact (h hX).elim
    · omega
    · exact absurd h hA
    · exact absurd h hS
    · exact absurd h hT1
    · exact absurd h hT2
    · exact h nm t13 hnmv
  obtain ⟨e, t'', hvs⟩ := hvs
  simp [hvs, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithNegScalar.neg, liftFun1, liftFun2]

/-- Bytes do not decompress, or are a point's encoding. -/
theorem decompress_cases (c : CompressedPoint) : decompress c = none ∨ ∃ Y, compress Y = c := by
  cases h : decompress c
  exacts [.inl rfl, .inr ⟨_, compress_decompress h⟩]

/-- A verifier that never returns `Err`: `0 < k < 32`, the input guard holds, and the proof is the
    encoding of a proof `π` that passes `pointGuard` and `roundGuard`. -/
theorem verify_shape {k m : ℕ} (proof : rust_extraction.RangeProof)
    (comms : alloc.vec.Vec rust_extraction.PedersenCommitment) (bl : alloc.vec.Vec Std.Usize)
    (t : merlin.transcript.Transcript) (X : spec.Instance k m)
    (hV : comms.val = List.ofFn X.V) (hn : bl.val.map (·.val) = List.ofFn X.n)
    (hsize : 6 + 2 * k + 2 * 2 ^ k + m ≤ Usize.max)
    (hne : ∀ e t'', rust_extraction.verify proof comms bl t ≠ ok (.Err e, t'')) :
    0 < k ∧ k < 32 ∧ spec.inputGuard X ∧ ∃ π : spec.Proof k,
      proof.A = compress π.A ∧ proof.S = compress π.S ∧ proof.T_1 = compress π.T_1 ∧
      proof.T_2 = compress π.T_2 ∧ proof.t_x = π.t_x ∧ proof.t_x_blinding = π.τ_x ∧
      proof.e_blinding = π.μ ∧
      proof.ipp_proof.L_vec.val = List.ofFn (fun j => compress (π.ipp.L j)) ∧
      proof.ipp_proof.R_vec.val = List.ofFn (fun j => compress (π.ipp.R j)) ∧
      proof.ipp_proof.a = π.ipp.a ∧ proof.ipp_proof.b = π.ipp.b ∧
      spec.pointGuard π ∧ InnerProduct.roundGuard π.ipp := by
  -- Each early error, then a failing decompression, would return `Err`.
  have early := fun h => (verify_err_early proof comms bl t X hV hn hsize h).elim
    fun e ⟨t'', h'⟩ => hne e t'' h'
  have hX : inputGuard X := by by_contra h; exact early (Or.inl h)
  have hk : k < 32 := by by_contra h; exact early (Or.inr (Or.inl (by omega)))
  have hA0 : ¬ isIdentity proof.A := fun h => early (Or.inr (Or.inr (Or.inl h)))
  have hS0 : ¬ isIdentity proof.S := fun h => early (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hT10 : ¬ isIdentity proof.T_1 := fun h =>
    early (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have hT20 : ¬ isIdentity proof.T_2 := fun h =>
    early (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hvs := fun h => early (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have hsz : proof.ipp_proof.L_vec.val.length = proof.ipp_proof.R_vec.val.length ∧
      0 < proof.ipp_proof.R_vec.val.length ∧ proof.ipp_proof.R_vec.val.length < 32 ∧
      2 ^ k = 2 ^ proof.ipp_proof.R_vec.val.length := by
    by_contra h
    exact hvs fun n t' hn' => verification_scalars_bad _ n t' (by rw [hn']; exact h)
  have hRk : proof.ipp_proof.R_vec.val.length = k :=
    (Nat.pow_right_injective (le_refl 2) hsz.2.2.2).symm
  have hLk : proof.ipp_proof.L_vec.val.length = k := hsz.1.trans hRk
  have hk0 : 0 < k := hRk ▸ hsz.2.1
  set Lc : Fin k → CompressedPoint := fun j => proof.ipp_proof.L_vec.val[j.val]'(by omega)
  set Rc : Fin k → CompressedPoint := fun j => proof.ipp_proof.R_vec.val[j.val]'(by omega)
  have hL : proof.ipp_proof.L_vec.val = List.ofFn Lc :=
    List.ext_getElem (by simp [hLk]) fun i h1 h2 => by simp [Lc]
  have hR : proof.ipp_proof.R_vec.val = List.ofFn Rc :=
    List.ext_getElem (by simp [hRk]) fun i h1 h2 => by simp [Rc]
  have hrg : roundGuardC Lc Rc := by
    by_contra h
    exact hvs fun n t' hn' => (verification_scalars_eqC hk0 hk _ Lc Rc hL hR n hn' t').2 h
  -- A point that does not decompress returns; else `verify_ok` returns.
  have hdec := fun h => (verify_err_decompress hk0 hk proof comms bl t X hV hn Lc Rc hL hR hA0 hS0
    hT10 hT20 ⟨hX, hrg⟩ h hsize).elim fun e ⟨t'', h'⟩ => hne e t'' h'
  have hpt : ∀ c, (decompress c = none → False) → ∃ Y, c = compress Y := fun c hc =>
    (decompress_cases c).elim (fun h => (hc h).elim) fun ⟨Y, h⟩ => ⟨Y, h.symm⟩
  obtain ⟨A, hA⟩ := hpt _ fun h => hdec (Or.inl h)
  obtain ⟨S, hS⟩ := hpt _ fun h => hdec (Or.inr (Or.inl h))
  obtain ⟨T1, hT1⟩ := hpt _ fun h => hdec (Or.inr (Or.inr (Or.inl h)))
  obtain ⟨T2, hT2⟩ := hpt _ fun h => hdec (Or.inr (Or.inr (Or.inr (Or.inl h))))
  choose L hLj using fun j => hpt (Lc j) fun h => hdec (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inl ⟨j, h⟩)))))
  choose R hRj using fun j => hpt (Rc j) fun h => hdec (Or.inr (Or.inr (Or.inr (Or.inr
    (Or.inr ⟨j, h⟩)))))
  set π : spec.Proof k := ⟨A, S, T1, T2, proof.t_x, proof.t_x_blinding, proof.e_blinding,
    ⟨L, R, proof.ipp_proof.a, proof.ipp_proof.b⟩⟩
  have hLπ : proof.ipp_proof.L_vec.val = List.ofFn (fun j => compress (π.ipp.L j)) := by
    rw [hL]; congr 1; funext j; exact hLj j
  have hRπ : proof.ipp_proof.R_vec.val = List.ofFn (fun j => compress (π.ipp.R j)) := by
    rw [hR]; congr 1; funext j; exact hRj j
  have hp : pointGuard π := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; apply hA0; rw [hA, isIdentity_compress]; exact h
    · intro h; apply hS0; rw [hS, isIdentity_compress]; exact h
    · intro h; apply hT10; rw [hT1, isIdentity_compress]; exact h
    · intro h; apply hT20; rw [hT2, isIdentity_compress]; exact h
  have hr : InnerProduct.roundGuard π.ipp := by
    rw [roundGuard_compress]
    intro j
    show ¬ isIdentity (compress (L j)) ∧ ¬ isIdentity (compress (R j))
    rw [← hLj j, ← hRj j]
    exact hrg j
  exact ⟨hk0, hk, hX, π, hA, hS, hT1, hT2, rfl, rfl, rfl, hLπ, hRπ, rfl, rfl, hp, hr⟩

/-! ### Point decompression -/

/-- `k` encodings decompressed into a vector of points: `none` on another length or an encoding
    that does not decompress. -/
noncomputable def decompressVec (k : ℕ) (l : List CompressedPoint) : Option (PointVec k) :=
  if h : l.length = k ∧ ∀ j : Fin k, (l[j.val]?.bind decompress).isSome then
    some fun j => (l[j.val]?.bind decompress).get (h.2 j)
  else none

theorem decompress_eq_some (c : CompressedPoint) (Y : Point) :
    decompress c = some Y ↔ c = compress Y :=
  ⟨fun h => (compress_decompress h).symm, fun h => h ▸ decompress_compress Y⟩

theorem decompressVec_eq_some (k : ℕ) (l : List CompressedPoint) (L : PointVec k) :
    decompressVec k l = some L ↔ l = List.ofFn fun j => compress (L j) := by
  constructor
  · intro h
    unfold decompressVec at h
    split_ifs at h with hc
    simp only [Option.some.injEq] at h
    subst h
    apply List.ext_getElem (by simp [hc.1])
    intro i h1 h2
    have hs := hc.2 ⟨i, by omega⟩
    simp only [List.getElem_ofFn]
    obtain ⟨Y, hY⟩ := Option.isSome_iff_exists.mp hs
    simp only [List.getElem?_eq_getElem h1, Option.bind_some] at hY ⊢
    simp only [hY, Option.get_some]
    exact (compress_decompress hY).symm
  · rintro rfl
    unfold decompressVec
    simp [decompress_compress]

/-! ### Proof -/

/-- The spec's proof of length `k` that a Rust proof encodes: its points decompressed. `none` when
    a point does not decompress or `L`, `R` do not have length `k`. -/
noncomputable def proofOf (k : ℕ) (p : rust_extraction.RangeProof) :
    Option (spec.Proof k) := do
  let A ← decompress p.A
  let S ← decompress p.S
  let T_1 ← decompress p.T_1
  let T_2 ← decompress p.T_2
  let L ← decompressVec k p.ipp_proof.L_vec.val
  let R ← decompressVec k p.ipp_proof.R_vec.val
  pure ⟨A, S, T_1, T_2, p.t_x, p.t_x_blinding, p.e_blinding, ⟨L, R, p.ipp_proof.a, p.ipp_proof.b⟩⟩

/-- `proofOf k p = some π` iff `p` is the encoding of `π`. -/
theorem proofOf_eq_some {k : ℕ} (p : rust_extraction.RangeProof) (π : spec.Proof k) :
    proofOf k p = some π ↔
      p.A = compress π.A ∧ p.S = compress π.S ∧ p.T_1 = compress π.T_1 ∧
      p.T_2 = compress π.T_2 ∧ p.t_x = π.t_x ∧ p.t_x_blinding = π.τ_x ∧ p.e_blinding = π.μ ∧
      p.ipp_proof.L_vec.val = List.ofFn (fun j => compress (π.ipp.L j)) ∧
      p.ipp_proof.R_vec.val = List.ofFn (fun j => compress (π.ipp.R j)) ∧
      p.ipp_proof.a = π.ipp.a ∧ p.ipp_proof.b = π.ipp.b := by
  obtain ⟨A, S, T_1, T_2, t_x, τ_x, μ, ⟨L, R, a, b⟩⟩ := π
  simp only [proofOf, Option.bind_eq_bind, Option.bind_eq_some_iff, decompress_eq_some,
    decompressVec_eq_some, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨A', hA, S', hS, T1', hT1, T2', hT2, L', hL, R', hR, h⟩
    simp only [RangeProof.Proof.mk.injEq, InnerProduct.Proof.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨hA, hS, hT1, hT2, rfl, rfl, rfl, hL, hR, rfl, rfl⟩
  · rintro ⟨hA, hS, hT1, hT2, rfl, rfl, rfl, hL, hR, rfl, rfl⟩
    exact ⟨A, hA, S, hS, T_1, hT1, T_2, hT2, L, hL, R, hR, rfl⟩

/-! ### A3.1 -/

/-- A3.1, correctness: the Rust verifier accepts exactly when `0 < k < 32`, the proof decodes to a
    spec proof `π` (`proofOf`: its points decompress, `|L| = |R| = k`), and the spec verifier
    `RangeProof.verify` accepts `π`. `hsize` bounds the `mega_check` points by `usize::MAX`. -/
theorem verify_eq_verify {k m : ℕ} (proof : rust_extraction.RangeProof)
    (comms : alloc.vec.Vec rust_extraction.PedersenCommitment) (bl : alloc.vec.Vec Std.Usize)
    (t : merlin.transcript.Transcript) (X : spec.Instance k m)
    (hV : comms.val = List.ofFn X.V) (hn : bl.val.map (·.val) = List.ofFn X.n)
    (hGs : X.Gs = fun i => rust_extraction.gensG i.val)
    (hHs : X.Hs = fun i => rust_extraction.gensH i.val)
    (hsize : 6 + 2 * k + 2 * 2 ^ k + m ≤ Usize.max) :
    (∃ t', rust_extraction.verify proof comms bl t = ok (.Ok (), t')) ↔
      0 < k ∧ k < 32 ∧ ∃ π, proofOf k proof = some π ∧ spec.verify t X π := by
  constructor
  · rintro ⟨t', hok⟩
    -- `Ok` rules out every `Err`: the inputs have the shape of `verify_ok`'s.
    have hne : ∀ e t'', rust_extraction.verify proof comms bl t ≠
        ok (.Err e, t'') := by
      intro e t'' h; rw [hok] at h; simp at h
    obtain ⟨hk0, hk, hX, π, hA, hS, hT1, hT2, htx, hτ, hμ, hL, hR, ha, hb, hp, hr⟩ :=
      verify_shape proof comms bl t X hV hn hsize hne
    obtain ⟨t'', h⟩ := verify_ok hk0 hk proof comms bl t X π hV hn hGs hHs hA hS hT1 hT2 htx hτ
      hμ hL hR ha hb ⟨hX, hp, hr⟩ hsize
    rw [hok] at h
    refine ⟨hk0, hk, π, (proofOf_eq_some proof π).mpr
      ⟨hA, hS, hT1, hT2, htx, hτ, hμ, hL, hR, ha, hb⟩, hX, hp, hr, ?_⟩
    split_ifs at h with hc
    · exact hc
    · simp at h
  · rintro ⟨hk0, hk, π, hπ, hX, hp, hr, hc⟩
    obtain ⟨hA, hS, hT1, hT2, htx, hτ, hμ, hL, hR, ha, hb⟩ := (proofOf_eq_some proof π).mp hπ
    obtain ⟨t', h⟩ := verify_ok hk0 hk proof comms bl t X π hV hn hGs hHs hA hS hT1 hT2 htx hτ hμ
      hL hR ha hb ⟨hX, hp, hr⟩ hsize
    exact ⟨t', by rw [h]; simp [hc]⟩

/-- A3.1, correctness: the Rust verifier never panics, so with `verify_eq_verify` it returns
    `Err` exactly when `k` is out of range, a point does not decompress, or `RangeProof.verify`
    rejects. -/
theorem verify_total {k m : ℕ} (proof : rust_extraction.RangeProof)
    (comms : alloc.vec.Vec rust_extraction.PedersenCommitment) (bl : alloc.vec.Vec Std.Usize)
    (t : merlin.transcript.Transcript) (X : spec.Instance k m)
    (hV : comms.val = List.ofFn X.V) (hn : bl.val.map (·.val) = List.ofFn X.n)
    (hGs : X.Gs = fun i => rust_extraction.gensG i.val)
    (hHs : X.Hs = fun i => rust_extraction.gensH i.val)
    (hsize : 6 + 2 * k + 2 * 2 ^ k + m ≤ Usize.max) :
    ∃ r t', rust_extraction.verify proof comms bl t = ok (r, t') := by
  -- Returning `Err` is returning; else the inputs have `verify_ok`'s shape, and it returns.
  by_contra hno
  obtain ⟨hk0, hk, hX, π, hA, hS, hT1, hT2, htx, hτ, hμ, hL, hR, ha, hb, hp, hr⟩ :=
    verify_shape proof comms bl t X hV hn hsize fun e t'' h => hno ⟨_, _, h⟩
  obtain ⟨t'', h⟩ := verify_ok hk0 hk proof comms bl t X π hV hn hGs hHs hA hS hT1 hT2 htx hτ hμ
    hL hR ha hb ⟨hX, hp, hr⟩ hsize
  exact hno ⟨_, _, h⟩

end ZkSdk.Bridge.RangeProof
