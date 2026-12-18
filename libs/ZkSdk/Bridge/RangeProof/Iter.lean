/-
`Bridge/RangeProof/Iter.lean` - what the iterator chains of `RangeProof::verify` yield, for its
bridge (`Bridge/RangeProof/Range.lean`). Built by the lakefile glob, not imported from
`libs/ZkSdk.lean` (see there).

`Yields it s l`: from state `s`, the iterator `it` yields `l`, then `none`. It gives what
`drain` (`Yields.drain`) and `collect` (`Yields.iterToList`, `collect_vec`) return. One lemma per
adapter, each over any instance whose `next` is the adapter's (the `hic`-style hypotheses):
slices (`yields_slice`, `yields_rev_slice`), `once`, `chain`, `map`, `take` of `exp_iter`, `zip`
(of two finite iterators, or with `exp_iter` on either side), `flat_map`, and the hand-modeled
generator iterator (`yields_gens`). A `Vec`'s `into_iter` (`yields_vec`), and
`optional_multiscalar_mul` over two yielding iterators (`optional_msm_eq`).
-/
import ZkSdk.Bridge.RangeProof.InnerProduct

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model
open ZkSdk.Bridge.InnerProduct

namespace ZkSdk.Bridge.RangeProof

/-- From state `s`, `it` yields `l`, then `none`. -/
inductive Yields {I T : Type} (it : core.iter.traits.iterator.Iterator I T) : I → List T → Prop
  | nil {s s'} : it.next s = ok (none, s') → Yields it s []
  | cons {s s' x l} : it.next s = ok (some x, s') → Yields it s' l → Yields it s (x :: l)

/-- Draining a yielding iterator, with enough fuel. -/
theorem Yields.drain {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {s : I}
    {l : List T} (h : Yields it s l) :
    ∀ fuel, l.length < fuel → ZkSdk.Model.drain it fuel s = ok l := by
  induction h with
  | nil hn =>
    intro fuel hf; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp [ZkSdk.Model.drain, hn]
  | cons hn _ ih =>
    intro fuel hf; obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp [ZkSdk.Model.drain, hn, ih f (by simp at hf; omega)]

/-- `collect` into a `Vec`'s list: the yielded items. -/
theorem Yields.iterToList {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {s : I}
    {l : List T} (h : Yields it s l) :
    ∀ acc, alloc.vec.FromIteratorVec.iterToList it s acc = ok (acc.reverse ++ l) := by
  induction h with
  | nil hn => intro acc; rw [alloc.vec.FromIteratorVec.iterToList]; simp [hn]
  | cons hn _ ih => intro acc; rw [alloc.vec.FromIteratorVec.iterToList]; simp [hn, ih]

/-- A slice iterator at `i` yields the rest of the slice. -/
theorem yields_slice {T : Type} (sl : Slice T) : ∀ (k i : ℕ), sl.val.length - i = k →
    Yields (core.iter.traits.iterator.IteratorSliceIter T) ⟨sl, i⟩ (sl.val.drop i) := by
  intro k
  induction k with
  | zero =>
    intro i h
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil (s' := ⟨sl, i⟩)
      (by simp [core.slice.iter.IteratorSliceIter.next, show ¬ i < sl.val.length by omega])
  | succ k ih =>
    intro i h
    have hi : i < sl.val.length := by omega
    rw [List.drop_eq_getElem_cons hi]
    exact .cons (by simp [core.slice.iter.IteratorSliceIter.next, hi]; rfl)
      (ih (i + 1) (by omega))

open core.iter.adapters.chain.Chain.Insts in
/-- `chain` once `a` is dropped: `b`'s items. -/
theorem yields_chain_none {A B T : Type} (ia : core.iter.traits.iterator.Iterator A T)
    (ib : core.iter.traits.iterator.Iterator B T)
    (ic : core.iter.traits.iterator.Iterator (core.iter.adapters.chain.Chain A B) T)
    (hic : ic.next = CoreIterTraitsIteratorIterator.next ia ib)
    {b : B} {lb : List T} (hb : Yields ib b lb) : Yields ic ⟨none, b⟩ lb := by
  induction hb with
  | nil hn => exact .nil (by rw [hic]; simp [CoreIterTraitsIteratorIterator.next, hn]; rfl)
  | cons hn _ ih => exact .cons (by rw [hic]; simp [CoreIterTraitsIteratorIterator.next, hn]) ih

open core.iter.adapters.chain.Chain.Insts in
/-- `a.chain(b)`: `a`'s items, then `b`'s. -/
theorem yields_chain {A B T : Type} (ia : core.iter.traits.iterator.Iterator A T)
    (ib : core.iter.traits.iterator.Iterator B T)
    (ic : core.iter.traits.iterator.Iterator (core.iter.adapters.chain.Chain A B) T)
    (hic : ic.next = CoreIterTraitsIteratorIterator.next ia ib)
    {a : A} {b : B} {la lb : List T} (ha : Yields ia a la) (hb : Yields ib b lb) :
    Yields ic ⟨some a, b⟩ (la ++ lb) := by
  induction ha with
  | nil hn =>
    cases hb with
    | nil hb' => exact .nil (by rw [hic]; simp [CoreIterTraitsIteratorIterator.next, hn, hb']; rfl)
    | cons hb' hrest =>
      exact .cons (by rw [hic]; simp [CoreIterTraitsIteratorIterator.next, hn, hb'])
        (yields_chain_none ia ib ic hic hrest)
  | cons hn _ ih => exact .cons (by rw [hic]; simp [CoreIterTraitsIteratorIterator.next, hn]) ih

open core.iter.adapters.map.Map.Insts in
/-- `map(g)` with a closure `f` that keeps its state: the images. -/
theorem yields_map {I F T U : Type} (it : core.iter.traits.iterator.Iterator I T)
    (fn : core.ops.function.FnMut F T U) (g : T → U) (f : F)
    (hg : ∀ x, fn.call_mut f x = ok (g x, f))
    (im : core.iter.traits.iterator.Iterator (core.iter.adapters.map.Map I F) U)
    (him : im.next = CoreIterTraitsIteratorIterator.next it fn)
    {s : I} {l : List T} (h : Yields it s l) : Yields im ⟨s, f⟩ (l.map g) := by
  induction h with
  | nil hn => exact .nil (by rw [him]; simp [CoreIterTraitsIteratorIterator.next, hn]; rfl)
  | cons hn _ ih => exact .cons (by rw [him]; simp [CoreIterTraitsIteratorIterator.next, hn, hg]) ih

/-- `once(x)` yields `x`. -/
theorem yields_once {T : Type}
    (io : core.iter.traits.iterator.Iterator (core.iter.sources.once.Once T) T)
    (hio : io.next = core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next)
    (x : T) : Yields io (some x) [x] :=
  .cons (by rw [hio]; rfl) (.nil (by rw [hio]; rfl))

/-- `collect()` into a `Vec`: the yielded items. -/
theorem collect_vec {I T : Type} (it : core.iter.traits.iterator.Iterator I T) {s : I}
    {l : List T} (h : Yields it s l) (hl : l.length ≤ Usize.max) :
    ∃ v, core.iter.traits.iterator.Iterator.collect.default it
      (core.iter.traits.collect.FromIteratorVec T) s = ok v ∧ v.val = l := by
  refine ⟨alloc.vec.Vec.from l hl, ?_, by simp⟩
  simp [core.iter.traits.iterator.Iterator.collect.default, alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter, h.iterToList, hl]

/-- `take(n)` of `exp_iter` from `c`: `c, c·x, ..., c·x^(n-1)`. -/
theorem yields_take_exp (x : Scalar) : ∀ (m : ℕ) (n : Std.Usize) (c : Scalar), n.val = m →
    Yields (core.iter.traits.iterator.IteratorTake
        range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar)
      ⟨⟨x, c⟩, n⟩ (List.ofFn fun i : Fin m => c * x ^ i.val) := by
  intro m
  induction m with
  | zero =>
    intro n c hn
    exact .nil (by simp [core.iter.adapters.take.IteratorTake.next, hn]; rfl)
  | succ m ih =>
    intro n c hn
    obtain ⟨n', hsub, hn', -⟩ :=
      spec_exists (Usize.sub_spec (x := n) (y := 1#usize) (by simp; omega))
    have := ih n' (c * x) (by simp at hn'; omega)
    rw [List.ofFn_succ]
    refine .cons (by
      simp [core.iter.adapters.take.IteratorTake.next, hn, hsub,
        range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar.next,
        curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulAssignScalar.mul_assign, liftFun2]
      rfl) ?_
    convert this using 2
    funext i; simp [pow_succ]; ring

/-- The rest of a list from `i`: the rest of its first `n` entries, then its last, `l = n + 1`. -/
theorem drop_eq_drop_take_append {T : Type} (l : List T) (i n : ℕ) (hn : n + 1 = l.length)
    (hi : i ≤ n) : l.drop i = (l.take n).drop i ++ [l[n]'(by omega)] := by
  conv_lhs => rw [← List.take_append_drop n l]
  rw [List.drop_append_of_le_length (by simp; omega)]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]

/-- `rev()` of a slice iterator at `i`: the rest of the slice, backwards. -/
theorem yields_rev_slice {T : Type}
    (ir : core.iter.traits.iterator.Iterator
      (core.iter.adapters.rev.Rev (core.slice.iter.Iter T)) T)
    (hir : ∀ r, ir.next r = do
      let (o, it) ← core.slice.iter.IteratorSliceIter.next_back r.iter; ok (o, ⟨it⟩)) :
    ∀ (k : ℕ) (sl : Slice T) (i : ℕ), sl.val.length - i = k →
      Yields ir ⟨⟨sl, i⟩⟩ (sl.val.drop i).reverse := by
  intro k
  induction k with
  | zero =>
    intro sl i h
    rw [List.drop_eq_nil_of_le (by omega)]
    exact .nil (by
      rw [hir]
      simp [core.slice.iter.IteratorSliceIter.next_back, show ¬ i < sl.val.length by omega]
      rfl)
  | succ k ih =>
    intro sl i h
    have hi : i < sl.val.length := by omega
    have hrest := ih (Slice.from (sl.val.take (sl.val.length - 1)) (by simp; scalar_tac)) i
      (by simp; omega)
    rw [drop_eq_drop_take_append sl.val i (sl.val.length - 1) (by omega) (by omega),
      List.reverse_append]
    refine .cons (by
      rw [hir]
      simp only [core.slice.iter.IteratorSliceIter.next_back, hi, _root_.dite_true, bind_ok]
      rfl)
      (by simpa using hrest)

open core.iter.adapters.zip.Zip.Insts in
/-- `a.zip(b)`, both of the same length: the pairs. -/
theorem yields_zip {A B T U : Type} (ia : core.iter.traits.iterator.Iterator A T)
    (ib : core.iter.traits.iterator.Iterator B U)
    (iz : core.iter.traits.iterator.Iterator (core.iter.adapters.zip.Zip A B) (T × U))
    (hiz : iz.next = CoreIterTraitsIteratorIteratorPair.next ia ib)
    {a : A} {la : List T} (ha : Yields ia a la) :
    ∀ {b : B} {lb : List U}, Yields ib b lb → la.length = lb.length →
      Yields iz ⟨a, b⟩ (la.zip lb) := by
  induction ha with
  | nil hn =>
    intro b lb _ _
    exact .nil (by rw [hiz]; simp [CoreIterTraitsIteratorIteratorPair.next, hn]; rfl)
  | cons hn _ ih =>
    intro b lb hb hlen
    cases hb with
    | nil => simp at hlen
    | cons hb' hrest =>
      exact .cons (by rw [hiz]; simp [CoreIterTraitsIteratorIteratorPair.next, hn, hb'])
        (ih hrest (by simpa using hlen))

open core.iter.adapters.zip.Zip.Insts in
/-- `a.zip(exp_iter)` from `c`: each item with `c·xⁱ`. -/
theorem yields_zip_exp {A T : Type} (ia : core.iter.traits.iterator.Iterator A T) (x : Scalar)
    (iz : core.iter.traits.iterator.Iterator
      (core.iter.adapters.zip.Zip A range_proof.util.ScalarExp) (T × Scalar))
    (hiz : iz.next = CoreIterTraitsIteratorIteratorPair.next ia
      range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar)
    {a : A} {la : List T} (ha : Yields ia a la) :
    ∀ c : Scalar,
      Yields iz ⟨a, ⟨x, c⟩⟩ (la.zip (List.ofFn fun i : Fin la.length => c * x ^ i.val)) := by
  induction ha with
  | nil hn =>
    intro c
    exact .nil (by rw [hiz]; simp [CoreIterTraitsIteratorIteratorPair.next, hn]; rfl)
  | cons hn _ ih =>
    intro c
    have := ih (c * x)
    rw [List.length_cons, List.ofFn_succ]
    refine .cons (by
      rw [hiz]
      simp [CoreIterTraitsIteratorIteratorPair.next, hn,
        range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar.next,
        curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulAssignScalar.mul_assign, liftFun2]
      rfl) ?_
    simp only [Fin.val_succ, pow_succ', mul_assoc] at this ⊢
    exact this

open core.iter.adapters.zip.Zip.Insts in
/-- `exp_iter.zip(b)` from `c`: `c·xⁱ` with each item. -/
theorem yields_exp_zip {B U : Type} (ib : core.iter.traits.iterator.Iterator B U) (x : Scalar)
    (iz : core.iter.traits.iterator.Iterator
      (core.iter.adapters.zip.Zip range_proof.util.ScalarExp B) (Scalar × U))
    (hiz : iz.next = CoreIterTraitsIteratorIteratorPair.next
      range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar ib)
    {b : B} {lb : List U} (hb : Yields ib b lb) :
    ∀ c : Scalar,
      Yields iz ⟨⟨x, c⟩, b⟩ ((List.ofFn fun i : Fin lb.length => c * x ^ i.val).zip lb) := by
  induction hb with
  | nil hn =>
    intro c
    exact .nil (by
      rw [hiz]
      simp [CoreIterTraitsIteratorIteratorPair.next, hn,
        range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar.next,
        curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulAssignScalar.mul_assign, liftFun2]
      rfl)
  | cons hn _ ih =>
    intro c
    have := ih (c * x)
    rw [List.length_cons, List.ofFn_succ]
    refine .cons (by
      rw [hiz]
      simp [CoreIterTraitsIteratorIteratorPair.next, hn,
        range_proof.util.ScalarExp.Insts.CoreIterTraitsIteratorIteratorScalar.next,
        curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulAssignScalar.mul_assign, liftFun2]
      rfl) ?_
    simp only [Fin.val_succ, pow_succ', mul_assoc] at this ⊢
    exact this

/-- Two states with the same `next` yield the same items. -/
theorem Yields.of_next_eq {I T : Type} {it : core.iter.traits.iterator.Iterator I T} {s s₂ : I}
    {l : List T} (h : it.next s = it.next s₂) (h₂ : Yields it s₂ l) : Yields it s l := by
  cases h₂ with
  | nil hn => exact .nil (h.trans hn)
  | cons hn hrest => exact .cons (h.trans hn) hrest

open core.iter.adapters.flatten.FlatMap.Insts in
/-- `flat_map(u)` with a stateless `u`: each outer item's inner items, in order. -/
theorem yields_flat_map {I U F T T1 IntoIter : Type} (it : core.iter.traits.iterator.Iterator I T)
    (ii : core.iter.traits.collect.IntoIterator U T1 IntoIter)
    (fn : core.ops.function.FnMut F T U) (u : T → U) (hu : ∀ f x, fn.call_mut f x = ok (u x, f))
    (inn : T → IntoIter) (hinn : ∀ x, ii.into_iter (u x) = ok (inn x)) (li : T → List T1)
    (hli : ∀ x, Yields ii.iteratorInst (inn x) (li x))
    (ifm : core.iter.traits.iterator.Iterator
      (core.iter.adapters.flatten.FlatMap I U F T1 IntoIter) T1)
    (hifm : ifm.next = CoreIterTraitsIteratorIterator.next it ii fn) (f : F)
    {outer : I} {lo : List T} (ho : Yields it outer lo) :
    Yields ifm ⟨outer, f, none⟩ (lo.flatMap li) := by
  -- An exhausted inner iterator hands over to the outer one; an outer item opens its inner one.
  have hskip : ∀ o inner inner', ii.iteratorInst.next inner = ok (none, inner') →
      ifm.next ⟨o, f, some inner⟩ = ifm.next ⟨o, f, none⟩ := by
    intro o inner inner' hn
    rw [hifm]
    conv_lhs => rw [CoreIterTraitsIteratorIterator.next, loop]; simp [hn]
    rfl
  have hopen : ∀ o o' x, it.next o = ok (some x, o') →
      ifm.next ⟨o, f, none⟩ = ifm.next ⟨o', f, some (inn x)⟩ := by
    intro o o' x hn
    rw [hifm]
    conv_lhs => rw [CoreIterTraitsIteratorIterator.next, loop]; simp [hn, hu f x, hinn x]
    rfl
  -- The inner items, then the rest.
  have hinner : ∀ o rest, Yields ifm ⟨o, f, none⟩ rest → ∀ {inner l_in},
      Yields ii.iteratorInst inner l_in → Yields ifm ⟨o, f, some inner⟩ (l_in ++ rest) := by
    intro o rest hrest inner l_in hin
    induction hin with
    | nil hn => exact Yields.of_next_eq (hskip o _ _ hn) hrest
    | cons hn _ ih =>
      exact .cons (by rw [hifm, CoreIterTraitsIteratorIterator.next, loop]; simp [hn]) ih
  induction ho with
  | nil hn =>
    exact .nil (by rw [hifm, CoreIterTraitsIteratorIterator.next, loop]; simp [hn]; rfl)
  | cons hn _ ih =>
    rw [List.flatMap_cons]
    exact Yields.of_next_eq (hopen _ _ _ hn) (hinner _ _ ih (hli _))

open range_proof.generators.GensIter.Insts in
/-- The generator iterator from index `i` to `n ≤ len`: `array i, ..., array (n-1)`. -/
theorem yields_gens (arr : ℕ → Point) (len n : Std.Usize) (hn : n.val ≤ len.val) :
    ∀ (k : ℕ) (i : Std.Usize), n.val - i.val = k →
      Yields CoreIterTraitsIteratorIteratorSharedARistrettoPoint ⟨arr, len, n, i⟩
        (List.ofFn fun j : Fin k => arr (i.val + j.val)) := by
  intro k
  induction k with
  | zero =>
    intro i h
    exact .nil (by
      simp [CoreIterTraitsIteratorIteratorSharedARistrettoPoint.next, show i ≥ n by scalar_tac]
      rfl)
  | succ k ih =>
    intro i h
    obtain ⟨i', hadd, hi'⟩ :=
      spec_exists (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [List.ofFn_succ]
    refine .cons (by
      simp [CoreIterTraitsIteratorIteratorSharedARistrettoPoint.next, show ¬ i ≥ n by scalar_tac,
        show i < len by scalar_tac, hadd]
      rfl) ?_
    have := ih i' (by simp at hi'; omega)
    convert this using 3
    congr 1; simp at hi'; simp [hi']; omega

open curve25519_dalek.ristretto.RistrettoPoint.Insts in
/-- `optional_multiscalar_mul` over two yielding iterators of the same length. -/
theorem optional_msm_eq {I J : Type} (ia : core.iter.traits.iterator.Iterator I Scalar)
    (ij : core.iter.traits.iterator.Iterator J (Option Point)) {s : I} {p : J}
    {ls : List Scalar} {lp : List (Option Point)} (hs : Yields ia s ls) (hp : Yields ij p lp)
    (hlen : ls.length = lp.length) (hmax : lp.length ≤ Usize.max) :
    Curve25519_dalekTraitsVartimeMultiscalarMulRistrettoPoint.optional_multiscalar_mul
      (core.iter.traits.collect.IntoIterator.Blanket ia) (core.borrow.Borrow.Blanket Scalar)
      (core.iter.traits.collect.IntoIterator.Blanket ij) s p = ok ((lp.mapM id).map (msm ls)) := by
  have hb : (core.borrow.Borrow.Blanket.borrow : Scalar → Result Scalar) = ok := rfl
  simp [Curve25519_dalekTraitsVartimeMultiscalarMulRistrettoPoint.optional_multiscalar_mul,
    collect, core.iter.traits.collect.IntoIterator.Blanket.into_iter,
    hs.drain (Usize.max + 1) (by omega), hp.drain (Usize.max + 1) (by omega), hb,
    Model.mapM_ok, hlen]

/-- A `Vec`'s `into_iter` yields its items. -/
theorem yields_vec {T : Type} (v : alloc.vec.Vec T) :
    Yields (core.iter.traits.iterator.IteratorVecIntoIter T) v v.val := by
  suffices h : ∀ (l : List T) (v : alloc.vec.Vec T), v.val = l →
      Yields (core.iter.traits.iterator.IteratorVecIntoIter T) v l from h _ v rfl
  intro l
  induction l with
  | nil =>
    intro v hv
    exact .nil (by simp [alloc.vec.into_iter.IteratorIntoIter.next]; split <;> simp_all; rfl)
  | cons a l ih =>
    intro v hv
    refine .cons ?_ (ih (.from l (by have := v.property; simp [hv] at this; omega)) (by simp))
    simp [alloc.vec.into_iter.IteratorIntoIter.next]
    split
    · simp_all
    · rename_i h; rw [hv] at h; simp only [List.cons.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl

end ZkSdk.Bridge.RangeProof
