/-
`Model/Common.lean` - Aeneas-side helpers shared by every `*External.lean` fill and
`Bridge/` proof: byte views between Aeneas's `Slice`/`Array` and the interfaces' encodings,
byte clones, and the iterator draining `multiscalar_mul`'s argument pass needs. Dalek-free, so
every target's model can import it (the fills themselves cannot be co-imported,
`libs/ZkSdk.lean`).
-/
import Aeneas
import ZkSdk.Bytes
import ZkSdk.Interface.Curve

open Aeneas Aeneas.Std Result

namespace ZkSdk.Model

/-! ### Bytes -/

/-- Aeneas bytes -> spec byte string; callers pass a `Slice`'s or `Array`'s `.val`. -/
def bytesOf (l : List Std.U8) : ZkSdk.Bytes := l.map (fun x => UInt8.ofNat x.val)

/-- Spec byte -> Aeneas `u8`. Total: `UScalar` is a bit-vector wrapper. -/
def u8 (b : UInt8) : Std.U8 := ⟨ BitVec.ofNat _ b.toNat ⟩

/-- Spec byte string of known length -> Aeneas fixed-size byte array. -/
def arrayOf {n : Usize} (b : ZkSdk.Bytes) (h : b.length = n.val) : Array Std.U8 n :=
  Array.from (b.map u8) (by simpa using h)

/-- `u8` then `bytesOf` is the identity: a spec byte string survives the round trip. -/
@[simp] theorem bytesOf_map_u8 (b : ZkSdk.Bytes) : bytesOf (b.map u8) = b := by
  rw [bytesOf, List.map_map]
  conv_rhs => rw [← List.map_id b]
  congr 1
  funext x
  simp only [Function.comp_apply, u8, id]
  apply UInt8.toNat_inj.mp
  simp [UScalar.val]

/-- An `arrayOf` literal reads back as the spec bytes it was built from. -/
@[simp] theorem bytesOf_arrayOf {n : Usize} (b : ZkSdk.Bytes) (h : b.length = n.val) :
    bytesOf (arrayOf b h).val = b := by
  simp [arrayOf]

/-- `bytesOf` distributes over concatenation. -/
theorem bytesOf_append (a b : List Std.U8) : bytesOf (a ++ b) = bytesOf a ++ bytesOf b := by
  simp [bytesOf]

/-- Cloning bytes succeeds and returns them. -/
theorem clone_u8 (l : List Std.U8) :
    List.clone (liftFun1 core.clone.impls.CloneU8.clone) l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons a l ih => simp_all [List.clone, List.mapM_with_length, liftFun1, pure]

/-- A buffer overwritten with `b` reads back as `arrayOf b`. -/
theorem from_slice_map_u8 {n : Usize} (a : Array Std.U8 n) (b : ZkSdk.Bytes)
    (h₁ : (b.map u8).length ≤ Usize.max) (h₂ : b.length = n.val) :
    a.from_slice (Slice.from (b.map u8) h₁) = arrayOf b h₂ := by
  simp [Array.from_slice, arrayOf, h₂]

/-- Two equal-length byte lists are equal exactly when they agree pointwise, as a
    constant-time comparison checks them. -/
theorem zip_all_eq_iff (a b : List Std.U8) (h : a.length = b.length) :
    ((a.zip b).all fun x => decide (x.1 = x.2)) = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [ih b h]

/-- Scalar -> its canonical encoding as an Aeneas array (`Scalar::as_bytes`). -/
def scalarArray (s : ZkSdk.Curve.Scalar) : Array Std.U8 32#usize :=
  arrayOf (ZkSdk.Curve.scalarBytes s) (by simp [ZkSdk.Curve.scalarBytes_length])

/-- Compressed point -> its bytes as an Aeneas array (`CompressedRistretto::as_bytes`). -/
def cpArray (c : ZkSdk.Curve.CompressedPoint) : Array Std.U8 32#usize :=
  arrayOf c.bytes (by simp [c.length_eq])

/-! ### Iterators -/

/-- `mapM` under an identity `Borrow` is the identity. -/
@[simp] theorem mapM_ok {T : Type} (l : List T) : l.mapM (ok : T → Result T) = ok l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.mapM_cons, ih, Functor.map]

/-- A pure `mapM` is a `map`. -/
theorem mapM_ok_map {T U : Type} (f : T → U) (l : List T) :
    l.mapM (fun x => (ok (f x) : Result U)) = ok (l.map f) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [List.mapM_cons, ih, bind_tc_ok, List.map_cons]; rfl

/-- Drains an iterator. `fuel` makes the recursion structural; `Usize.max + 1` outlasts any
    slice iterator. -/
def drain {I T : Type} (it : core.iter.traits.iterator.Iterator I T) :
    Nat → I → Result (List T)
  | 0, _ => fail .panic
  | n + 1, i => do
    let r ← it.next i
    match r.1 with
    | none => ok []
    | some x => do let xs ← drain it n r.2; ok (x :: xs)

/-- Drains an `IntoIterator` and borrows every item; the `Borrow` clause arrives as its
    `borrow` field, keeping this free of the per-target trait structures. -/
def collect {I Item Iter T : Type} (ii : core.iter.traits.collect.IntoIterator I Item Iter)
    (borrow : Item → Result T) (xs : I) : Result (List T) := do
  let it ← ii.into_iter xs
  let l ← drain ii.iteratorInst (Usize.max + 1) it
  l.mapM borrow

/-- `impl_def` instances refer to themselves; unfolding one loops, so rewrite its field. -/
theorem sliceIter_next {T : Type} :
    (core.iter.traits.iterator.IteratorSliceIter T).next = core.slice.iter.IteratorSliceIter.next :=
  rfl

/-- Draining a slice iterator with enough fuel yields the rest of the slice. -/
theorem drain_slice {T : Type} (s : Slice T) : ∀ n i, s.length - i < n →
    drain (core.iter.traits.iterator.IteratorSliceIter T) n ⟨s, i⟩ = ok (s.val.drop i)
  | 0, _, h => by omega
  | n + 1, i, h => by
    rw [drain, sliceIter_next, core.slice.iter.IteratorSliceIter.next]
    split
    · rename_i hi
      simp only [Slice.len_val] at hi
      simp only [bind_ok]
      rw [drain_slice s n (i + 1) (by omega)]
      simp
      exact (List.drop_eq_getElem_cons hi).symm
    · rename_i hi
      simp only [Slice.len_val] at hi
      simp [List.drop_eq_nil_of_le (Nat.le_of_not_lt hi)]

/-- `multiscalar_mul`'s fuel outlasts any slice. -/
@[simp] theorem drain_from {T : Type} (l : List T) (h : l.length ≤ Usize.max) :
    drain (core.iter.traits.iterator.IteratorSliceIter T) (Usize.max + 1)
      ⟨Slice.from l h, 0⟩ = ok l := by
  rw [drain_slice _ _ _ (by simp; omega)]
  simp

/-- Draining a list-backed iterator (e.g. an array's by-value one) with enough fuel yields the
    list. -/
theorem drain_list {T : Type} (it : core.iter.traits.iterator.Iterator (List T) T)
    (hnext : ∀ l, it.next l = ok (l.head?, l.tail)) (n : Nat) (l : List T) (h : l.length < n) :
    drain it n l = ok l := by
  induction l generalizing n <;> cases n <;> simp_all [drain]

end ZkSdk.Model
