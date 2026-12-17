-- External-function bridge shared by every target (hand-written; imported only by each
-- target's FunsExternal.lean: the generated template redeclares these names).
--
-- Here: the `core` iterator, slice, `Option` and integer helpers the sdk calls; the dalek,
-- `subtle` and pod bindings, against `ZkSdk.Interface.Curve`; merlin's, against
-- `ZkSdk.Interface.Transcript`.
-- Opaque (not `axiom`): `RistrettoPoint`'s and `TryFromIntError`'s `Debug`, the provers' nonces.
-- Lemmas: `multiscalar_mul` and `optional_multiscalar_mul` over arrays, for the bridges.
import Aeneas
import ZkSdk.Model.CommonTypesExternal
import ZkSdk.Model.Common
open Aeneas Aeneas.Std Result ControlFlow
open ZkSdk ZkSdk.Curve ZkSdk.Model

/- `G`, `H`, inversion, point equality, `msm` and `squeeze` are noncomputable. -/
noncomputable section

/- The result of a `fmt`. -/
local notation "FmtResult" => Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

@[rust_fun "core::borrow::{core::borrow::Borrow<&'0 @T, @T>}::borrow"]
def Shared0T.Insts.CoreBorrowBorrow.borrow {T : Type} : T → Result T := ok

@[rust_fun "core::option::{core::option::Option<@T>}::map"]
def core.option.Option.map {T U F : Type} (fn : core.ops.function.FnOnce F T U) :
    Option T → F → Result (Option U)
  | none, _ => ok none
  | some x, f => do let y ← fn.call_once f x; ok (some y)

@[rust_fun "core::option::{core::ops::try_trait::Try<core::option::Option<@T>>}::branch"]
def core.option.Option.Insts.CoreOpsTry_traitTry.branch {T : Type} :
    Option T → Result (core.ops.control_flow.ControlFlow (Option Never) T)
  | none => ok (.Break none)
  | some x => ok (.Continue x)

@[rust_fun "core::option::{core::ops::try_trait::FromResidual<core::option::Option<@T>, core::option::Option<!>>}::from_residual"]
def core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual
    (T : Type) : Option Never → Result (Option T) := fun _ => ok none

@[rust_fun "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
def Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter {T : Type} {N : Std.Usize} :
    Array T N → Result (core.array.iter.IntoIter T N) := fun a => ok a.val

@[rust_fun "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
def core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next {T : Type} {N : Std.Usize}
    (l : core.array.iter.IntoIter T N) : Result (Option T × core.array.iter.IntoIter T N) :=
  ok (l.head?, l.tail)

/-- Panics on a zero size, as Rust's `chunks` does. -/
@[rust_fun "core::slice::{[@T]}::chunks"]
def core.slice.Slice.chunks {T : Type} (s : Slice T) (size : Std.Usize) :
    Result (core.slice.iter.Chunks T) :=
  if size.val = 0 then fail .panic else ok ⟨s, size⟩

/-- The next `size` items, or fewer at the end. -/
@[rust_fun "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Chunks<'a, @T>, &'a [@T]>}::next"]
def core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next {T : Type}
    (c : core.slice.iter.Chunks T) : Result (Option (Slice T) × core.slice.iter.Chunks T) :=
  if c.rest.val.isEmpty then ok (none, c)
  else
    let head := Slice.from (c.rest.val.take c.size.val) (by scalar_tac)
    ok (some head, ⟨c.rest.drop c.size, c.size⟩)

@[rust_fun "core::slice::{[@T]}::first"]
def core.slice.Slice.first {T : Type} (s : Slice T) : Result (Option T) := ok s.val.head?

@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
def core.option.Option.and_then {T U F : Type} (fn : core.ops.function.FnOnce F T (Option U)) :
    Option T → F → Result (Option U)
  | none, _ => ok none
  | some x, f => fn.call_once f x

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::map"]
def core.iter.traits.iterator.Iterator.map.default {Self B F Item : Type _}
    (_ : core.iter.traits.iterator.Iterator Self Item) (_ : core.ops.function.FnMut F Item B)
    (self : Self) (f : F) : Result (core.iter.adapters.map.Map Self F) :=
  ok ⟨self, f⟩

@[rust_fun "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::next"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next {B I F Item : Type _}
    (it : core.iter.traits.iterator.Iterator I Item) (fn : core.ops.function.FnMut F Item B)
    (m : core.iter.adapters.map.Map I F) : Result (Option B × core.iter.adapters.map.Map I F) := do
  let (o, iter) ← it.next m.iter
  match o with
  | none => ok (none, ⟨iter, m.f⟩)
  | some x => do
    let (y, f) ← fn.call_mut m.f x
    ok (some y, ⟨iter, f⟩)

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::chain"]
def core.iter.traits.iterator.Iterator.chain.default {Self U Item IntoIter : Type _}
    (_ : core.iter.traits.iterator.Iterator Self Item)
    (ii : core.iter.traits.collect.IntoIterator U Item IntoIter) (self : Self) (other : U) :
    Result (core.iter.adapters.chain.Chain Self IntoIter) := do
  let b ← ii.into_iter other
  ok ⟨some self, b⟩

/-- Once `a` yields `none` it is dropped, and never polled again. -/
@[rust_fun "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::next"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next {A B Item : Type _}
    (ia : core.iter.traits.iterator.Iterator A Item)
    (ib : core.iter.traits.iterator.Iterator B Item) (c : core.iter.adapters.chain.Chain A B) :
    Result (Option Item × core.iter.adapters.chain.Chain A B) := do
  match c.a with
  | some a =>
    let (o, a) ← ia.next a
    match o with
    | some x => ok (some x, ⟨some a, c.b⟩)
    | none => do
      let (o, b) ← ib.next c.b
      ok (o, ⟨none, b⟩)
  | none =>
    let (o, b) ← ib.next c.b
    ok (o, ⟨none, b⟩)

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::flat_map"]
def core.iter.traits.iterator.Iterator.flat_map.default {Self U F Item Item1 IntoIter : Type _}
    (_ : core.iter.traits.iterator.Iterator Self Item)
    (_ : core.iter.traits.collect.IntoIterator U Item1 IntoIter)
    (_ : core.ops.function.FnMut F Item U) (self : Self) (f : F) :
    Result (core.iter.adapters.flatten.FlatMap Self U F Item1 IntoIter) :=
  ok ⟨self, f, none⟩

/-- Drains the inner iterator; when it ends, maps the next outer item to a new one. -/
@[rust_fun "core::iter::adapters::flatten::{core::iter::traits::iterator::Iterator<core::iter::adapters::flatten::FlatMap<@I, @U, @F, @Clause1_Item, @Clause1_IntoIter>, @Clause1_Item>}::next"]
def core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsIteratorIterator.next
    {I U F Item Item1 IntoIter : Type _} (it : core.iter.traits.iterator.Iterator I Item)
    (ii : core.iter.traits.collect.IntoIterator U Item1 IntoIter)
    (fn : core.ops.function.FnMut F Item U) :
    core.iter.adapters.flatten.FlatMap I U F Item1 IntoIter →
      Result (Option Item1 × core.iter.adapters.flatten.FlatMap I U F Item1 IntoIter) :=
  loop fun s => do
    match s.front with
    | some inner =>
      let (o, inner) ← ii.iteratorInst.next inner
      match o with
      | some x => ok (done (some x, ⟨s.outer, s.f, some inner⟩))
      | none => ok (cont ⟨s.outer, s.f, none⟩)
    | none =>
      let (o, outer) ← it.next s.outer
      match o with
      | none => ok (done (none, ⟨outer, s.f, none⟩))
      | some x => do
        let (u, f) ← fn.call_mut s.f x
        let inner ← ii.into_iter u
        ok (cont ⟨outer, f, some inner⟩)

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::take_while"]
def core.iter.traits.iterator.Iterator.take_while.default {Self P Item : Type _}
    (_ : core.iter.traits.iterator.Iterator Self Item) (_ : core.ops.function.FnMut P Item Bool)
    (self : Self) (pred : P) : Result (core.iter.adapters.take_while.TakeWhile Self P) :=
  ok ⟨self, pred, false⟩

/-- The first item `pred` rejects is consumed, and ends the iteration. -/
@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::next"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next
    {I P Item : Type _} (it : core.iter.traits.iterator.Iterator I Item)
    (fn : core.ops.function.FnMut P Item Bool) (s : core.iter.adapters.take_while.TakeWhile I P) :
    Result (Option Item × core.iter.adapters.take_while.TakeWhile I P) := do
  if s.stopped then ok (none, s)
  else
    let (o, inner) ← it.next s.inner
    match o with
    | none => ok (none, ⟨inner, s.pred, false⟩)
    | some x => do
      let (b, pred) ← fn.call_mut s.pred x
      if b then ok (some x, ⟨inner, pred, false⟩) else ok (none, ⟨inner, pred, true⟩)

/- The Rust path repeats the module name, as Aeneas's name for it does. -/
set_option linter.dupNamespace false in
@[rust_fun "core::iter::sources::once::once"]
def core.iter.sources.once.once {T : Type _} (x : T) : Result (core.iter.sources.once.Once T) :=
  ok (some x)

@[rust_fun "core::iter::sources::once::{core::iter::traits::iterator::Iterator<core::iter::sources::once::Once<@T>, @T>}::next"]
def core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next {T : Type _}
    (o : core.iter.sources.once.Once T) : Result (Option T × core.iter.sources.once.Once T) :=
  ok (o, none)

set_option linter.dupNamespace false in
@[rust_fun "core::iter::sources::repeat_n::repeat_n"]
def core.iter.sources.repeat_n.repeat_n {T : Type _} (_ : core.clone.Clone T) (x : T)
    (n : Std.Usize) : Result (core.iter.sources.repeat_n.RepeatN T) :=
  ok (List.replicate n.val x)

/-- A clone of the element, but the last item is the element itself. -/
@[rust_fun "core::iter::sources::repeat_n::{core::iter::traits::iterator::Iterator<core::iter::sources::repeat_n::RepeatN<@A>, @A>}::next"]
def core.iter.sources.repeat_n.RepeatN.Insts.CoreIterTraitsIteratorIterator.next {A : Type _}
    (cloneInst : core.clone.Clone A) :
    core.iter.sources.repeat_n.RepeatN A → Result (Option A × core.iter.sources.repeat_n.RepeatN A)
  | [] => ok (none, [])
  | [x] => ok (some x, [])
  | x :: l => do let y ← cloneInst.clone x; ok (some y, l)

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::sum"]
def core.iter.traits.iterator.Iterator.sum.default {Self S Item : Type}
    (it : core.iter.traits.iterator.Iterator Self Item)
    (sum : core.iter.traits.accum.Sum S Item) : Self → Result S :=
  sum.sum it

/-- Overflow panics, as every integer operation of the model does. -/
@[rust_fun "core::iter::traits::accum::{core::iter::traits::accum::Sum<usize, &'a usize>}::sum"]
def Usize.Insts.CoreIterTraitsAccumSumSharedAUsize.sum {I : Type}
    (it : core.iter.traits.iterator.Iterator I Std.Usize) (i : I) : Result Std.Usize := do
  let l ← drain it (Usize.max + 1) i
  l.foldlM (· + ·) 0#usize

/-- Stops at the first item the predicate accepts. -/
@[rust_fun "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::any"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any {T F : Type}
    (fn : core.ops.function.FnMut F T Bool) (i : core.slice.iter.Iter T) (f : F) :
    Result (Bool × core.slice.iter.Iter T) :=
  loop (fun (s : core.slice.iter.Iter T × F) => do
    let (o, i) ← core.slice.iter.IteratorSliceIter.next s.1
    match o with
    | none => ok (done (false, i))
    | some x => do
      let (b, f) ← fn.call_mut s.2 x
      if b then ok (done (true, i)) else ok (cont (i, f))) (i, f)

/-- Stops at the first item the predicate rejects. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::all"]
def core.iter.traits.iterator.Iterator.all.default {Self F Item : Type}
    (it : core.iter.traits.iterator.Iterator Self Item) (fn : core.ops.function.FnMut F Item Bool)
    (i : Self) (f : F) : Result (Bool × Self) :=
  loop (fun (s : Self × F) => do
    let (o, i) ← it.next s.1
    match o with
    | none => ok (done (true, i))
    | some x => do
      let (b, f) ← fn.call_mut s.2 x
      if b then ok (cont (i, f)) else ok (done (false, i))) (i, f)

@[rust_fun "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::all"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all {T F : Type}
    (fn : core.ops.function.FnMut F T Bool) :
    core.slice.iter.Iter T → F → Result (Bool × core.slice.iter.Iter T) :=
  core.iter.traits.iterator.Iterator.all.default (core.iter.traits.iterator.IteratorSliceIter T) fn

/-- A list, drained front to back: the points `vartime_multiscalar_mul` wraps in `Some`, the
    items `collect::<Result<_, _>>()` keeps. -/
def listIntoIterator (T : Type) : core.iter.traits.collect.IntoIterator (List T) T (List T) where
  iteratorInst := { next := fun l => ok (l.head?, l.tail) }
  into_iter := ok

/-- `collect::<Result<V, E>>()`: the items until the first `Err`, which is returned; else
    their collection. -/
@[rust_fun "core::result::{core::iter::traits::collect::FromIterator<core::result::Result<@V, @E>, core::result::Result<@T, @E>>}::from_iter"]
def core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter
    {T E V I IntoIter : Type} (fi : core.iter.traits.collect.FromIterator V T)
    (ii : core.iter.traits.collect.IntoIterator I (core.result.Result T E) IntoIter) (xs : I) :
    Result (core.result.Result V E) := do
  let it ← ii.into_iter xs
  let r ← loop (fun (s : IntoIter × List T) => do
    let (o, it) ← ii.iteratorInst.next s.1
    match o with
    | none => ok (done (core.result.Result.Ok s.2.reverse))
    | some (.Ok x) => ok (cont (it, x :: s.2))
    | some (.Err e) => ok (done (.Err e))) (it, [])
  match r with
  | .Ok l => do
    let v ← fi.from_iter (listIntoIterator T) l
    ok (.Ok v)
  | .Err e => ok (.Err e)

/-- `None` on a shift of the width or more; bits shifted out are dropped. -/
@[rust_fun "core::num::{usize}::checked_shl"]
def core.num.Usize.checked_shl (x : Std.Usize) (s : Std.U32) : Result (Option Std.Usize) :=
  ok (if s.val < UScalarTy.Usize.numBits then some ⟨x.bv.shiftLeft s.val⟩ else none)

/-- The least power of two at least `x`; past `usize::MAX`, Rust's debug panic. -/
@[rust_fun "core::num::{usize}::next_power_of_two"]
def core.num.Usize.next_power_of_two (x : Std.Usize) : Result Std.Usize :=
  UScalar.tryMk .Usize x.val.nextPowerOfTwo

/-- The index of the lowest set bit; the width for `0`. -/
@[rust_fun "core::num::{usize}::trailing_zeros"]
def core.num.Usize.trailing_zeros (x : Std.Usize) : Result Std.U32 :=
  let w := UScalarTy.Usize.numBits
  UScalar.tryMk .U32 (((List.range w).find? x.val.testBit).getD w)

/-- `None` on a shift of the width or more. -/
@[rust_fun "core::num::{u64}::checked_shr"]
def core.num.U64.checked_shr (x : Std.U64) (s : Std.U32) : Result (Option Std.U64) :=
  ok (if s.val < 64 then some ⟨x.bv.ushiftRight s.val⟩ else none)

/-- A `u32` fits: Aeneas's `usize` has 32 bits or more. -/
@[rust_fun "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u32, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (x : Std.U32) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  ok (.Ok (UScalar.cast .Usize x))

@[rust_fun "core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt"]
opaque core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt :
  core.num.error.TryFromIntError → core.fmt.Formatter →
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

@[rust_fun "subtle::{subtle::Choice}::unwrap_u8"]
def subtle.Choice.unwrap_u8 (c : subtle.Choice) : Result Std.U8 := ok (if c then 1#u8 else 0#u8)

/-- `subtle` debug-asserts a 0 or a 1. -/
@[rust_fun "subtle::{core::convert::From<subtle::Choice, u8>}::from"]
def subtle.Choice.Insts.CoreConvertFromU8.from (x : Std.U8) : Result subtle.Choice :=
  if x.val = 0 then ok false else if x.val = 1 then ok true else fail .panic

@[rust_fun "subtle::{subtle::CtOption<@T>}::into_option"]
def subtle.CtOption.into_option {T : Type} (o : subtle.CtOption T) : Result (Option T) := ok o

@[rust_fun "subtle::{subtle::ConstantTimeGreater<u64>}::ct_gt"]
def U64.Insts.SubtleConstantTimeGreater.ct_gt (x y : Std.U64) : Result subtle.Choice :=
  ok (decide (x.val > y.val))

@[rust_const "solana_zk_sdk_pod::encryption::DECRYPT_HANDLE_LEN"]
def solana_zk_sdk_pod.encryption.DECRYPT_HANDLE_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::encryption::ELGAMAL_CIPHERTEXT_LEN"]
def solana_zk_sdk_pod.encryption.ELGAMAL_CIPHERTEXT_LEN : Result Std.Usize := ok 64#usize

@[rust_const "solana_zk_sdk_pod::encryption::ELGAMAL_PUBKEY_LEN"]
def solana_zk_sdk_pod.encryption.ELGAMAL_PUBKEY_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::encryption::ELGAMAL_SECRET_KEY_LEN"]
def solana_zk_sdk_pod.encryption.ELGAMAL_SECRET_KEY_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::encryption::ELGAMAL_KEYPAIR_LEN"]
def solana_zk_sdk_pod.encryption.ELGAMAL_KEYPAIR_LEN : Result Std.Usize := ok 64#usize

@[rust_const "solana_zk_sdk_pod::encryption::PEDERSEN_COMMITMENT_LEN"]
def solana_zk_sdk_pod.encryption.PEDERSEN_COMMITMENT_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::UNIT_LEN"]
def solana_zk_sdk_pod.UNIT_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::RISTRETTO_POINT_LEN"]
def solana_zk_sdk_pod.RISTRETTO_POINT_LEN : Result Std.Usize := ok 32#usize

@[rust_const "solana_zk_sdk_pod::SCALAR_LEN"]
def solana_zk_sdk_pod.SCALAR_LEN : Result Std.Usize := ok 32#usize

def encryption.pedersen.pedersen_h : Result Point := ok H

/-- A prover's `N` nonces, in one draw (`00-shared-helpers.patch`): off the verify path. -/
opaque sigma_proofs.random_nonces (N : Std.Usize) : Result (Array Scalar N)

/-! ### curve25519_dalek -/

/-! #### scalar -/

@[rust_const "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::ZERO"]
def curve25519_dalek.scalar.Scalar.ZERO : Result Scalar := ok 0

@[rust_const "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::ONE"]
def curve25519_dalek.scalar.Scalar.ONE : Result Scalar := ok 1

@[rust_fun "curve25519_dalek::scalar::{core::default::Default<curve25519_dalek::scalar::Scalar>}::default"]
def curve25519_dalek.scalar.Scalar.Insts.CoreDefaultDefault.default : Result Scalar := ok 0

/-- Overwrites with zero; the model has no memory to wipe. -/
@[rust_fun "curve25519_dalek::scalar::{zeroize::Zeroize<curve25519_dalek::scalar::Scalar>}::zeroize"]
def curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize : Scalar → Result Scalar :=
  fun _ => ok 0

@[rust_fun "curve25519_dalek::scalar::{core::clone::Clone<curve25519_dalek::scalar::Scalar>}::clone"]
def curve25519_dalek.scalar.Scalar.Insts.CoreCloneClone.clone : Scalar → Result Scalar := ok

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Add<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::add"]
def Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add :
    Scalar → Scalar → Result Scalar := liftFun2 (· + ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Add<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::add"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add :
    Scalar → Scalar → Result Scalar := liftFun2 (· + ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Add<curve25519_dalek::scalar::Scalar, &'b curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::add"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddSharedBScalarScalar.add :
    Scalar → Scalar → Result Scalar := liftFun2 (· + ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Sub<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::sub"]
def Shared0Scalar.Insts.CoreOpsArithSubSharedAScalarScalar.sub :
    Scalar → Scalar → Result Scalar := liftFun2 (· - ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Sub<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::sub"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithSubScalarScalar.sub :
    Scalar → Scalar → Result Scalar := liftFun2 (· - ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Sub<&'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::sub"]
def SharedAScalar.Insts.CoreOpsArithSubScalarScalar.sub :
    Scalar → Scalar → Result Scalar := liftFun2 (· - ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::SubAssign<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::sub_assign"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithSubAssignScalar.sub_assign :
    Scalar → Scalar → Result Scalar := liftFun2 (· - ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::AddAssign<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::add_assign"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddAssignScalar.add_assign :
    Scalar → Scalar → Result Scalar := liftFun2 (· + ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Neg<&'0 curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::neg"]
def Shared0Scalar.Insts.CoreOpsArithNegScalar.neg : Scalar → Result Scalar := liftFun1 (- ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Neg<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::neg"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithNegScalar.neg : Scalar → Result Scalar :=
  liftFun1 (- ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, &'b curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBScalarScalar.mul :
    Scalar → Scalar → Result Scalar := liftFun2 (· * ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Mul<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
def Shared0Scalar.Insts.CoreOpsArithMulSharedAScalarScalar.mul :
    Scalar → Scalar → Result Scalar := liftFun2 (· * ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Mul<&'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
def SharedAScalar.Insts.CoreOpsArithMulScalarScalar.mul :
    Scalar → Scalar → Result Scalar := liftFun2 (· * ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul :
    Scalar → Scalar → Result Scalar := liftFun2 (· * ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::MulAssign<curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar>}::mul_assign"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulAssignSharedAScalar.mul_assign :
    Scalar → Scalar → Result Scalar := liftFun2 (· * ·)

@[rust_fun "curve25519_dalek::scalar::{core::ops::arith::MulAssign<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul_assign"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulAssignScalar.mul_assign :
    Scalar → Scalar → Result Scalar := liftFun2 (· * ·)

/-- The sum of the items an iterator yields, borrowed as scalars. -/
@[rust_fun "curve25519_dalek::scalar::{core::iter::traits::accum::Sum<curve25519_dalek::scalar::Scalar, @T>}::sum"]
def curve25519_dalek.scalar.Scalar.Insts.CoreIterTraitsAccumSum.sum {T I : Type}
    (b : core.borrow.Borrow T Scalar) (it : core.iter.traits.iterator.Iterator I T) (i : I) :
    Result Scalar := do
  let l ← drain it (Usize.max + 1) i
  let ss ← l.mapM b.borrow
  ok ss.sum

/-- dalek's `invert` is `self^(ℓ-2)`, so `0` inverts to `0`, as in `ZMod`. -/
@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::invert"]
def curve25519_dalek.scalar.Scalar.invert : Scalar → Result Scalar := liftFun1 (·⁻¹)

/-- Inverts each scalar in place and returns the inverse of their product. dalek requires
    nonzero inputs and checks it by `debug_assert` only: with a zero among them, a release build
    returns zero and zeroes every scalar, as here. -/
@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::batch_invert"]
def curve25519_dalek.scalar.Scalar.batch_invert (s : Slice Scalar) :
    Result (Scalar × Slice Scalar) :=
  let p := s.val.prod
  ok (p⁻¹, Slice.from (s.val.map fun x => if p = 0 then 0 else x⁻¹) (by simp [s.property]))

@[rust_fun "curve25519_dalek::scalar::{core::cmp::PartialEq<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::eq"]
def curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq :
    Scalar → Scalar → Result Bool := liftFun2 (fun a b => decide (a = b))

@[rust_fun "curve25519_dalek::scalar::{subtle::ConstantTimeEq<curve25519_dalek::scalar::Scalar>}::ct_eq"]
def curve25519_dalek.scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq :
    Scalar → Scalar → Result subtle.Choice := liftFun2 (fun a b => decide (a = b))

/-- `b` on a set choice, else `a`. -/
@[rust_fun "curve25519_dalek::scalar::{subtle::ConditionallySelectable<curve25519_dalek::scalar::Scalar>}::conditional_select"]
def curve25519_dalek.scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select
    (a b : Scalar) (choice : subtle.Choice) : Result Scalar :=
  ok (if choice then b else a)

@[rust_fun "curve25519_dalek::scalar::{core::convert::From<curve25519_dalek::scalar::Scalar, u64>}::from"]
def curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from : Std.U64 → Result Scalar :=
  liftFun1 (fun n => ofNat n.val)

/-- `Some` exactly on a canonical encoding, a value below `ell` (which clears the high bit). -/
@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_canonical_bytes"]
def curve25519_dalek.scalar.Scalar.from_canonical_bytes (b : Array Std.U8 32#usize) :
    Result (subtle.CtOption Scalar) :=
  let n := leNat (bytesOf b.val)
  ok (if n < ell then some (ofNat n) else none)

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order_wide"]
def curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide (b : Array Std.U8 64#usize) :
    Result Scalar := ok (ofBytesWide (bytesOf b.val))

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::to_bytes"]
def curve25519_dalek.scalar.Scalar.to_bytes : Scalar → Result (Array Std.U8 32#usize) :=
  liftFun1 scalarArray

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::as_bytes"]
def curve25519_dalek.scalar.Scalar.as_bytes := curve25519_dalek.scalar.Scalar.to_bytes

/-! #### ristretto -/

/-- The identity. -/
@[rust_fun "curve25519_dalek::ristretto::{core::default::Default<curve25519_dalek::ristretto::RistrettoPoint>}::default"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreDefaultDefault.default : Result Point :=
  ok 0

@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::traits::Identity<curve25519_dalek::ristretto::RistrettoPoint>}::identity"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity :
    Result Point := ok 0

@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::traits::Identity<curve25519_dalek::ristretto::CompressedRistretto>}::identity"]
def curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity :
    Result CompressedPoint := ok compressedZero

/-- Overwrites with the identity; the model has no memory to wipe. -/
@[rust_fun "curve25519_dalek::ristretto::{zeroize::Zeroize<curve25519_dalek::ristretto::RistrettoPoint>}::zeroize"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.ZeroizeZeroize.zeroize :
    Point → Result Point := fun _ => ok 0

@[rust_const "curve25519_dalek::constants::RISTRETTO_BASEPOINT_POINT"]
def curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT : Result Point := ok G

@[rust_fun "curve25519_dalek::ristretto::{core::clone::Clone<curve25519_dalek::ristretto::RistrettoPoint>}::clone"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreCloneClone.clone :
    Point → Result Point := ok

@[rust_fun "curve25519_dalek::ristretto::{core::clone::Clone<curve25519_dalek::ristretto::CompressedRistretto>}::clone"]
def curve25519_dalek.ristretto.CompressedRistretto.Insts.CoreCloneClone.clone :
    CompressedPoint → Result CompressedPoint := ok

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Add<&'0 curve25519_dalek::ristretto::RistrettoPoint, &'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::add"]
def Shared0RistrettoPoint.Insts.CoreOpsArithAddSharedARistrettoPointRistrettoPoint.add :
    Point → Point → Result Point := liftFun2 (· + ·)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::AddAssign<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::add_assign"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreOpsArithAddAssignRistrettoPoint.add_assign :
    Point → Point → Result Point := liftFun2 (· + ·)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Neg<&'0 curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::neg"]
def Shared0RistrettoPoint.Insts.CoreOpsArithNegRistrettoPoint.neg : Point → Result Point :=
  liftFun1 (- ·)

/-- `b` on a set choice, else `a`. -/
@[rust_fun "curve25519_dalek::ristretto::{subtle::ConditionallySelectable<curve25519_dalek::ristretto::RistrettoPoint>}::conditional_select"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConditionallySelectable.conditional_select
    (a b : Point) (choice : subtle.Choice) : Result Point :=
  ok (if choice then b else a)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Sub<&'0 curve25519_dalek::ristretto::RistrettoPoint, &'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::sub"]
def Shared0RistrettoPoint.Insts.CoreOpsArithSubSharedARistrettoPointRistrettoPoint.sub :
    Point → Point → Result Point := liftFun2 (· - ·)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, &'b curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul :
    Scalar → Point → Result Point := liftFun2 (· • ·)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulRistrettoPointRistrettoPoint.mul :
    Scalar → Point → Result Point := liftFun2 (· • ·)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Mul<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul :
    Scalar → Point → Result Point := liftFun2 (· • ·)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Mul<&'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::scalar::Scalar, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def SharedARistrettoPoint.Insts.CoreOpsArithMulScalarRistrettoPoint.mul :
    Point → Scalar → Result Point := liftFun2 (fun p s => s • p)

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Mul<&'0 curve25519_dalek::ristretto::RistrettoPoint, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def Shared0RistrettoPoint.Insts.CoreOpsArithMulSharedAScalarRistrettoPoint.mul :
    Point → Scalar → Result Point := liftFun2 (fun p s => s • p)

@[rust_fun "curve25519_dalek::ristretto::{core::cmp::PartialEq<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::eq"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreCmpPartialEqRistrettoPoint.eq :
    Point → Point → Result Bool := liftFun2 (fun a b => decide (a = b))

@[rust_fun "curve25519_dalek::ristretto::{subtle::ConstantTimeEq<curve25519_dalek::ristretto::RistrettoPoint>}::ct_eq"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq :
    Point → Point → Result subtle.Choice := liftFun2 (fun a b => decide (a = b))

/-- dalek asserts the two `size_hint`s are exact and equal; on the exact-size iterators the
    sdk passes (arrays, vecs, chains of those) that is a length check, modeled here. An
    inexact iterator such as `filter` would panic in dalek and may succeed here. -/
@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::traits::MultiscalarMul<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::multiscalar_mul"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul
    {I J Clause0_Item Clause0_IntoIter Clause2_Item Clause2_IntoIter : Type}
    (ii : core.iter.traits.collect.IntoIterator I Clause0_Item Clause0_IntoIter)
    (bi : core.borrow.Borrow Clause0_Item Scalar)
    (ij : core.iter.traits.collect.IntoIterator J Clause2_Item Clause2_IntoIter)
    (bj : core.borrow.Borrow Clause2_Item Point) (scalars : I) (points : J) : Result Point := do
  let ss ← collect ii bi.borrow scalars
  let ps ← collect ij bj.borrow points
  if ss.length = ps.length then ok (msm ss ps) else fail .panic

/-- `none` if a point is `none`, else the sum; unequal lengths panic, as in `multiscalar_mul`. -/
@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::traits::VartimeMultiscalarMul<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::optional_multiscalar_mul"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsVartimeMultiscalarMulRistrettoPoint.optional_multiscalar_mul
    {I J Clause0_Item Clause0_IntoIter Clause2_IntoIter : Type}
    (ii : core.iter.traits.collect.IntoIterator I Clause0_Item Clause0_IntoIter)
    (bi : core.borrow.Borrow Clause0_Item Scalar)
    (ij : core.iter.traits.collect.IntoIterator J (Option Point) Clause2_IntoIter)
    (scalars : I) (points : J) : Result (Option Point) := do
  let ss ← collect ii bi.borrow scalars
  let ps ← collect ij ok points
  if ss.length = ps.length then ok ((ps.mapM id).map (msm ss)) else fail .panic

@[rust_fun "curve25519_dalek::ristretto::{subtle::ConstantTimeEq<curve25519_dalek::ristretto::CompressedRistretto>}::ct_eq"]
def curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq :
    CompressedPoint → CompressedPoint → Result subtle.Choice :=
  liftFun2 (fun a b => decide (a = b))

/-- Errors on any length but 32, the only way `cpFromSlice` fails. -/
@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::from_slice"]
def curve25519_dalek.ristretto.CompressedRistretto.from_slice (s : Slice Std.U8) :
    Result (core.result.Result CompressedPoint core.array.TryFromSliceError) :=
  ok (match cpFromSlice (bytesOf s.val) with | some c => .Ok c | none => .Err ())

@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::decompress"]
def curve25519_dalek.ristretto.CompressedRistretto.decompress :
    CompressedPoint → Result (Option Point) := liftFun1 ZkSdk.Curve.decompress

@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::RistrettoPoint}::compress"]
def curve25519_dalek.ristretto.RistrettoPoint.compress : Point → Result CompressedPoint :=
  liftFun1 ZkSdk.Curve.compress

@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::to_bytes"]
def curve25519_dalek.ristretto.CompressedRistretto.to_bytes :
    CompressedPoint → Result (Array Std.U8 32#usize) := liftFun1 cpArray

@[rust_fun "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::as_bytes"]
def curve25519_dalek.ristretto.CompressedRistretto.as_bytes :
    CompressedPoint → Result (Array Std.U8 32#usize) := liftFun1 cpArray

@[rust_fun "curve25519_dalek::ristretto::{core::fmt::Debug<curve25519_dalek::ristretto::RistrettoPoint>}::fmt"]
opaque curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreFmtDebug.fmt :
  Point → core.fmt.Formatter → FmtResult

/-! ### merlin

Total: merlin's panic on a buffer over `u32::MAX` bytes is unreachable from the sdk. -/

@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::new"]
def merlin.transcript.Transcript.new (domain : Slice Std.U8) : Result Transcript.State :=
  ok (ZkSdk.Transcript.new (bytesOf domain.val))

@[rust_fun "merlin::transcript::{core::clone::Clone<merlin::transcript::Transcript>}::clone"]
def merlin.transcript.Transcript.Insts.CoreCloneClone.clone :
    Transcript.State → Result Transcript.State := ok

@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::append_message"]
def merlin.transcript.Transcript.append_message (t : Transcript.State)
    (label message : Slice Std.U8) : Result Transcript.State :=
  ok (ZkSdk.Transcript.absorb t (bytesOf label.val) (bytesOf message.val))

@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::append_u64"]
def merlin.transcript.Transcript.append_u64 (t : Transcript.State) (label : Slice Std.U8)
    (n : Std.U64) : Result Transcript.State :=
  ok (ZkSdk.Transcript.absorbU64 t (bytesOf label.val) n.val)

/-- Rust fills the caller's `dest` buffer in place, so the returned slice has `dest`'s length. -/
@[rust_fun "merlin::transcript::{merlin::transcript::Transcript}::challenge_bytes"]
def merlin.transcript.Transcript.challenge_bytes (t : Transcript.State)
    (label dest : Slice Std.U8) : Result (Transcript.State × Slice Std.U8) :=
  let out := ZkSdk.Transcript.squeeze t (bytesOf label.val) dest.val.length
  ok (out.1, Slice.from ((out.2.map u8).take dest.val.length) (by simp [dest.property]))

/-! ### Lemmas: `multiscalar_mul` over arrays, for every target's bridge -/

/-- Collecting an array through a list-backed `IntoIterator` and an identity borrow gives its
    items. The per-target instances satisfy the hypotheses by `rfl`. -/
theorem collect_array {T : Type} {n : Usize}
    (ii : core.iter.traits.collect.IntoIterator (Array T n) T (core.array.iter.IntoIter T n))
    (hinto : ∀ a, ii.into_iter a = ok a.val)
    (hnext : ∀ l, ii.iteratorInst.next l = ok (l.head?, l.tail)) (a : Array T n) :
    collect ii ok a = ok a.val := by
  simp [collect, hinto,
    drain_list ii.iteratorInst hnext (Usize.max + 1) a.val (by have := a.property; scalar_tac)]

/-- `multiscalar_mul` over two arrays of one length is the interface's `msm`. -/
theorem multiscalar_mul_arrays {n : Usize}
    (ii : core.iter.traits.collect.IntoIterator (Array Scalar n) Scalar
      (core.array.iter.IntoIter Scalar n)) (bi : core.borrow.Borrow Scalar Scalar)
    (ij : core.iter.traits.collect.IntoIterator (Array Point n) Point
      (core.array.iter.IntoIter Point n)) (bj : core.borrow.Borrow Point Point)
    (hii : ∀ a, ii.into_iter a = ok a.val)
    (hin : ∀ l, ii.iteratorInst.next l = ok (l.head?, l.tail))
    (hij : ∀ a, ij.into_iter a = ok a.val)
    (hjn : ∀ l, ij.iteratorInst.next l = ok (l.head?, l.tail))
    (hbi : bi.borrow = ok) (hbj : bj.borrow = ok) (ss : Array Scalar n) (ps : Array Point n) :
    curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul
      ii bi ij bj ss ps = ok (msm ss.val ps.val) := by
  simp [curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul,
    hbi, hbj, collect_array ii hii hin, collect_array ij hij hjn]

/-- `optional_multiscalar_mul` over an array of scalars and points all `some` is their `msm`. -/
theorem optional_multiscalar_mul_some {n : Usize}
    (ii : core.iter.traits.collect.IntoIterator (Array Scalar n) Scalar
      (core.array.iter.IntoIter Scalar n)) (bi : core.borrow.Borrow Scalar Scalar)
    (hii : ∀ a, ii.into_iter a = ok a.val)
    (hin : ∀ l, ii.iteratorInst.next l = ok (l.head?, l.tail)) (hbi : bi.borrow = ok)
    (ss : Array Scalar n) (ps : List Point) (h : ps.length = n.val) :
    curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsVartimeMultiscalarMulRistrettoPoint.optional_multiscalar_mul
      ii bi (listIntoIterator (Option Point)) ss (ps.map some) = ok (some (msm ss.val ps)) := by
  have hsome : ∀ l : List Point, l.mapM some = some l := by
    intro l
    induction l <;> simp_all [List.mapM_cons]
  simp only [curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsVartimeMultiscalarMulRistrettoPoint.optional_multiscalar_mul,
    hbi, collect_array ii hii hin, bind_ok]
  simp only [collect, listIntoIterator, bind_ok]
  rw [drain_list _ (fun _ => rfl) (Usize.max + 1) _ (by simp [h]; scalar_tac)]
  simp [h, hsome]

end
