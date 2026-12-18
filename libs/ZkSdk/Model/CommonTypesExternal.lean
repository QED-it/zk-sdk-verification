-- External-type bridge shared by every target (hand-written; imported by each target's
-- TypesExternal.lean).
--
-- Here: the dalek and `subtle` types, as `ZkSdk.Interface.Curve`'s, merlin's `Transcript`, as
-- `ZkSdk.Interface.Transcript`'s `State`, and the `core` iterators: array, slice chunks, `Chain`,
-- `FlatMap`, `TakeWhile`, `Once`, `RepeatN`.
-- `abbrev`, not `def`: `simp` must see through them, or bridge proofs stall.
-- Opaque (not `axiom`): `rand_core`'s error.
import Aeneas
import ZkSdk.Interface.Curve
import ZkSdk.Interface.Transcript
open Aeneas Aeneas.Std Result

universe u v w x y

@[rust_type "curve25519_dalek::ristretto::RistrettoPoint"]
abbrev curve25519_dalek.ristretto.RistrettoPoint : Type := ZkSdk.Curve.Point

@[rust_type "curve25519_dalek::scalar::Scalar"]
abbrev curve25519_dalek.scalar.Scalar : Type := ZkSdk.Curve.Scalar

@[rust_type "curve25519_dalek::ristretto::CompressedRistretto"]
abbrev curve25519_dalek.ristretto.CompressedRistretto : Type := ZkSdk.Curve.CompressedPoint

/-- A `u8` holding 0 or 1. -/
@[rust_type "subtle::Choice"]
abbrev subtle.Choice : Type := Bool

/-- An `Option` behind constant-time accessors. -/
@[rust_type "subtle::CtOption"]
abbrev subtle.CtOption (T : Type) : Type := Option T

opaque rand_core.error.Error : Type

@[rust_type "merlin::transcript::Transcript"]
abbrev merlin.transcript.Transcript : Type := ZkSdk.Transcript.State

/-- An array's by-value iterator: the items not yet yielded. -/
@[rust_type "core::array::iter::IntoIter"]
abbrev core.array.iter.IntoIter (T : Type) (_ : Std.Usize) : Type := List T

/-- `slice.chunks(size)`: the part not yet yielded, and the chunk size. -/
@[rust_type "core::slice::iter::Chunks"]
structure core.slice.iter.Chunks (T : Type) where
  rest : Slice T
  size : Std.Usize

/-- `a.chain(b)`: `a` until it ends, when it is dropped, then `b`. -/
@[rust_type "core::iter::adapters::chain::Chain"]
structure core.iter.adapters.chain.Chain (A : Type u) (B : Type v) where
  a : Option A
  b : B

/-- `outer.flat_map(f)`: the inner iterator being drained, if any, then the rest of `outer`. -/
@[rust_type "core::iter::adapters::flatten::FlatMap"]
structure core.iter.adapters.flatten.FlatMap (I : Type u) (U : Type v) (F : Type w)
    (Item : Type x) (IntoIter : Type y) where
  outer : I
  f : F
  front : Option IntoIter

/-- `inner.take_while(pred)`: `stopped` once `pred` has rejected an item. -/
@[rust_type "core::iter::adapters::take_while::TakeWhile"]
structure core.iter.adapters.take_while.TakeWhile (I : Type u) (P : Type v) where
  inner : I
  pred : P
  stopped : Bool

/-- `repeat_n(x, n)`: the items not yet yielded. -/
@[rust_type "core::iter::sources::repeat_n::RepeatN"]
abbrev core.iter.sources.repeat_n.RepeatN (A : Type u) : Type u := List A

/-- `once(x)`: the item not yet yielded. -/
@[rust_type "core::iter::sources::once::Once"]
abbrev core.iter.sources.once.Once (T : Type u) : Type u := Option T
