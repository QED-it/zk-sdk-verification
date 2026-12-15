-- External-type bridge for the `RangeProof` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- Shared types (curve, `subtle`, merlin): see `Model/CommonTypesExternal.lean`.
-- Here: the `core` iterator adapters the verifiers chain that Aeneas's library lacks.
-- Hand-modeled: the generator table and its iterator (`range_proof::generators`, `opaque_extra`
-- in `targets.toml`).
import Aeneas
import ZkSdk.Model.CommonTypesExternal
open Aeneas Aeneas.Std Result

universe u v w x y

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

/-- `once(x)`: the item not yet yielded. -/
@[rust_type "core::iter::sources::once::Once"]
abbrev core.iter.sources.once.Once (T : Type u) : Type u := Option T

/-- `RangeProofGens`: its capacity. `G_vec` and `H_vec` hold that many generators each. -/
structure solana_zk_sdk.range_proof.generators.RangeProofGens where
  gens_capacity : Std.Usize

/-- `GensIter`: the generator sequence, `array.len()`, `n` and `gen_idx`. -/
structure solana_zk_sdk.range_proof.generators.GensIter where
  array : Nat → ZkSdk.Curve.Point
  len : Std.Usize
  n : Std.Usize
  gen_idx : Std.Usize
