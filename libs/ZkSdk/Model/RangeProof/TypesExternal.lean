-- External-type bridge for the `RangeProof` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- Shared types (curve, `subtle`, merlin, `core` iterators): see `Model/CommonTypesExternal.lean`.
-- Here, hand-modeled: the generator table and its iterator (`range_proof::generators`,
-- `opaque_extra` in `targets.toml`).
import Aeneas
import ZkSdk.Model.CommonTypesExternal
open Aeneas Aeneas.Std Result

/-- `RangeProofGens`: its capacity. `G_vec` and `H_vec` hold that many generators each. -/
structure solana_zk_sdk.range_proof.generators.RangeProofGens where
  gens_capacity : Std.Usize

/-- `GensIter`: the generator sequence, `array.len()`, `n` and `gen_idx`. -/
structure solana_zk_sdk.range_proof.generators.GensIter where
  array : Nat → ZkSdk.Curve.Point
  len : Std.Usize
  n : Std.Usize
  gen_idx : Std.Usize
