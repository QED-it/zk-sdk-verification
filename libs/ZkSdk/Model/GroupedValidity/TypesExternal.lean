-- External-type bridge for the `GroupedValidity` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- Shared types (curve, `subtle`, rng, merlin): see `Model/CommonTypesExternal.lean`.
-- Here: the array and slice-chunk iterators.
import Aeneas
import ZkSdk.Model.CommonTypesExternal
open Aeneas Aeneas.Std Result

/-- An array's by-value iterator: the items not yet yielded. -/
@[rust_type "core::array::iter::IntoIter"]
abbrev core.array.iter.IntoIter (T : Type) (_ : Std.Usize) : Type := List T

/-- `slice.chunks(size)`: the part not yet yielded, and the chunk size. -/
@[rust_type "core::slice::iter::Chunks"]
structure core.slice.iter.Chunks (T : Type) where
  rest : Slice T
  size : Std.Usize
