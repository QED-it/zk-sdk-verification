-- External-type bridge for the `BatchedGroupedValidity` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- Shared types (curve, `subtle`, rng): see `Model/CommonTypesExternal.lean`.
-- Here: an array's `IntoIter` as the list of its remaining elements, and merlin's `Transcript`
-- as `ZkSdk.Interface.Transcript`'s `State` (as in `Model/Transcript/TypesExternal.lean`).
-- Opaque (not `axiom`): `Chunks` (used only by `from_bytes`).
import Aeneas
import ZkSdk.Model.CommonTypesExternal
import ZkSdk.Interface.Transcript
open Aeneas Aeneas.Std Result

@[rust_type "core::array::iter::IntoIter"]
abbrev core.array.iter.IntoIter (T : Type) (_N : Std.Usize) : Type := List T

opaque core.slice.iter.Chunks (T : Type) : Type

@[rust_type "merlin::transcript::Transcript"]
abbrev merlin.transcript.Transcript : Type := ZkSdk.Transcript.State
