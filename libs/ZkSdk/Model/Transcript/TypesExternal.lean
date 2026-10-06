-- External-type bridge for the `Transcript` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- Shared types (curve, `subtle`, rng): see `Model/CommonTypesExternal.lean`.
-- Here: merlin's `Transcript`, as `ZkSdk.Interface.Transcript`'s `State`.
import Aeneas
import ZkSdk.Model.CommonTypesExternal
import ZkSdk.Interface.Transcript
open Aeneas Aeneas.Std Result

@[rust_type "merlin::transcript::Transcript"]
abbrev merlin.transcript.Transcript : Type := ZkSdk.Transcript.State
