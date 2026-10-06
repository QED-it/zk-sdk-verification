-- External-type bridge for the `Pedersen` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- Shared types (curve, `subtle`, rng): see `Model/CommonTypesExternal.lean`.
-- Opaque (not `axiom`): formatting.
import Aeneas
import ZkSdk.Model.CommonTypesExternal
open Aeneas Aeneas.Std Result

opaque core.fmt.builders.DebugTuple : Type
