-- External-type bridge for the `Pedersen` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- The curve, `subtle` and rng types are shared, in `Model/CommonTypesExternal.lean`. The
-- formatting type nothing under A1.1 reaches stays uninterpreted, as `opaque` rather than the
-- template's `axiom` (`Interface/` holds the development's axioms).
import Aeneas
import ZkSdk.Model.CommonTypesExternal
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

opaque core.fmt.builders.DebugTuple : Type
