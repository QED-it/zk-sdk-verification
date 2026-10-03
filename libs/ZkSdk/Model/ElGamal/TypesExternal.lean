-- External-type bridge for the `ElGamal` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- The curve, `subtle` and rng types are shared, in `Model/CommonTypesExternal.lean`.
-- `Zeroizing` is its content: wiping on drop is not modeled. The `discrete_log` solver,
-- opaque by scope, stays uninterpreted, as `opaque` rather than the template's `axiom`
-- (`Interface/` holds the development's axioms).
import Aeneas
import ZkSdk.Model.CommonTypesExternal
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

/-- The value it wraps; the wipe on drop is not modeled. -/
@[rust_type "zeroize::Zeroizing"]
abbrev zeroize.Zeroizing (Z : Type) : Type := Z

opaque encryption.discrete_log.DiscreteLog : Type
