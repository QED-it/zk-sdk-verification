-- External-type bridge for the `ElGamal` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- Shared types (curve, `subtle`, rng): see `Model/CommonTypesExternal.lean`.
-- Here: `Zeroizing`.
-- Opaque (not `axiom`): `discrete_log`.
import Aeneas
import ZkSdk.Model.CommonTypesExternal
open Aeneas Aeneas.Std Result

/-- The value it wraps; the wipe on drop is not modeled. -/
@[rust_type "zeroize::Zeroizing"]
abbrev zeroize.Zeroizing (Z : Type) : Type := Z

opaque encryption.discrete_log.DiscreteLog : Type
