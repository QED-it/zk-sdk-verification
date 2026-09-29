-- External-type bridge for the `ElGamal` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- The curve and `subtle` types are those of `Model/Pedersen/TypesExternal.lean`. `Zeroizing`
-- is its content: wiping on drop is not modeled. What nothing under A1.3/A1.4 reaches - the
-- rng error and the `discrete_log` solver, opaque by scope - stays uninterpreted, as
-- `opaque` rather than the template's `axiom` (`Interface/` holds the development's axioms);
-- `@[rust_type]` refuses an `opaque`.
import Aeneas
import ZkSdk.Interface.Curve
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

@[rust_type "curve25519_dalek::ristretto::RistrettoPoint"]
abbrev curve25519_dalek.ristretto.RistrettoPoint : Type := ZkSdk.Curve.Point

@[rust_type "curve25519_dalek::scalar::Scalar"]
abbrev curve25519_dalek.scalar.Scalar : Type := ZkSdk.Curve.Scalar

@[rust_type "curve25519_dalek::ristretto::CompressedRistretto"]
abbrev curve25519_dalek.ristretto.CompressedRistretto : Type := ZkSdk.Curve.CompressedPoint

/-- A `u8` holding 0 or 1; constant-timeness is not modeled. -/
@[rust_type "subtle::Choice"]
abbrev subtle.Choice : Type := Bool

/-- An `Option` behind constant-time accessors; constant-timeness is not modeled. -/
@[rust_type "subtle::CtOption"]
abbrev subtle.CtOption (T : Type) : Type := Option T

/-- The value it wraps; the wipe on drop is not modeled. -/
@[rust_type "zeroize::Zeroizing"]
abbrev zeroize.Zeroizing (Z : Type) : Type := Z

opaque rand_core.error.Error : Type

opaque encryption.discrete_log.DiscreteLog : Type
