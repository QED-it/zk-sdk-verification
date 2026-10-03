-- Shared external types: the curve25519-dalek and `subtle` types every target's
-- `TypesExternal.lean` would otherwise repeat, identified with `ZkSdk.Interface.Curve`.
-- Imported by each target's `TypesExternal.lean`.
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

opaque rand_core.error.Error : Type
