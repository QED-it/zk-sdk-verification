-- External-type bridge for the `Pedersen` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- The curve types are identified with `ZkSdk.Interface.Curve`, so the model is typed
-- against the trusted interface; `subtle`'s two are `Bool` and `Option`. `abbrev`, not
-- `def`: `simp` must see through the dalek names to the interface's, or the bridge proofs
-- stall. The two formatting/rng types nothing under A1.1 reaches stay uninterpreted, as
-- `opaque` rather than the template's `axiom` (`Interface/` holds the development's axioms);
-- `@[rust_type]` refuses an `opaque`, so they carry no name tag.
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

opaque core.fmt.builders.DebugTuple : Type

opaque rand_core.error.Error : Type
