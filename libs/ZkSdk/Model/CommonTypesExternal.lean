-- External-type bridge shared by every target (hand-written; imported by each target's
-- TypesExternal.lean).
--
-- Here: the dalek and `subtle` types, as `ZkSdk.Interface.Curve`'s, and merlin's `Transcript`, as
-- `ZkSdk.Interface.Transcript`'s `State`.
-- `abbrev`, not `def`: `simp` must see through them, or bridge proofs stall.
-- Opaque (not `axiom`): `rand_core`'s error.
import Aeneas
import ZkSdk.Interface.Curve
import ZkSdk.Interface.Transcript
open Aeneas Aeneas.Std Result

@[rust_type "curve25519_dalek::ristretto::RistrettoPoint"]
abbrev curve25519_dalek.ristretto.RistrettoPoint : Type := ZkSdk.Curve.Point

@[rust_type "curve25519_dalek::scalar::Scalar"]
abbrev curve25519_dalek.scalar.Scalar : Type := ZkSdk.Curve.Scalar

@[rust_type "curve25519_dalek::ristretto::CompressedRistretto"]
abbrev curve25519_dalek.ristretto.CompressedRistretto : Type := ZkSdk.Curve.CompressedPoint

/-- A `u8` holding 0 or 1. -/
@[rust_type "subtle::Choice"]
abbrev subtle.Choice : Type := Bool

/-- An `Option` behind constant-time accessors. -/
@[rust_type "subtle::CtOption"]
abbrev subtle.CtOption (T : Type) : Type := Option T

opaque rand_core.error.Error : Type

@[rust_type "merlin::transcript::Transcript"]
abbrev merlin.transcript.Transcript : Type := ZkSdk.Transcript.State
