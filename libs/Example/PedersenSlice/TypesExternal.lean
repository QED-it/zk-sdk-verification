-- External-type bridge (hand-written; fills Aeneas's TypesExternal_Template).
--
-- Aeneas emits the curve25519-dalek types it cannot translate as opaque holes. Here we
-- fill those holes by *identifying* them with the axiomatized interface in
-- `ZkSdk.Spec.Curve`, so the generated model (`Example.PedersenSlice.Types`) is typed
-- against the trusted curve interface rather than against fresh, disconnected axioms.
-- The `@[rust_type "..."]` attribute is Aeneas's linkage from the Rust path to this def.
import Aeneas
import ZkSdk.Spec.Curve
import ZkSdk.Spec.Transcript
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

@[rust_type "curve25519_dalek::ristretto::RistrettoPoint"]
def curve25519_dalek.ristretto.RistrettoPoint : Type := ZkSdk.Curve.Point

@[rust_type "curve25519_dalek::scalar::Scalar"]
def curve25519_dalek.scalar.Scalar : Type := ZkSdk.Curve.Scalar

@[rust_type "curve25519_dalek::ristretto::CompressedRistretto"]
def curve25519_dalek.ristretto.CompressedRistretto : Type := ZkSdk.Curve.CompressedPoint

-- The merlin transcript, filled ahead of the ZkSdk scope's `Transcript` target: its
-- FunsExternal template is already emitted and stable, even though the sdk-side
-- wrappers still fail in Aeneas.
@[rust_type "merlin::transcript::Transcript"]
def merlin.transcript.Transcript : Type := ZkSdk.Transcript.State
