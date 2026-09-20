-- External-type bridge for the `Transcript` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- The four opaque types the template declares, identified with `ZkSdk.Interface.{Curve,
-- Transcript}` so the generated model is typed against the trusted interfaces, not fresh
-- axioms.
-- Written ahead of the target extracting: the template is stable even though the
-- sdk-side wrappers still fail to translate.
import Aeneas
import ZkSdk.Interface.Curve
import ZkSdk.Interface.Transcript
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

@[rust_type "curve25519_dalek::scalar::Scalar"]
def curve25519_dalek.scalar.Scalar : Type := ZkSdk.Curve.Scalar

@[rust_type "curve25519_dalek::ristretto::CompressedRistretto"]
def curve25519_dalek.ristretto.CompressedRistretto : Type := ZkSdk.Curve.CompressedPoint

/-- A `u8` holding 0 or 1; constant-timeness is not modeled. -/
@[rust_type "subtle::Choice"]
def subtle.Choice : Type := Bool

@[rust_type "merlin::transcript::Transcript"]
def merlin.transcript.Transcript : Type := ZkSdk.Transcript.State
