-- External-type bridge (hand-written; fills Aeneas's TypesExternal_Template).
--
-- Aeneas emits the curve25519-dalek types it cannot translate as opaque holes. Here we
-- fill those holes by *identifying* them with the axiomatized interface in
-- `CtVerification.Spec.Curve`, so the generated model (`SolanaZkSdk.Types`) is typed
-- against the trusted curve interface rather than against fresh, disconnected axioms.
-- The `@[rust_type "..."]` attribute is Aeneas's linkage from the Rust path to this def.
import Aeneas
import CtVerification.Spec.Curve
import CtVerification.Spec.Transcript
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

@[rust_type "curve25519_dalek::ristretto::RistrettoPoint"]
def curve25519_dalek.ristretto.RistrettoPoint : Type := CT.Curve.Point

@[rust_type "curve25519_dalek::scalar::Scalar"]
def curve25519_dalek.scalar.Scalar : Type := CT.Curve.Scalar

@[rust_type "curve25519_dalek::ristretto::CompressedRistretto"]
def curve25519_dalek.ristretto.CompressedRistretto : Type := CT.Curve.CompressedPoint

-- The merlin transcript, filled ahead of the `ZksdkTranscript` target: its
-- FunsExternal template (extractions/zksdk/ZksdkTranscript/) is already emitted and
-- stable, even though the sdk-side wrappers still fail in Aeneas.
@[rust_type "merlin::transcript::Transcript"]
def merlin.transcript.Transcript : Type := CT.Transcript.State
