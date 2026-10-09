-- External-function bridge for the `Transcript` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- Shared bindings (curve, merlin, four `TranscriptProtocol` methods): see
-- `Model/CommonFunsExternal.lean`.
-- Here: `validate_and_append_point`, whose result type is this target's `TranscriptError`.
import ZkSdk.Model.Transcript.Types
import ZkSdk.Model.CommonFunsExternal
open Aeneas Aeneas.Std Result
open solana_zk_sdk ZkSdk ZkSdk.Bridge

/-! ### `TranscriptProtocol::validate_and_append_point` -/

/-- `Err(ValidationError)` on the identity, else `append_point(label, point)`. -/
def merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point
    (t : Transcript.State) (label : Slice Std.U8)
    (point : curve25519_dalek.ristretto.CompressedRistretto) :
    Result (core.result.Result Unit errors.TranscriptError × Transcript.State) := do
  -- dalek's blanket `IsIdentity::is_identity`: `ct_eq` against `Identity::identity`.
  let identity ←
    curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity
  let isIdentity ← curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq
    point identity
  if isIdentity then ok (.Err .ValidationError, t)
  else do
    let bytes ← curve25519_dalek.ristretto.CompressedRistretto.as_bytes point
    let t' ← merlin.transcript.Transcript.append_message t label bytes.to_slice
    ok (.Ok (), t')
