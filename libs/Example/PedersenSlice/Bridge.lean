-- Bridge verification: the Aeneas-extracted solana-zk-sdk types reduce, through the
-- hand-written TypesExternal bridge, to the trusted interface in ZkSdk.Spec.Curve.
-- These `rfl`s hold only because TypesExternal identifies curve25519-dalek's opaque types
-- with `ZkSdk.Curve.Point`/`ZkSdk.Curve.Scalar` - i.e. the extracted code is typed against the
-- axiomatized curve, not against disconnected fresh axioms.
import Example.PedersenSlice.Types
import Example.PedersenSlice.FunsExternal
import ZkSdk.Spec.Pedersen

open ZkSdk

/-- The extracted Pedersen commitment type *is* the trusted Ristretto group. -/
example : solana_zk_sdk.encryption.pedersen.PedersenCommitment = Curve.Point := rfl

/-- The extracted Pedersen opening type *is* the trusted scalar field. -/
example : solana_zk_sdk.encryption.pedersen.PedersenOpening = Curve.Scalar := rfl

/-- Consequently, a value of the extracted commitment type can be read directly as a
    point in the trusted group - so the A1.1 spec (`ZkSdk.Pedersen.commit`) talks about the
    same objects the extracted code produces. -/
example (c : solana_zk_sdk.encryption.pedersen.PedersenCommitment) : Curve.Point := c

/-! ### Transcript boundary (`FunsExternal.lean`) -/

/-- The extracted merlin transcript type *is* the trusted transcript model. -/
example : merlin.transcript.Transcript = Transcript.State := rfl

/-- Absorbing through the extracted `append_message` is absorbing in the model - so a
    transcript-shape lemma proven about `ZkSdk.Transcript` transfers to the extracted code. -/
example (t : merlin.transcript.Transcript) (l m : Aeneas.Std.Slice Aeneas.Std.U8) :
    merlin.transcript.Transcript.append_message t l m
      = Aeneas.Std.Result.ok (Transcript.absorb t (Bridge.bytesOf l) (Bridge.bytesOf m)) := rfl

/-- Likewise for the squeeze: the challenge the extracted code sees is `challengeOf` of
    the history absorbed so far, with dest length recorded on the event. The sdk only
    ever passes 64. -/
example (t : merlin.transcript.Transcript) (l d : Aeneas.Std.Slice Aeneas.Std.U8)
    (h : d.val.length = 64) :
    (merlin.transcript.Transcript.challenge_bytes t l d >>= fun r => .ok r.1)
      = Aeneas.Std.Result.ok
          (List.append t [Transcript.Item.challenge (Bridge.bytesOf l) 64]) := by
  simp [merlin.transcript.Transcript.challenge_bytes, h, Transcript.squeeze]
  rfl
