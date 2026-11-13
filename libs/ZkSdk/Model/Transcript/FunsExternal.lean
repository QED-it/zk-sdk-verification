-- External-function bridge for the `Transcript` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- Shared bindings (curve, merlin): see `Model/CommonFunsExternal.lean`.
-- Here: dalek's blanket `IsIdentity`, over this target's trait structures.
import ZkSdk.Model.Transcript.Types
import ZkSdk.Model.CommonFunsExternal
open Aeneas Aeneas.Std Result
open solana_zk_sdk ZkSdk ZkSdk.Bridge

/-! ### dalek's blanket `IsIdentity` -/

/-- `IsIdentity::is_identity`: `self.ct_eq(&T::identity())`. -/
@[rust_fun "curve25519_dalek::traits::{curve25519_dalek::traits::IsIdentity<@T>}::is_identity"]
def curve25519_dalek.traits.IsIdentity.Blanket.is_identity {T : Type}
    (ctEqInst : subtle.ConstantTimeEq T) (identityInst : curve25519_dalek.traits.Identity T)
    (x : T) : Result Bool := do
  let identity ← identityInst.identity
  ctEqInst.ct_eq x identity
