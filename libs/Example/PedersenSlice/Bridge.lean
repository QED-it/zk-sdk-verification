-- Bridge verification: the Aeneas-extracted solana-zk-sdk types reduce, through the
-- hand-written TypesExternal bridge, to the trusted interface in ZkSdk.Spec.Curve - i.e.
-- the extracted code is typed against the axiomatized curve, not against fresh axioms.
--
-- Only the two Pedersen lines observe generated output (`Types.lean`), so only they can
-- catch extraction drift. The transcript line records that the same discipline binds the
-- merlin boundary. Behavioural checks belong with `FunsExternal`, not here: both sides of
-- those are hand-written, so they restate the spec rather than test it.
import Example.PedersenSlice.Types

open ZkSdk

/-- The extracted Pedersen commitment type *is* the trusted Ristretto group. -/
example : solana_zk_sdk.encryption.pedersen.PedersenCommitment = Curve.Point := rfl

/-- The extracted Pedersen opening type *is* the trusted scalar field. -/
example : solana_zk_sdk.encryption.pedersen.PedersenOpening = Curve.Scalar := rfl

/-- The merlin transcript type is bound the same way, by `TypesExternal`. -/
example : merlin.transcript.Transcript = Transcript.State := rfl
