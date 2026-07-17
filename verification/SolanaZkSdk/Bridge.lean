-- Bridge verification: the Aeneas-extracted solana-zk-sdk types reduce, through the
-- hand-written TypesExternal bridge, to the trusted interface in CtVerification.Spec.Curve.
-- These `rfl`s hold only because TypesExternal identifies curve25519-dalek's opaque types
-- with `CT.Curve.Point`/`CT.Curve.Scalar` — i.e. the extracted code is typed against the
-- axiomatized curve, not against disconnected fresh axioms.
import SolanaZkSdk.Types
import CtVerification.Spec.Pedersen

open CT

/-- The extracted Pedersen commitment type *is* the trusted Ristretto group. -/
example : solana_zk_sdk.encryption.pedersen.PedersenCommitment = Curve.Point := rfl

/-- The extracted Pedersen opening type *is* the trusted scalar field. -/
example : solana_zk_sdk.encryption.pedersen.PedersenOpening = Curve.Scalar := rfl

/-- Consequently, a value of the extracted commitment type can be read directly as a
    point in the trusted group — so the A1.1 spec (`CT.Pedersen.commit`) talks about the
    same objects the extracted code produces. -/
example (c : solana_zk_sdk.encryption.pedersen.PedersenCommitment) : Curve.Point := c
