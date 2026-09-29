-- External-type bridge for the `Derivation` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- The curve and `subtle` types are those of `Model/Pedersen/TypesExternal.lean`, and
-- `Zeroizing` those of `Model/ElGamal/TypesExternal.lean`. A `Signature` is its 64 bytes.
-- `AeKey` is opaque by scope (auth_encryption) and stays uninterpreted, as `opaque` rather
-- than the template's `axiom`; `@[rust_type]` refuses an `opaque`.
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

/-- `solana_signature::Signature`, a `[u8; 64]` newtype. -/
@[rust_type "solana_signature::Signature"]
abbrev solana_signature.Signature : Type := Array Std.U8 64#usize

/-- A `u8` holding 0 or 1; constant-timeness is not modeled. -/
@[rust_type "subtle::Choice"]
abbrev subtle.Choice : Type := Bool

/-- The value it wraps; the wipe on drop is not modeled. -/
@[rust_type "zeroize::Zeroizing"]
abbrev zeroize.Zeroizing (Z : Type) : Type := Z

opaque encryption.auth_encryption.AeKey : Type
