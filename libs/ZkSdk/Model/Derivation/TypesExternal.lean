-- External-type bridge for the `Derivation` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- Shared types (curve, `subtle`): see `Model/CommonTypesExternal.lean`.
-- Here: `Signature`, `Zeroizing`.
-- Opaque (not `axiom`): `AeKey`, by scope (auth_encryption); `@[rust_type]` refuses an
-- `opaque`.
import Aeneas
import ZkSdk.Model.CommonTypesExternal
open Aeneas Aeneas.Std Result

/-- `solana_signature::Signature`, a `[u8; 64]` newtype. -/
@[rust_type "solana_signature::Signature"]
abbrev solana_signature.Signature : Type := Array Std.U8 64#usize

/-- The value it wraps; the wipe on drop is not modeled. -/
@[rust_type "zeroize::Zeroizing"]
abbrev zeroize.Zeroizing (Z : Type) : Type := Z

opaque encryption.auth_encryption.AeKey : Type
