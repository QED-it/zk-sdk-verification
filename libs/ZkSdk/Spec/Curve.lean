/-
`Spec/Curve.lean` — axiomatized curve-arithmetic interface.

The Ristretto group arithmetic lives in `curve25519-dalek` and is the code that cannot
go through Aeneas (unsafe, SIMD, constant-time bit-twiddling). Per the proposal it is
*axiomatized*, not verified from source: we expose it as a trusted interface and every
theorem that rests on it does so through this file. These `axiom`s are therefore
expected to appear in the `#print axioms` trust surface (Tier 2, trusted base).

Scope: this axiomatized interface contains only what we need and nothing else.
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.ZMod.Basic

namespace CT

/-- Byte strings. `List UInt8`, not `ByteArray`, throughout `Spec/`; see
`Spec/Transcript.lean` §0 for why. Declared here rather than in Transcript.lean
because `Curve.Scalar.fromBytesModOrderWide_spec` has to mention `leToNat`, and
Curve.lean is the lower layer. -/
abbrev Bytes := List UInt8

/-- Little-endian decode. Same reason as `Bytes`: it appears in a Curve axiom, so
it cannot live in Transcript.lean. -/
def leToNat (bs : Bytes) : Nat :=
  bs.foldr (fun b acc => acc * 256 + b.toNat) 0

namespace Curve

/-! ## Scalars, points, and the module structure -/

/-- The Ristretto scalar field (`curve25519_dalek::scalar::Scalar`; order the prime `ℓ`). -/
axiom Scalar : Type

/-- The Ristretto prime-order group of points (`curve25519_dalek::ristretto::RistrettoPoint`). -/
axiom Point : Type

axiom instFieldScalar : Field Scalar
attribute [instance] instFieldScalar

axiom instAddCommGroupPoint : AddCommGroup Point
attribute [instance] instAddCommGroupPoint

/-- Scalar multiplication `•` of a group point by a field scalar, and its module laws
    (notably `add_smul`: `(a + b) • P = a • P + b • P`), matching curve25519-dalek's
    `Scalar * RistrettoPoint`. -/
axiom instModulePoint : Module Scalar Point
attribute [instance] instModulePoint

/-- Pedersen base point `G` — `RISTRETTO_BASEPOINT_POINT`. -/
axiom G : Point
/-- Pedersen base point `H` — `hash_from_bytes::<Sha3_512>(G.compress())`. Independent
    generator; its discrete log w.r.t. `G` is unknown (the basis of binding, A1.2). -/
axiom H : Point

/-! ## Group order
`ell = 2 ^ 252 + 27742317777372353535851937790883648493`. -/

/-- The prime order `ℓ` of the Ristretto group / `Scalar` field. -/
def ell : Nat := 7237005577332262213973186563042994240857116359379907606001950938285454250989

instance : NeZero ell := ⟨by decide⟩

/-! ## Scalar encodings -/

/-- `Scalar::to_bytes` — canonical 32-byte little-endian encoding. Used by
`Transcript.appendScalar`. -/
axiom Scalar.toBytes : Scalar → Bytes

/-- The scalar's residue class, for stating reduction facts arithmetically. -/
axiom Scalar.toZMod : Scalar → ZMod ell

/-- `Scalar::from_bytes_mod_order_wide` — 64-byte wide reduction. -/
axiom Scalar.fromBytesModOrderWide : Bytes → Scalar

/-- A1.8: wide reduction is little-endian decode mod `ℓ`. -/
axiom Scalar.fromBytesModOrderWide_spec (bs : Bytes) (h : bs.length = 64) :
    Scalar.toZMod (Scalar.fromBytesModOrderWide bs) = (leToNat bs : ZMod ell)

/-! ## Compressed points and the identity guard -/

/-- `curve25519_dalek::ristretto::CompressedRistretto`. -/
axiom CompressedPoint : Type

/-- The wire bytes of a compressed point (32 bytes). -/
axiom CompressedPoint.toBytes : CompressedPoint → Bytes

/-- `CompressedRistretto::decompress`. Partial: not every 32-byte string is a point. -/
axiom CompressedPoint.decompress : CompressedPoint → Option Point

/-- `IsIdentity::is_identity`. `subtle::Choice` is modeled as `Bool`; no constant-time
    claim is made. -/
axiom CompressedPoint.isIdentity : CompressedPoint → Bool

/-- The guard is a BYTE comparison and never decompresses: curve25519-dalek's
    `IsIdentity` blanket impl is `ct_eq(&Default::default())`, and
    `CompressedRistretto::default()` is `[0u8; 32]`. -/
axiom isIdentity_spec (p : CompressedPoint) :
    CompressedPoint.isIdentity p = decide (CompressedPoint.toBytes p = List.replicate 32 0)

/-- Ristretto encoding canonicity. -/
axiom decompress_eq_zero (p : CompressedPoint) (P : Point)
    (h : CompressedPoint.decompress p = some P) :
    P = 0 ↔ CompressedPoint.toBytes p = List.replicate 32 0

end Curve

end CT
