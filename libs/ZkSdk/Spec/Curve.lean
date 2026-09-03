/-
`Spec/Curve.lean` - axiomatized curve-arithmetic interface (M0 Step 3, first cut).

The Ristretto group arithmetic lives in `curve25519-dalek` and is the code that cannot
go through Aeneas (unsafe, SIMD, constant-time bit-twiddling). Per the proposal it is
*axiomatized*, not verified from source: we expose it as a trusted interface and every
theorem that rests on it does so through this file. These `axiom`s are therefore
expected to appear in the `#print axioms` trust surface (Tier 2, trusted base).

The interface is stated with Mathlib's algebraic structures so downstream proofs get the
group/module laws (associativity, distributivity of scalar mul over addition, ...) for
free. Scope of this first cut: what the Pedersen commitment (A1.1) needs - a scalar
field, a point group, a scalar action, and the two Pedersen generators. Second cut adds
the byte-level surface A1.7 and A1.8 are stated over (compressed points, `as_bytes`, and
the 64-byte wide scalar reduction) - all of it curve25519-dalek code, so it belongs here
rather than in `Spec/Transcript.lean`.
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.ZMod.Basic

namespace ZkSdk

/-- A byte string. Pure data - no axiom attaches to it. -/
abbrev Bytes := List UInt8

/-- Little-endian decoding, `b[0] + 256·b[1] + ...`; the convention both dalek's
    `from_bytes_mod_order_wide` and the merlin wire format use. -/
def leNat (b : Bytes) : Nat := b.foldr (fun x acc => acc * 256 + x.toNat) 0

/-- A Rust `b"..."` byte-string literal. Every label and domain separator in the sdk is
    ASCII, so UTF-8 encoding reproduces the literal byte for byte. -/
def ofString (s : String) : Bytes := s.toUTF8.toList

end ZkSdk

namespace ZkSdk.Curve

/-- The Ristretto scalar field (`curve25519_dalek::scalar::Scalar`; order the prime `ℓ`). -/
axiom Scalar : Type

/-- The Ristretto prime-order group of points (`curve25519_dalek::ristretto::RistrettoPoint`). -/
axiom Point : Type

axiom instFieldScalar : Field Scalar
axiom instAddCommGroupPoint : AddCommGroup Point
/-- Scalar multiplication `·` of a group point by a field scalar, and its module laws
    (notably `add_smul`: `(a + b) • P = a • P + b • P`), matching curve25519-dalek's
    `Scalar * RistrettoPoint`. -/
axiom instModulePoint : @Module Scalar Point instFieldScalar.toCommRing.toSemiring
  instAddCommGroupPoint.toAddCommMonoid

attribute [instance] instFieldScalar instAddCommGroupPoint instModulePoint

/-- Pedersen base point `G` - `RISTRETTO_BASEPOINT_POINT`. -/
axiom G : Point
/-- Pedersen base point `H` - `hash_from_bytes::<Sha3_512>(G.compress())`. Independent
    generator; its discrete log w.r.t. `G` is unknown (the basis of binding, A1.2). -/
axiom H : Point

/-- Idealized discrete-log independence of the Pedersen generators: no nontrivial
    relation `a•G + b•H = 0`. Exhibiting such a relation *is* computing `log_G H`
    (`Pedersen.dlog_of_binding_break` makes that exact), so this is the discrete-log
    assumption between `G` and `H` - like `Transcript.challengeOf_injective`, an
    idealized assumption to be enumerated in `Assumption.lean`, not a differentially
    testable fact. A1.2 (binding) rests on it. -/
axiom G_H_independent : ∀ a b : Scalar, a • G + b • H = 0 → a = 0 ∧ b = 0

/-- Recorded so downstream files consume the assumption through named consequences. -/
theorem G_ne_zero : G ≠ 0 := fun h => one_ne_zero (G_H_independent 1 0 (by simp [h])).1

theorem H_ne_zero : H ≠ 0 := fun h => one_ne_zero (G_H_independent 0 1 (by simp [h])).2

/-! ### Byte-level surface

What the transcript statements need: points and scalars as they go on the wire, the
identity guard of A1.7, and the wide reduction of A1.8. Everything here is
`curve25519-dalek`, hence axiomatized and differentially tested, not proven. -/

/-- `curve25519_dalek::ristretto::CompressedRistretto` - the 32-byte wire encoding. -/
axiom CompressedPoint : Type

/-- `RistrettoPoint::compress`. -/
axiom compress : Point → CompressedPoint

/-- Ristretto encoding is canonical: distinct group elements have distinct encodings. What
    lets an identity check on the wire encoding stand for one on the point. -/
axiom compress_injective : Function.Injective compress

/-- `CompressedRistretto`'s `subtle::ConstantTimeEq`, which is what `is_identity` uses. -/
axiom instDecidableEqCompressedPoint : DecidableEq CompressedPoint
attribute [instance] instDecidableEqCompressedPoint

/-- `CompressedRistretto::as_bytes` (32 bytes). -/
axiom cpBytes : CompressedPoint → Bytes
/-- `Scalar::as_bytes` (32 bytes, canonical little-endian). -/
axiom scalarBytes : Scalar → Bytes

/-- `p.compress().to_bytes()` - the `to_bytes` of every point-carrying sdk type
    (`ElGamalPubkey`, `PedersenCommitment`, `DecryptHandle`), hence what the sigma verifiers
    absorb as context. -/
noncomputable def pointBytes (p : Point) : Bytes := cpBytes (compress p)

/-- `IsIdentity::is_identity`: a compressed point is the identity exactly when it is the
    encoding of `0`. The guard A1.7 says must fire before absorption. -/
def isIdentity (c : CompressedPoint) : Prop := c = compress 0

noncomputable instance (c : CompressedPoint) : Decidable (isIdentity c) := by
  unfold isIdentity; infer_instance

/-- The wire-level guard agrees with the group-level one. -/
theorem isIdentity_compress (p : Point) : isIdentity (compress p) ↔ p = 0 :=
  compress_injective.eq_iff

/-- The prime order `ℓ` of the Ristretto group, and the identification of `Scalar` with
    `ZMod ℓ` that lets A1.8 talk about reduction. -/
axiom ell : Nat
axiom ell_prime : Nat.Prime ell
axiom toZMod : Scalar ≃+* ZMod ell

/-- `Scalar::from_bytes_mod_order_wide`. -/
axiom ofBytesWide : Bytes → Scalar

/-- Its contract: the little-endian 512-bit value reduced mod `ℓ`. A1.8's bias bound is a
    counting argument on top of this, stated with the rest of the skeleton. -/
axiom ofBytesWide_spec (b : Bytes) (h : b.length = 64) :
    toZMod (ofBytesWide b) = (leNat b : ZMod ell)

end ZkSdk.Curve
