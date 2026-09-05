/-
`Spec/Curve.lean` - axiomatized curve-arithmetic interface.

The Ristretto arithmetic lives in `curve25519-dalek`.
We expose it here as a trusted interface; every theorem that rests
on it does so through this file.

Useful reference: https://www.ietf.org/archive/id/draft-irtf-cfrg-ristretto255-00.html
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace ZkSdk

abbrev Bytes := List UInt8

/-- Little-endian decoding, `b[0] + 256·b[1] + ...`. -/
def leNat (b : Bytes) : Nat := b.foldr (fun x acc => acc * 256 + x.toNat) 0

/-- A Rust `b"..."` byte-string literal. Every label and domain separator in the sdk is
    ASCII, so this is UTF-8 byte for byte, and it reduces (unlike `String.toUTF8`). -/
def ofString (s : String) : Bytes := s.toList.map fun c => UInt8.ofNat c.toNat

end ZkSdk

namespace ZkSdk.Curve

/-! ## 1. The scalar field -/

/-- ℓ = 2^252 + 27742317777372353535851937790883648493 -/
def ell : Nat := 7237005577332262213973186563042994240857116359379907606001950938285454250989

/-- Sanity check theorem: the decimal value of `ell` matches the spec.
See: https://www.ietf.org/archive/id/draft-irtf-cfrg-ristretto255-00.html#name-ristretto255 -/
theorem ell_eq_formula :
    ell = (2 : Nat)^252 + 27742317777372353535851937790883648493 := by
  norm_num [ell]

/-- Axiom needed to make `Scalar` a field -/
axiom ell_prime : Nat.Prime ell

instance : Fact (Nat.Prime ell) := ⟨ell_prime⟩

/-- `curve25519_dalek::scalar::Scalar`. -/
abbrev Scalar := ZMod ell

/-! ## 2. The group -/

/-- `curve25519_dalek::ristretto::RistrettoPoint` -/
axiom Point : Type

axiom instAddCommGroupPoint : AddCommGroup Point
attribute [instance] instAddCommGroupPoint

/-- Scalar multiplication `•` and its module laws (notably `add_smul`), matching dalek's
    `Scalar * RistrettoPoint`. -/
axiom instModulePoint : Module Scalar Point
attribute [instance] instModulePoint

/-- Needed by the extracted code, which compares points. Not a mathematical claim. -/
axiom instDecidableEqPoint : DecidableEq Point
attribute [instance] instDecidableEqPoint

/-- Pedersen base point `G` - `RISTRETTO_BASEPOINT_POINT`. -/
axiom G : Point

/-- Pedersen base point `H` - `hash_from_bytes::<Sha3_512>(G.compress())`. Its discrete log
    w.r.t. `G` is unknown; that is an `Assumption.lean` item, not an axiom here. -/
axiom H : Point

/-- Ristretto has prime order ℓ and `G` generates it: distinct scalars give distinct
    multiples of `G`. Without this, A1.2 (binding) cannot be stated. -/
axiom smulG_injective : Function.Injective (fun a : Scalar => a • G)

/-- Sanity check that the axioms above say something. -/
theorem G_ne_zero : G ≠ 0 := by
  intro h
  have h1 : (1 : Scalar) • G = (0 : Scalar) • G := by rw [one_smul, zero_smul, h]
  have h2 : (1 : Scalar) = 0 := smulG_injective h1
  exact one_ne_zero h2

/-! ## 3. The wire encoding

`CompressedRistretto` is a newtype over `[u8; 32]`. Modelling it as a struct (rather than an
opaque axiom) matches the extracted code, which `--include`s it as a transparent type. -/

/-- `curve25519_dalek::ristretto::CompressedRistretto`. -/
structure CompressedPoint where
  bytes : Bytes
deriving DecidableEq

/-- `CompressedRistretto::as_bytes`. -/
def cpBytes (c : CompressedPoint) : Bytes := c.bytes

/-- `RistrettoPoint::compress`. -/
axiom compress : Point → CompressedPoint

/-- `CompressedRistretto::decompress`. Partial: not every 32-byte string is a valid point. -/
axiom decompress : CompressedPoint → Option Point

/-- Compressing then decompressing gives the point back. -/
axiom decompress_compress (P : Point) : decompress (compress P) = some P

/-- Encodings are 32 bytes. -/
axiom length_compress (P : Point) : (compress P).bytes.length = 32

/-- Injectivity of the encoding (useful for transcripts) -/
theorem compress_injective : Function.Injective compress := by
  intro P Q h
  have hP := decompress_compress P
  rw [h, decompress_compress Q] at hP
  exact (Option.some.inj hP).symm

/-- `CompressedRistretto::default()` - 32 zero bytes. -/
def compressedZero : CompressedPoint := ⟨List.replicate 32 0⟩

/-- The identity compresses to all-zero bytes. -/
axiom compress_zero : compress 0 = compressedZero

/-- `IsIdentity::is_identity`. In dalek this is a byte comparison against
    `Default::default()`; it never decompresses. `abbrev` so the `if` in
    `Spec/Transcript.lean` finds the decidability instance on its own. -/
abbrev isIdentity (c : CompressedPoint) : Prop := c = compressedZero

/-- The guard fires exactly on the identity point. Proved from the two axioms above. -/
theorem isIdentity_compress (P : Point) : isIdentity (compress P) ↔ P = 0 := by
  rw [isIdentity, ← compress_zero]
  exact ⟨fun h => compress_injective h, fun h => by rw [h]⟩

/-! ## 4. Scalar encodings -/

/-- `Scalar::as_bytes` (32 bytes, canonical little-endian). -/
axiom scalarBytes : Scalar → Bytes

axiom scalarBytes_length (s : Scalar) : (scalarBytes s).length = 32

/-- The bytes encode the canonical representative of the scalar. -/
axiom scalarBytes_spec (s : Scalar) : leNat (scalarBytes s) = ZMod.val s

/-- The scalar's residue class. Now the identity function, kept for readability. -/
def toZMod (s : Scalar) : ZMod ell := s

/-- `Scalar::from_bytes_mod_order_wide` - defined, not assumed. -/
def ofBytesWide (b : Bytes) : Scalar := (leNat b : ZMod ell)

/-- A1.8: wide reduction is little-endian decode mod ℓ. Now a theorem, proved by unfolding.
    The length hypothesis is unused but documents dalek's domain (`[u8; 64]`). -/
theorem ofBytesWide_spec (b : Bytes) (_h : b.length = 64) :
    toZMod (ofBytesWide b) = (leNat b : ZMod ell) := rfl

/-- Distinct scalars have distinct canonical encodings (relevant for e.g. transcript). -/
theorem scalarBytes_injective : Function.Injective scalarBytes := by
  intro s t h
  have hv : ZMod.val s = ZMod.val t := by
    rw [← scalarBytes_spec, ← scalarBytes_spec, h]
  exact ZMod.val_injective ell hv

/-! ## 5. Multiscalar multiplication

The mathematics is defined, so downstream proofs see a plain sum. Only the claim that
dalek's Straus/Pippenger code agrees with that sum is axiomatized. -/

/-- `Σ aᵢ • Pᵢ`. -/
noncomputable def msm : List Scalar → List Point → Point
  | [],      _       => 0
  | _,       []      => 0
  | a :: ss, P :: ps => a • P + msm ss ps

/-- `RistrettoPoint::vartime_multiscalar_mul`. -/
axiom multiscalarMul : List Scalar → List Point → Point

/-- dalek panics on a length mismatch, so we leave its value unconstrained there. -/
axiom multiscalarMul_spec (ss : List Scalar) (ps : List Point)
    (h : ss.length = ps.length) : multiscalarMul ss ps = msm ss ps

end ZkSdk.Curve
