/-
`Spec/Curve.lean` - axiomatized curve-arithmetic interface.

The Ristretto arithmetic lives in `curve25519-dalek`.
We expose it here as a trusted interface; every theorem that rests
on it does so through this file.

Useful reference: https://www.ietf.org/archive/id/draft-irtf-cfrg-ristretto255-00.html
-/
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.ZMod.Basic
-- `ZMod.instField`; `ZMod.Basic` alone leaves `Scalar` a `CommRing`.
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum

namespace ZkSdk

abbrev Bytes := List UInt8

/-- Little-endian decoding, `b[0] + 256·b[1] + ...`. -/
def leNat (b : Bytes) : Nat := b.foldr (fun x acc => acc * 256 + x.toNat) 0

/-- A Rust `b"..."` byte-string literal - the UTF-8 encoding of `s`. This is core's model
    encoder rather than `String.toUTF8`, so it reduces and the byte-literal facts close by
    `decide`. Every label and domain separator in the sdk is ASCII, where this is the
    one-byte truncating map (`ofString_eq_map_of_ascii`). -/
def ofString (s : String) : Bytes := s.toList.flatMap String.utf8EncodeChar

/-- `ofString` is injective: UTF-8 encoding is. -/
theorem ofString_injective : Function.Injective ofString := by
  intro s t h
  have h' : s.toList.utf8Encode = t.toList.utf8Encode := congrArg List.toByteArray h
  rw [String.utf8Encode_toList, String.utf8Encode_toList] at h'
  exact String.toByteArray_inj.mp h'

private theorem flatMap_utf8EncodeChar_of_ascii (l : List Char) (h : ∀ c ∈ l, c.toNat < 128) :
    l.flatMap String.utf8EncodeChar = l.map fun c => UInt8.ofNat c.toNat := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    rw [List.flatMap_cons, List.map_cons, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    have hc : c.toNat < 128 := h c (by simp)
    show String.utf8EncodeChar c ++ _ = _
    unfold String.utf8EncodeChar
    rw [if_pos (by change c.toNat ≤ 0x7f; omega)]
    rfl

/-- On ASCII strings - every sdk label and domain separator - UTF-8 is the truncating map
    one byte per char. This is the form the differential harness compares against. -/
theorem ofString_eq_map_of_ascii {s : String} (h : ∀ c ∈ s.toList, c.toNat < 128) :
    ofString s = s.toList.map fun c => UInt8.ofNat c.toNat :=
  flatMap_utf8EncodeChar_of_ascii s.toList h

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

/-- Axiom needed to make `Scalar` a field.
    Note: We can remove this axiom (overkill but doable) with a primality certificate
    (e.g. Pratt/Pocklington) to discharge this as a theorem.
-/
axiom ell_prime : Nat.Prime ell

instance : Fact (Nat.Prime ell) := ⟨ell_prime⟩

instance : NeZero ell := ⟨ell_prime.ne_zero⟩

/-- `curve25519_dalek::scalar::Scalar`. -/
abbrev Scalar := ZMod ell

/-! ## 2. The group -/

/-- `curve25519_dalek::ristretto::RistrettoPoint` -/
axiom Point : Type

axiom instAddCommGroupPoint : AddCommGroup Point
attribute [instance] instAddCommGroupPoint

/-- Scalar multiplication `•` and its module laws (notably `add_smul`), matching dalek's
    `Scalar * RistrettoPoint` -/
axiom instModulePoint : Module Scalar Point
attribute [instance] instModulePoint

/-- Needed by the extracted code, which compares points. -/
noncomputable instance instDecidableEqPoint : DecidableEq Point :=
  fun a b => Classical.propDecidable (a = b)

/-- Pedersen base point `G` - `RISTRETTO_BASEPOINT_POINT`. -/
axiom G : Point

/-- Pedersen base point `H` - `hash_from_bytes::<Sha3_512>(G.compress())`. Its discrete log
    w.r.t. `G` is unknown; that is an `Assumption.lean` item, not an axiom here. -/
axiom H : Point

/-- `G` has order ℓ: distinct scalars give distinct multiples. Not surjectivity - a point
    need not be a multiple of `G`. Without this, A1.2 (binding) cannot be stated. -/
axiom smulG_injective : Function.Injective (fun a : Scalar => a • G)

/-- `H` is not the identity. Checkable by evaluating the generator, so this is a fact
    about a constant rather than an assumption - the *hardness* of `H`'s discrete log
    stays in `Assumption.lean`. Without it A1.2's binding statement has a degenerate
    case. -/
axiom H_ne_zero : H ≠ 0

/-- Discrete-log independence of `G` and `H`: no nontrivial `a•G + b•H = 0`. Exhibiting one
    computes `log_G H` (`Pedersen.dlog_of_binding_break`), so this is an idealized
    assumption for `Assumption.lean`, not a testable fact. A1.2 (binding) rests on it.
    Implies the two axioms above, which stay separate as facts about the constants. -/
axiom G_H_independent : ∀ a b : Scalar, a • G + b • H = 0 → a = 0 ∧ b = 0

/-- Sanity check that the axioms above say something. -/
theorem G_ne_zero : G ≠ 0 := by
  intro h
  have h1 : (1 : Scalar) • G = (0 : Scalar) • G := by rw [one_smul, zero_smul, h]
  have h2 : (1 : Scalar) = 0 := smulG_injective h1
  exact one_ne_zero h2

/-- `IsIdentity::is_identity` for `RistrettoPoint`, as opposed to the byte comparison on
    `CompressedPoint` below. Every sigma `verify` ends by checking this on an
    uncompressed point, so it is the acceptance predicate the A2 statements are phrased
    with. No axiom: definitionally `P = 0`, named so the code/spec bridge has something
    to point at. -/
abbrev IsIdentityPoint (P : Point) : Prop := P = 0

/-! ## 3. The wire encoding

`CompressedRistretto` is a newtype over `[u8; 32]`. -/

/-- `curve25519_dalek::ristretto::CompressedRistretto`. The length is a field because in
    Rust it is a type-level fact (a `[u8; 32]`), not something a verifier checks. -/
structure CompressedPoint where
  bytes : Bytes
  length_eq : bytes.length = 32
deriving DecidableEq

/-- Two encodings agreeing on their bytes are equal; the length proof is irrelevant. -/
@[ext] theorem CompressedPoint.ext {c d : CompressedPoint} (h : c.bytes = d.bytes) :
    c = d := by
  cases c; cases d; subst h; rfl

/-- `CompressedRistretto::as_bytes`. -/
def cpBytes (c : CompressedPoint) : Bytes := c.bytes

/-- `RistrettoPoint::compress`. -/
axiom compress : Point → CompressedPoint

/-- `CompressedRistretto::decompress`. Partial: not every 32-byte string is a valid point. -/
axiom decompress : CompressedPoint → Option Point

/-- Compressing then decompressing gives the point back. This is testable. -/
axiom decompress_compress (P : Point) : decompress (compress P) = some P

/-- Injectivity of the encoding (useful for transcripts) -/
theorem compress_injective : Function.Injective compress := by
  intro P Q h
  have hP := decompress_compress P
  rw [h, decompress_compress Q] at hP
  exact (Option.some.inj hP).symm

/-- Decompression is canonical: the converse of `decompress_compress`. dalek rejects
    non-canonical encodings, so this is faithful.

    This is what lets any theorem reason about bytes *received off the wire* rather than
    bytes the verifier compressed itself. A1.7 needs it and so does the A2.4-A2.6
    obligation that the challenge is bound to the ciphertext the verifier was given. -/
axiom compress_decompress {c : CompressedPoint} {P : Point} :
    decompress c = some P → compress P = c

theorem decompress_injective {c d : CompressedPoint} {P : Point}
    (hc : decompress c = some P) (hd : decompress d = some P) : c = d := by
  rw [← compress_decompress hc, ← compress_decompress hd]

/-- `CompressedRistretto::default()` - 32 zero bytes. -/
def compressedZero : CompressedPoint := ⟨List.replicate 32 0, by simp⟩

/-- The identity compresses to all-zero bytes -/
axiom compress_zero : compress 0 = compressedZero

/-- `IsIdentity::is_identity`. In dalek this is a byte comparison against
    `Default::default()`; it never decompresses. `abbrev` so the `if` in
    `Spec/Transcript.lean` finds the decidability instance on its own. -/
abbrev isIdentity (c : CompressedPoint) : Prop := c = compressedZero

/-- The guard fires exactly on the identity point. Proved from the two axioms above. -/
theorem isIdentity_compress (P : Point) : isIdentity (compress P) ↔ P = 0 := by
  rw [isIdentity, ← compress_zero]
  exact ⟨fun h => compress_injective h, fun h => by rw [h]⟩

/-- A1.7 over wire bytes: passing the guard means the decompressed point is not the
    identity. This, not `isIdentity_compress`, is the form A1.7 needs, since the
    verifier's input never came from `compress`. -/
theorem ne_zero_of_not_isIdentity {c : CompressedPoint} {P : Point}
    (hc : decompress c = some P) (hguard : ¬ isIdentity c) : P ≠ 0 := by
  intro hP
  apply hguard
  show c = compressedZero
  rw [← compress_decompress hc, hP, compress_zero]

/-- `CompressedRistretto::from_slice` - errors on a length other than 32. Needed by every
    proof deserialisation. -/
axiom cpFromSlice : Bytes → Option CompressedPoint

axiom cpFromSlice_spec (b : Bytes) (c : CompressedPoint) :
    cpFromSlice b = some c ↔ c.bytes = b

/-- The rejection half, now a theorem: no `CompressedPoint` holds a slice of the wrong
    length, so `from_slice` cannot return one. -/
theorem cpFromSlice_eq_none {b : Bytes} (h : b.length ≠ 32) : cpFromSlice b = none := by
  cases hc : cpFromSlice b with
  | none => rfl
  | some c =>
    have hb : c.bytes = b := (cpFromSlice_spec b c).mp hc
    exact absurd (by rw [← hb]; exact c.length_eq) h

/-- `p.compress().to_bytes()` - the `to_bytes` of every point-carrying sdk type
    (`ElGamalPubkey`, `PedersenCommitment`, `DecryptHandle`), hence what the sigma
    verifiers absorb as context. -/
noncomputable def pointBytes (p : Point) : Bytes := cpBytes (compress p)

/-! ## 4. Scalar encodings -/

/-- `Scalar::as_bytes` (32 bytes, canonical little-endian).
    Note: removable, with the two specs below - now that `Scalar` is concretely
    `ZMod ell`, this can be defined as `leBytes (ZMod.val s) 32`, once `leBytes` moves
    here from `Spec/Transcript.lean`. -/
axiom scalarBytes : Scalar → Bytes

axiom scalarBytes_length (s : Scalar) : (scalarBytes s).length = 32

/-- The bytes encode the canonical representative of the scalar. -/
axiom scalarBytes_spec (s : Scalar) : leNat (scalarBytes s) = ZMod.val s

/-- `Scalar::from_canonical_bytes`. The `iff` gives both directions at once: round-trip,
    and rejection of any non-canonical (≥ ℓ) encoding. That rejection is what makes
    byte-level transcript absorption determine the scalar, so it is load-bearing for the
    A2 binding obligations rather than a mere sanity property. -/
axiom scalarFromCanonicalBytes : Bytes → Option Scalar

axiom scalarFromCanonicalBytes_spec (b : Bytes) (s : Scalar) :
    scalarFromCanonicalBytes b = some s ↔ (b.length = 32 ∧ scalarBytes s = b)

/-- Distinct scalars have distinct canonical encodings (relevant for e.g. transcript). -/
theorem scalarBytes_injective : Function.Injective scalarBytes := by
  intro s t h
  have hv : ZMod.val s = ZMod.val t := by
    rw [← scalarBytes_spec, ← scalarBytes_spec, h]
  exact ZMod.val_injective ell hv

/-- `Scalar::from(u64)` and friends. No axiom needed: it is the `Nat` cast. -/
def ofNat (n : Nat) : Scalar := (n : ZMod ell)

/-- Every u128 is below ℓ, so the cast loses nothing. Pure arithmetic. -/
theorem two_pow_128_lt_ell : (2 : Nat) ^ 128 < ell := by norm_num [ell]

/-- Relevant for statements relating a scalar equality back to the integer amount
    it came from. -/
theorem ofNat_inj {n m : Nat} (hn : n < 2 ^ 128) (hm : m < 2 ^ 128)
    (h : ofNat n = ofNat m) : n = m := by
  have hn' : n < ell := lt_trans hn two_pow_128_lt_ell
  have hm' : m < ell := lt_trans hm two_pow_128_lt_ell
  have hv := congrArg ZMod.val h
  rwa [ofNat, ofNat, ZMod.val_natCast_of_lt hn', ZMod.val_natCast_of_lt hm'] at hv

/-! ### A1.8 - the wide reduction -/

/-- `Scalar::from_bytes_mod_order_wide` - the mathematics, defined not assumed. -/
def ofBytesWide (b : Bytes) : Scalar := (leNat b : ZMod ell)

/-- dalek's `from_bytes_mod_order_wide` computes the wide reduction. -/
axiom fromBytesModOrderWide : Bytes → Scalar

axiom fromBytesModOrderWide_spec (b : Bytes) (h : b.length = 64) :
    fromBytesModOrderWide b = ofBytesWide b

/-! ## 5. Multiscalar multiplication

The mathematics is defined, so downstream proofs see a plain sum. Only the claim that
dalek's Straus/Pippenger code agrees with that sum is axiomatized.

`zipWith` truncates on a length mismatch; dalek panics there, so every spec
axiom below carries a length hypothesis regardless and no theorem should quantify over
mismatched lists. -/

/-- `Σ aᵢ • Pᵢ`. -/
noncomputable def msm (ss : List Scalar) (ps : List Point) : Point :=
  (ss.zipWith (fun a P => a • P) ps).sum

/-- `RistrettoPoint::vartime_multiscalar_mul`. -/
axiom multiscalarMul : List Scalar → List Point → Point

/-- dalek panics on a length mismatch, so we leave its value unconstrained there. -/
axiom multiscalarMul_spec (ss : List Scalar) (ps : List Point)
    (h : ss.length = ps.length) : multiscalarMul ss ps = msm ss ps

/-- `MultiscalarMul::multiscalar_mul`, the constant-time sibling. Same mathematics, a
    different dalek function, so it needs its own binding. -/
axiom multiscalarMulCt : List Scalar → List Point → Point

axiom multiscalarMulCt_spec (ss : List Scalar) (ps : List Point)
    (h : ss.length = ps.length) : multiscalarMulCt ss ps = msm ss ps

/-- `VartimeMultiscalarMul::optional_multiscalar_mul` - the form the sigma verifiers
    call, since their point arguments arrive as `decompress` results. `none` if any
    decompression failed. -/
axiom optionalMultiscalarMul : List Scalar → List (Option Point) → Option Point

axiom optionalMultiscalarMul_some (ss : List Scalar) (ps : List Point)
    (h : ss.length = ps.length) :
    optionalMultiscalarMul ss (ps.map some) = some (msm ss ps)

/-- Carries the same length hypothesis as its siblings: the mismatched case panics in
    dalek, so nothing here should constrain it. -/
axiom optionalMultiscalarMul_none (ss : List Scalar) (ps : List (Option Point))
    (h : ss.length = ps.length) : none ∈ ps → optionalMultiscalarMul ss ps = none

end ZkSdk.Curve
