/-
`Bytes.lean` - byte strings and their little-endian encodings.

Shared vocabulary, no axioms. Below `Interface/`, so `Interface/Curve.lean` (scalar
encodings) and `Spec/Transcript.lean` (`append_u64`) share it without either owning it.
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic

namespace ZkSdk

abbrev Bytes := List UInt8

/-- Little-endian decoding, `b[0] + 256·b[1] + ...`. -/
def leNat (b : Bytes) : Nat := b.foldr (fun x acc => acc * 256 + x.toNat) 0

open Lean in
/-- A Rust `b"..."` byte-string literal, expanded to its bytes at elaboration. Non-ASCII is
    rejected, as in Rust. -/
macro:max "b!" s:str : term => do
  let str := s.getString
  unless str.all (fun c : Char => c.toNat < 128) do
    Macro.throwError s!"b!: non-ASCII in {repr str}"
  let bytes : Array Term := str.toList.toArray.map fun c => Syntax.mkNumLit (toString c.toNat)
  `(([$bytes,*] : ZkSdk.Bytes))

/-- Little-endian `len`-byte encoding; merlin's `u64::to_le_bytes` is `leBytes · 8`. -/
def leBytes (n len : Nat) : Bytes :=
  (List.range len).map fun i => UInt8.ofNat (n >>> (8 * i))

/-- Little-endian 8-byte encoding; merlin's `u64::to_le_bytes`. Low 64 bits of `n`. -/
def le8 (n : Nat) : Bytes := leBytes n 8

theorem leBytes_length (n len : Nat) : (leBytes n len).length = len := by
  simp [leBytes]

theorem le8_length (n : Nat) : (le8 n).length = 8 :=
  leBytes_length n 8

private theorem leBytes_cons (n k : Nat) :
    leBytes n (k + 1) = UInt8.ofNat n :: leBytes (n >>> 8) k := by
  simp only [leBytes, List.range_succ_eq_map, List.map_cons, List.map_map]
  refine congrArg (UInt8.ofNat n :: ·) (List.map_congr_left fun i _ => ?_)
  simp only [Function.comp]
  rw [Nat.mul_add_one, Nat.add_comm (8 * i), Nat.shiftRight_add]

private theorem leNat_cons (b : UInt8) (bs : Bytes) :
    leNat (b :: bs) = leNat bs * 256 + b.toNat := rfl

/-- `leBytes n len` is the unique `len`-byte LE encoding of `n` mod `256^len`. -/
theorem leNat_leBytes (n len : Nat) : leNat (leBytes n len) = n % 256 ^ len := by
  induction len generalizing n with
  | zero => simp [leBytes, leNat, Nat.mod_one]
  | succ k ih =>
    rw [leBytes_cons, leNat_cons, ih, UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]
    rw [show (2 ^ 8) = 256 from rfl]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ k), Nat.mod_mul, Nat.add_comm, Nat.mul_comm]

theorem le8_leNat {n : Nat} (hn : n < 2 ^ 64) : leNat (le8 n) = n := by
  rw [le8, leNat_leBytes]
  have : 256 ^ 8 = 2 ^ 64 := rfl
  rw [this, Nat.mod_eq_of_lt hn]

/-- DS3, the arity half (`Spec/Transcript.lean`): `le8` is injective on `u64` values. -/
theorem le8_inj {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64)
    (h : le8 n = le8 m) : n = m := by
  rw [← le8_leNat hn, ← le8_leNat hm, h]

end ZkSdk
