/-
`Bytes.lean` - byte strings and little-endian encodings. Shared vocabulary below
`Interface/` and `Spec/`; no axioms.
-/
namespace ZkSdk

abbrev Bytes := List UInt8

open Lean in
/-- A Rust `b"..."` literal, expanded to its bytes at elaboration. Non-ASCII is rejected, as
    in Rust. -/
macro:max "b!" s:str : term => do
  let str := s.getString
  unless str.all (fun c : Char => c.toNat < 128) do
    Macro.throwError s!"b!: non-ASCII in {repr str}"
  let bytes : Array Term := str.toList.toArray.map fun c => Syntax.mkNumLit (toString c.toNat)
  `(([$bytes,*] : ZkSdk.Bytes))

/-- Little-endian decoding, `b[0] + 256·b[1] + ...`. -/
def leNat : Bytes → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leNat bs

/-- Little-endian `len`-byte encoding of `n % 256^len`. -/
def leBytes : Nat → Nat → Bytes
  | _, 0 => []
  | n, len + 1 => UInt8.ofNat n :: leBytes (n / 256) len

/-- `u64::to_le_bytes`, the encoding merlin's `append_u64` absorbs. -/
def le8 (n : Nat) : Bytes := leBytes n 8

/-- merlin's `encode_usize_as_u32`: the 4-byte LE length it frames each message and challenge
    with. -/
def le32 (n : Nat) : Bytes := leBytes n 4

@[simp] theorem leBytes_length (n len : Nat) : (leBytes n len).length = len := by
  induction len generalizing n <;> simp [leBytes, *]

@[simp] theorem le8_length (n : Nat) : (le8 n).length = 8 := leBytes_length n 8

@[simp] theorem le32_length (n : Nat) : (le32 n).length = 4 := leBytes_length n 4

/-- Decoding inverts encoding modulo `256^len`. -/
theorem leNat_leBytes (n len : Nat) : leNat (leBytes n len) = n % 256 ^ len := by
  induction len generalizing n with
  | zero => simp [leBytes, leNat, Nat.mod_one]
  | succ k ih => simp [leBytes, leNat, ih, Nat.pow_succ', Nat.mod_mul]

/-- Decoding stays below `256^len`. -/
theorem leNat_lt {b : Bytes} {len : Nat} (h : b.length = len) : leNat b < 256 ^ len := by
  subst h
  induction b with
  | nil => simp [leNat]
  | cons x bs ih => have := x.toNat_lt; simp only [leNat, List.length_cons, Nat.pow_succ]; omega

/-- Encoding inverts decoding at the string's own length, so `leBytes · len` is onto the
    `len`-byte strings (`squeezeProbability_eq`, `Interface/Transcript.lean`). -/
theorem leBytes_leNat {b : Bytes} {len : Nat} (h : b.length = len) :
    leBytes (leNat b) len = b := by
  subst h
  induction b with
  | nil => rfl
  | cons x bs ih => simp [leBytes, leNat, Nat.add_mul_div_left, Nat.div_eq_of_lt x.toNat_lt, ih]

theorem leNat_le8 {n : Nat} (hn : n < 2 ^ 64) : leNat (le8 n) = n := by
  rw [le8, leNat_leBytes]; exact Nat.mod_eq_of_lt hn

/-- DS3, the arity half (`Spec/Transcript.lean`): `le8` is injective on `u64` values. -/
theorem le8_inj {n m : Nat} (hn : n < 2 ^ 64) (hm : m < 2 ^ 64) (h : le8 n = le8 m) : n = m := by
  rw [← leNat_le8 hn, ← leNat_le8 hm, h]

end ZkSdk
