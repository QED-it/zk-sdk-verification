/-
`Interface/Kdf.lean` - HKDF-SHA512 interface, over an axiomatized SHA-512.

HKDF lives in the `hkdf` crate, HMAC in `hmac`, SHA-512 in `sha2`.
We expose them here as a trusted interface; every theorem that rests
on them does so through this file.
SHA-512 is the one axiom; HMAC and HKDF are definitions on it.
HMAC-SHA512 as a random oracle is a scope assumption, not modeled.

Useful references:
* SHA-512: https://csrc.nist.gov/pubs/fips/180-4/upd1/final
* HMAC: https://www.rfc-editor.org/rfc/rfc2104
* HKDF: https://www.rfc-editor.org/rfc/rfc5869
-/
import ZkSdk.Bytes
import Mathlib.Algebra.Order.Floor.Div

/- Everything downstream of the `sha512` axiom is noncomputable. -/
noncomputable section

namespace ZkSdk.Kdf

/-! ### SHA-512 -/

/-- SHA-512's block length: 128 bytes. -/
def sha512BlockLen : Nat := 128

/-- SHA-512's output length: 64 bytes. -/
def sha512OutLen : Nat := 64

/-- SHA-512: a `sha512OutLen`-byte digest. Only determinism and the output length are modeled;
    HMAC-SHA512 as a random oracle is a scope assumption, not a Lean axiom. -/
axiom sha512 : Bytes → {b : Bytes // b.length = sha512OutLen}

/-- A hash with SHA-512's output length. HMAC and HKDF below take one, `sha512` by default:
    the theorems are about `sha512`; a test can pass a computable SHA-512. -/
abbrev Hash := Bytes → {b : Bytes // b.length = sha512OutLen}

/-! ### HMAC-SHA512 (RFC 2104) -/

/-- HMAC's inner pad byte, repeated over the key's `sha512BlockLen` bytes. -/
def ipad : UInt8 := 0x36

/-- HMAC's outer pad byte, repeated over the key's `sha512BlockLen` bytes. -/
def opad : UInt8 := 0x5c

/-- The key HMAC uses for `HMAC(k, msg)`: `k`, hashed first if longer than `sha512BlockLen`
    bytes, then zero-padded to `sha512BlockLen` bytes. -/
def hmacKey (k : Bytes) (H : Hash := sha512) : Bytes :=
  (if k.length ≤ sha512BlockLen then k else (H k).1).rightpad sha512BlockLen 0

/-- `HMAC(k, msg) = H((K ⊕ opad) ‖ H((K ⊕ ipad) ‖ msg))`, with `K = hmacKey k`. -/
def hmac (k msg : Bytes) (H : Hash := sha512) : {b : Bytes // b.length = sha512OutLen} :=
  let key := hmacKey k H
  H (key.map (· ^^^ opad) ++ (H (key.map (· ^^^ ipad) ++ msg)).1)

/-! ### HKDF-SHA512 (RFC 5869) -/

/-- Extract: `PRK = HMAC(salt, ikm)`. -/
def extract (salt ikm : Bytes) (H : Hash := sha512) : {b : Bytes // b.length = sha512OutLen} :=
  hmac salt ikm H

/-- The message HMAC hashes for Expand's block `T(i)`: `T(i-1) ‖ info ‖ i`, with `i` one
    byte. -/
def expandBlockMsg (prev info : Bytes) (i : Nat) : Bytes := prev ++ info ++ [UInt8.ofNat i]

/-- Expand's block `T(i) = HMAC(PRK, T(i-1) ‖ info ‖ i)`, from `T(0) = []`: `expand` calls it
    for `i ≤ 255` only. -/
def expandBlock (prk info : Bytes) (i : Nat) (H : Hash := sha512) : Bytes :=
  match i with
  | 0 => []
  | i + 1 => (hmac prk (expandBlockMsg (expandBlock prk info i H) info (i + 1)) H).1

/-- Expand: `T(1) ‖ ... ‖ T(⌈len / sha512OutLen⌉)`, truncated to `len` bytes. `none` above
    255 blocks, `len > 255 * sha512OutLen`, where RFC 5869 fails. -/
def expand (prk info : Bytes) (len : Nat) (H : Hash := sha512) :
    Option {b : Bytes // b.length = len} :=
  if len ≤ 255 * sha512OutLen then
    some ⟨((List.range (len ⌈/⌉ sha512OutLen)).flatMap
        (fun i => expandBlock prk info (i + 1) H)).take len, by
      simp only [List.length_take, List.length_flatMap, expandBlock, (hmac _ _ _).2,
        List.map_const', List.length_range, List.sum_replicate_nat,
        Nat.ceilDiv_eq_add_pred_div, sha512OutLen]
      omega⟩
  else none

/-- HKDF-SHA512: Extract, then Expand. `none` when Expand fails. -/
def hkdf (salt ikm info : Bytes) (len : Nat) (H : Hash := sha512) :
    Option {b : Bytes // b.length = len} :=
  expand (extract salt ikm H).1 info len H

/-- HKDF does not fail within Expand's 255 blocks. -/
theorem hkdf_isSome (salt ikm info : Bytes) {len : Nat} (h : len ≤ 255 * sha512OutLen) :
    (hkdf salt ikm info len).isSome := by
  simp [hkdf, expand, h]

/-- `hkdf` depends on the salt only through its HMAC key `hmacKey`.
    Two salts with the same HMAC key (e.g. differing only by trailing zero bytes)
    therefore derive the same output for every `ikm`, `info` and `len`.
    Distinct HMAC keys are thus necessary for distinct versions to derive distinct
    keys; that they are also sufficient follows from HMAC-SHA512 as a random oracle, a
    scope assumption. -/
theorem hkdf_eq_of_hmacKey_eq {s₁ s₂ : Bytes} (h : hmacKey s₁ = hmacKey s₂)
    (ikm info : Bytes) (len : Nat) :
    hkdf s₁ ikm info len = hkdf s₂ ikm info len := by
  simp [hkdf, extract, hmac, h]

/-- Within one block, HKDF is one HMAC under the PRK: `T(1) = HMAC(PRK, info ‖ 0x01)`,
    truncated to `len` bytes. -/
theorem hkdf_eq_hmac (salt ikm info : Bytes) {len : Nat} (h : len ≤ sha512OutLen) :
    (hkdf salt ikm info len).map (·.1) =
      some ((hmac (extract salt ikm).1 (info ++ [1])).1.take len) := by
  unfold hkdf expand
  rw [ite_eq_left (by simp only [sha512OutLen] at *; omega)]
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · simp
  · have h1 : len ⌈/⌉ sha512OutLen = 1 := by
      simp only [Nat.ceilDiv_eq_add_pred_div, sha512OutLen] at *; omega
    simp [h1, expandBlock, expandBlockMsg]

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.Kdf.hkdf_isSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha512]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Kdf.hkdf_isSome

/--
info: 'ZkSdk.Kdf.hkdf_eq_of_hmacKey_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha512]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Kdf.hkdf_eq_of_hmacKey_eq

/--
info: 'ZkSdk.Kdf.hkdf_eq_hmac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 sha512]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Kdf.hkdf_eq_hmac

end ZkSdk.Kdf
