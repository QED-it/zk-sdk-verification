-- HKDF differential test, Lean half: `Kdf.hkdf` (`Interface/Kdf.lean`) on the sdk's
-- derivations, with a computable SHA-512 in place of the `sha512` axiom.
import ZkSdk.Spec.Derivation
set_option autoImplicit false
open ZkSdk ZkSdk.Kdf ZkSdk.Derivation

/-! SHA-512 (FIPS 180-4). A wrong hash cannot match the Rust's HKDF. -/
namespace SHA512

/-- The first 80 primes, `2` to `409`, by trial division. -/
def primes : List Nat :=
  (List.range' 2 408).filter fun p => (List.range' 2 (p - 2)).all (p % · != 0)

/-- `⌊n^(1/k)⌋`, by bisection on `[lo, hi)`. -/
def root (k n : Nat) : Nat := go n 0 (n + 1) where
  go : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel + 1, lo, hi => if hi - lo ≤ 1 then lo else
      let m := (lo + hi) / 2
      if m ^ k ≤ n then go fuel m hi else go fuel lo m

/-- The initial state (5.3.5): the first 64 fractional bits of the first 8 primes' square roots.
    `toUInt64` drops the integer part. -/
def H0 : Array UInt64 := (primes.take 8).toArray.map fun p => (root 2 (p <<< 128)).toUInt64

/-- The round constants (4.2.3): the first 64 fractional bits of the 80 primes' cube roots. -/
def K : Array UInt64 := primes.toArray.map fun p => (root 3 (p <<< 192)).toUInt64

def rotr (x n : UInt64) : UInt64 := x >>> n ||| x <<< (64 - n)

/-- The state `s` after the 128-byte block at `m[i]`. -/
def compress (m : Array UInt8) (s : Array UInt64) (i : Nat) : Array UInt64 := Id.run do
  let mut w : Array UInt64 := #[]
  for t in List.range 16 do
    w := w.push <| (List.range 8).foldl (fun x j => x <<< 8 ||| m[i + 8 * t + j]!.toUInt64) 0
  for t in List.range' 16 64 do
    let (a, b) := (w[t - 15]!, w[t - 2]!)
    w := w.push (w[t - 16]! + (rotr a 1 ^^^ rotr a 8 ^^^ a >>> 7) + w[t - 7]! +
      (rotr b 19 ^^^ rotr b 61 ^^^ b >>> 6))
  let mut v := s
  for (k, x) in K.zip w do
    let (a, b, c, d, e, f, g, h) := (v[0]!, v[1]!, v[2]!, v[3]!, v[4]!, v[5]!, v[6]!, v[7]!)
    let t1 := h + (rotr e 14 ^^^ rotr e 18 ^^^ rotr e 41) + (e &&& f ^^^ ~~~e &&& g) + k + x
    let t2 := (rotr a 28 ^^^ rotr a 34 ^^^ rotr a 39) + (a &&& b ^^^ a &&& c ^^^ b &&& c)
    v := #[t1 + t2, a, b, c, d + t1, e, f, g]
  return (s.zip v).map fun (x, y) => x + y

/-- SHA-512: pad to 128-byte blocks (`0x80`, zeros, the bit length on 16 bytes), compress each,
    and output the state's words big-endian. -/
def hash : Hash := fun msg =>
  let n := msg.length
  let m := (msg ++ (0x80 : UInt8) :: List.replicate ((239 - n % 128) % 128) 0 ++
    (List.range 16).reverse.map fun i => ((8 * n) >>> (8 * i)).toUInt8).toArray
  let s := (List.range (m.size / 128)).foldl (fun s i => compress m s (128 * i)) H0
  ⟨List.ofFn fun (k : Fin 64) => (s[k.val / 8]! >>> (56 - 8 * (k.val % 8)).toUInt64).toUInt8,
    by simp [sha512OutLen]⟩

end SHA512

def hex (b : Bytes) : String :=
  -- 256 + x has 3 hex digits; drop the leading 1 to zero-pad
  String.ofList (b.flatMap fun x => (Nat.toDigits 16 (256 + x.toNat)).tail)

/-- The ikms to test, each with a name to print. -/
def ikms : List (String × Bytes) :=
  -- `iota n` is `0x00, 0x01, ...` (mod 256) on `n` bytes.
  let iota n := (List.range n).map (·.toUInt8)
  -- `test_derive_confidential_keys_from_ikm_known_vector`: a 64-byte signature of 0x42.
  [("0x42*64", .replicate 64 0x42)] ++
  -- Bounds (`MINIMUM_IKM_LEN`, `MAXIMUM_IKM_LEN`), and 64: a signature or a BIP39 seed.
  [32, 64, 65535].map (fun n => (s!"iota {n}", iota n))

#eval show IO Unit from do
  for (name, ikm) in ikms do
    -- The sdk's two derivations under `HKDF_SALT`: the AE key and the wide ElGamal secret.
    -- Then Expand over 2 and 16 blocks, and past its 255-block bound (`none`).
    for (info, len) in [(aeInfo, aeKeyLen), (elgamalInfo, Curve.wideLen),
        (aeInfo, 65), (aeInfo, 1000), (aeInfo, 255 * 64 + 1)] do
      let out := match hkdf saltV1 ikm info len SHA512.hash with
        | some o => hex o.1
        | none => "none"
      IO.println s!"ikm={name} info={hex info} len={len}: {out}"
