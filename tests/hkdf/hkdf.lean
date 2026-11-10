-- HKDF differential test, Lean half: `Kdf.hkdf` (`Interface/Kdf.lean`) on the sdk's
-- derivations, with a computable SHA-512 in place of the `sha512` axiom.
import ZkSdk.Spec.Derivation
set_option autoImplicit false
open ZkSdk ZkSdk.Kdf ZkSdk.Derivation

/-! SHA-512 (FIPS 180-4). A wrong hash cannot match the Rust's HKDF. -/
namespace SHA512

def H0 : Array UInt64 := #[
  0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

def K : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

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
