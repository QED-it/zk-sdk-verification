-- Helpers shared by the differential tests' Lean halves (the `DiffTest` library).
import ZkSdk.Interface.Curve
import ZkSdk.Interface.Transcript
open ZkSdk ZkSdk.Curve ZkSdk.Transcript

/-- Bytes in hex, two digits each, as Rust's `{:02x}` prints them. -/
def hex (b : Bytes) : String :=
  -- 256 + x has 3 hex digits; drop the leading 1 to zero-pad
  String.ofList (b.flatMap fun x => (Nat.toDigits 16 (256 + x.toNat)).tail)

/-- Hex digits, two per byte, as `hex` prints them. -/
def unhex : List Char → Bytes
  | a :: b :: r =>
    let d (c : Char) := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
    (16 * d a + d b).toUInt8 :: unhex r
  | _ => []

/-- A scalar from its canonical 32 bytes (`Scalar::from_canonical_bytes`), `none` if they are not
    canonical. -/
def scalar (b : Bytes) : Option Scalar :=
  if leNat b < ell then some (leNat b : ZMod ell) else none

/-- `encode`'s ops as merlin's `debug-transcript` prints them, each PRF with the bytes merlin
    squeezed (`prfs`, in order; none prints `PRF:`). -/
def fmt (prfs : List Bytes) : List StrobeOp → List String
  | .metaAD d :: r => s!"meta-AD : {hex d}" :: fmt prfs r
  | .ad d :: r => s!"AD : {hex d}" :: fmt prfs r
  | .prf _ :: r => s!"PRF: {hex (prfs.headD [])}" :: fmt prfs.tail r
  | [] => []
