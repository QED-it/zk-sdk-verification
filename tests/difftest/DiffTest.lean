-- Helpers shared by the differential tests' Lean halves (the `DiffTest` library).
import ZkSdk.Bytes

/-- Bytes in hex, two digits each, as Rust's `{:02x}` prints them. -/
def hex (b : ZkSdk.Bytes) : String :=
  -- 256 + x has 3 hex digits; drop the leading 1 to zero-pad
  String.ofList (b.flatMap fun x => (Nat.toDigits 16 (256 + x.toNat)).tail)
