-- Curve differential test, Lean half: the scalar bindings of `Model/CommonFunsExternal.lean`
-- (dalek's `Scalar`, as `Interface/Curve.lean`'s `ZMod ell`) and `ct_gt` on edge inputs, the
-- computable `CompressedRistretto` bindings and the `Sigma` fill's `conditional_select_ristretto`,
-- and one line per point binding, axiom and RFC 9496 vector set, which the Rust half checks.
import ZkSdk.Model.Sigma.FunsExternal
import DiffTest
set_option autoImplicit false
open Aeneas Aeneas.Std ZkSdk ZkSdk.Curve ZkSdk.Model

/-- `f` of an `ok` result, or `fail`. -/
def pr {α : Type} (f : α → String) (r : Result α) : String :=
  match r.match with
  | .ok a => f a
  | _ => "fail"

/-- A byte array in hex. -/
def prArray : Result (Array U8 32#usize) → String := pr fun a => hex (bytesOf a.val)

/-- A scalar as `to_bytes` prints it. -/
def prScalar (r : Result Curve.Scalar) : String :=
  prArray (r >>= curve25519_dalek.scalar.Scalar.to_bytes)

/-! ## Scalars -/

/-- Edge scalars: 0, 1, `ℓ - 1`, and powers of 2 below `ℓ`. -/
def scalars : List Curve.Scalar := [0, 1, ofNat (ell - 1), ofNat (2 ^ 128), ofNat (2 ^ 252)]

/-- Pairs that wrap around `ℓ`: `(ℓ - 1) + 1`, `0 - 1`, `(ℓ - 1)²`, and a large product. The
    arithmetic bindings are `ZMod ell`'s, so a few pairs check dalek reduces mod `ℓ`. -/
def pairs : List (Curve.Scalar × Curve.Scalar) :=
  [(ofNat (ell - 1), 1), (0, 1), (ofNat (ell - 1), ofNat (ell - 1)),
    (ofNat (2 ^ 128), ofNat (2 ^ 252))]

/-- `batch_invert`'s return value, then the scalars it leaves. -/
def prBatchInvert (l : List Curve.Scalar) (h : l.length ≤ Usize.max) : String :=
  pr (fun (p, s) => " ".intercalate ((p :: s.val).map fun x => prScalar (.ok x)))
    (curve25519_dalek.scalar.Scalar.batch_invert (Slice.from l h))

#eval show IO Unit from do
  -- `ZERO`, `ONE`, `default`
  IO.println s!"ZERO: {prScalar curve25519_dalek.scalar.Scalar.ZERO}"
  IO.println s!"ONE: {prScalar curve25519_dalek.scalar.Scalar.ONE}"
  IO.println s!"default: {prScalar curve25519_dalek.scalar.Scalar.Insts.CoreDefaultDefault.default}"
  -- `zeroize`, `clone`, `invert`, `neg`, `as_bytes` (`to_bytes` prints every scalar)
  for x in scalars do
    let zeroize := curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize x
    IO.println s!"zeroize {prScalar (.ok x)}: {prScalar zeroize}"
    let clone := curve25519_dalek.scalar.Scalar.Insts.CoreCloneClone.clone x
    IO.println s!"clone {prScalar (.ok x)}: {prScalar clone}"
    IO.println s!"invert {prScalar (.ok x)}: {prScalar (curve25519_dalek.scalar.Scalar.invert x)}"
    -- `-` has two bindings: `-&x` and `-x`.
    let neg := Shared0Scalar.Insts.CoreOpsArithNegScalar.neg x
    IO.println s!"neg_ref {prScalar (.ok x)}: {prScalar neg}"
    let neg := curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithNegScalar.neg x
    IO.println s!"neg_val {prScalar (.ok x)}: {prScalar neg}"
    let as_bytes := curve25519_dalek.scalar.Scalar.as_bytes x
    IO.println s!"as_bytes {prScalar (.ok x)}: {prArray as_bytes}"
  -- `add`, `sub`, `mul`, `eq`, `ct_eq`
  for (x, y) in pairs do
    let xy := s!"{prScalar (.ok x)} {prScalar (.ok y)}"
    -- `+` has three bindings: `&x + &y`, `x + y` and `x + &y`.
    let add := Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add x y
    IO.println s!"add_ref_ref {xy}: {prScalar add}"
    let add := curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddScalarScalar.add x y
    IO.println s!"add_val_val {xy}: {prScalar add}"
    let add := curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithAddSharedBScalarScalar.add x y
    IO.println s!"add_val_ref {xy}: {prScalar add}"
    -- `-` has four bindings: `&x - &y`, `x - y`, `&x - y` and `x -= y`.
    let sub := Shared0Scalar.Insts.CoreOpsArithSubSharedAScalarScalar.sub x y
    IO.println s!"sub_ref_ref {xy}: {prScalar sub}"
    let sub := curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithSubScalarScalar.sub x y
    IO.println s!"sub_val_val {xy}: {prScalar sub}"
    let sub := SharedAScalar.Insts.CoreOpsArithSubScalarScalar.sub x y
    IO.println s!"sub_ref_val {xy}: {prScalar sub}"
    let sub := curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithSubAssignScalar.sub_assign x y
    IO.println s!"sub_assign {xy}: {prScalar sub}"
    -- `*` has six bindings: `x * &y`, `&x * &y`, `&x * y`, `x * y`, `x *= &y` and `x *= y`.
    let mul := curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBScalarScalar.mul x y
    IO.println s!"mul_val_ref {xy}: {prScalar mul}"
    let mul := Shared0Scalar.Insts.CoreOpsArithMulSharedAScalarScalar.mul x y
    IO.println s!"mul_ref_ref {xy}: {prScalar mul}"
    let mul := SharedAScalar.Insts.CoreOpsArithMulScalarScalar.mul x y
    IO.println s!"mul_ref_val {xy}: {prScalar mul}"
    let mul := curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulScalarScalar.mul x y
    IO.println s!"mul_val_val {xy}: {prScalar mul}"
    let mul :=
      curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulAssignSharedAScalar.mul_assign x y
    IO.println s!"mul_assign_ref {xy}: {prScalar mul}"
    let mul := curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulAssignScalar.mul_assign x y
    IO.println s!"mul_assign_val {xy}: {prScalar mul}"
    let eq := curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq x y
    IO.println s!"eq {xy}: {pr toString eq}"
    let ct_eq := curve25519_dalek.scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq x y
    IO.println s!"ct_eq {xy}: {pr toString ct_eq}"
    for c in [false, true] do
      let sel :=
        curve25519_dalek.scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select x y c
      IO.println s!"conditional_select {xy} {c}: {prScalar sel}"
  -- `sum`
  let sum := curve25519_dalek.scalar.Scalar.Insts.CoreIterTraitsAccumSum.sum
    (core.borrow.Borrow.Blanket Curve.Scalar) (listIntoIterator Curve.Scalar).iteratorInst scalars
  IO.println s!"sum: {prScalar sum}"
  -- `batch_invert`: on nonzero scalars, then with a zero among them
  IO.println s!"batch_invert: {prBatchInvert scalars.tail (by simp [scalars]; scalar_tac)}"
  IO.println s!"batch_invert: {prBatchInvert scalars (by simp [scalars]; scalar_tac)}"
  -- `From<u64>`
  for n in [0#u64, 1#u64, core.num.U64.MAX] do
    let out := prScalar (curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from n)
    IO.println s!"from_u64 {n.val}: {out}"
  -- `u64`'s `ct_gt`: less, greater, equal, and differing only in the low bit
  let max1 := 18446744073709551614#u64
  for (x, y) in [(0#u64, 1#u64), (1#u64, 0#u64), (1#u64, 1#u64), (core.num.U64.MAX, max1),
      (max1, core.num.U64.MAX)] do
    let ct_gt := U64.Insts.SubtleConstantTimeGreater.ct_gt x y
    IO.println s!"ct_gt {x.val} {y.val}: {pr toString ct_gt}"
  -- `from_canonical_bytes`
  for n in [0, 1, ell - 1, ell, ell + 1, 2 ^ 255, 2 ^ 256 - 1] do
    let b := arrayOf (leBytes n 32) (by simp)
    let out := match (curve25519_dalek.scalar.Scalar.from_canonical_bytes b).match with
      | .ok (some s) => prScalar (.ok s)
      | .ok none => "none"
      | _ => "fail"
    IO.println s!"from_canonical_bytes {hex (leBytes n 32)}: {out}"
  -- `from_bytes_mod_order_wide`
  for n in [0, ell, 2 ^ 256, 2 ^ 512 - 1] do
    let b := arrayOf (leBytes n 64) (by simp)
    let out := prScalar (curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide b)
    IO.println s!"from_bytes_mod_order_wide {hex (leBytes n 64)}: {out}"

/-! ## Points -/

/-- Compressed points: the identity's encoding, 1, and all-ones (not a valid point). The bindings
    below only handle bytes, so validity does not matter. -/
def compressedPoints : List CompressedPoint :=
  [compressedZero, ⟨leBytes 1 32, by simp⟩, ⟨leBytes (2 ^ 256 - 1) 32, by simp⟩]

#eval show IO Unit from do
  -- `CompressedRistretto::identity`
  let identity :=
    curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity
  IO.println s!"compressed_identity: {pr (hex ·.bytes) identity}"
  -- `CompressedRistretto::ct_eq`
  for c in compressedPoints do
    for d in compressedPoints do
      let ct_eq :=
        curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq c d
      IO.println s!"compressed_ct_eq {hex c.bytes} {hex d.bytes}: {pr toString ct_eq}"
  -- `CompressedRistretto::{clone, to_bytes, as_bytes}`
  for c in compressedPoints do
    let clone := curve25519_dalek.ristretto.CompressedRistretto.Insts.CoreCloneClone.clone c
    IO.println s!"compressed_clone {hex c.bytes}: {pr (hex ·.bytes) clone}"
    let to_bytes := curve25519_dalek.ristretto.CompressedRistretto.to_bytes c
    IO.println s!"compressed_to_bytes {hex c.bytes}: {prArray to_bytes}"
    let as_bytes := curve25519_dalek.ristretto.CompressedRistretto.as_bytes c
    IO.println s!"compressed_as_bytes {hex c.bytes}: {prArray as_bytes}"
  -- `percentage_with_cap.rs`'s `conditional_select_ristretto`
  for c in compressedPoints do
    for d in compressedPoints do
      for b in [false, true] do
        let sel := solana_zk_sdk.sigma_proofs.percentage_with_cap.conditional_select_ristretto c d b
        let cd := s!"{hex c.bytes} {hex d.bytes}"
        IO.println s!"conditional_select_ristretto {cd} {b}: {pr (hex ·.bytes) sel}"
  -- The point bindings Lean cannot evaluate, with the per-target `is_identity` and
  -- `vartime_multiscalar_mul` fills.
  for n in ["point_default", "point_identity", "point_zeroize", "point_clone", "point_eq",
      "point_ct_eq", "is_identity", "multiscalar_mul", "optional_multiscalar_mul",
      "vartime_multiscalar_mul"] do
    IO.println s!"{n}: true"

-- The point axioms of `Interface/Curve.lean`: its Prop and instance axioms, read from the module so
-- a new one fails the diff until the Rust half checks it. `ell_prime` is mathematics, not dalek.
open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let some m := env.getModuleIdx? `ZkSdk.Interface.Curve | throwError "no Interface/Curve.lean"
  let mut axioms := #[]
  for n in env.header.moduleData[m.toNat]!.constNames do
    let some (.axiomInfo a) := env.find? n | continue
    if n != ``ell_prime && ((← isProp a.type) || (← isInstance n)) then
      let some r ← findDeclarationRanges? n | throwError "no source range for {n}"
      axioms := axioms.push (r.range.pos.line, n)
  -- In source order (`constNames` is in hash order). Lean cannot evaluate them; the Rust half
  -- checks each one on dalek and prints the same line.
  for (_, n) in axioms.qsort (·.1 < ·.1) do
    IO.println s!"{n}: true"

/-! ## RFC 9496 -/

-- Its ristretto255 vectors, independent of dalek: A.1's encodings of `k • G` for `k < 16`, and
-- A.2's encodings, which `decompress` must reject. The Rust half checks them.
#eval show IO Unit from do
  for n in ["rfc9496_multiples", "rfc9496_invalid"] do
    IO.println s!"{n}: true"
