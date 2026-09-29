-- External-function bridge for the `Derivation` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- The dalek and `subtle` externals are bound to `ZkSdk.Interface.Curve` as in
-- `Model/Pedersen/FunsExternal.lean`; `alloc`, `zeroize` and `solana_signature` are their
-- Rust meaning. The HKDF helper (patches/pre/zk-elgamal-proof/derivation-hkdf.patch) is
-- `Interface/Kdf.lean`'s `hkdf`, with Expand's length limit as its error channel. `AeKey`'s
-- constructor is opaque by scope and stays uninterpreted, as `opaque` rather than the
-- template's `axiom`.
import Aeneas
import ZkSdk.Model.Derivation.Types
import ZkSdk.Bridge.Common
import ZkSdk.Interface.Kdf
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Bridge

/- `H`, inversion, scalar equality and `hkdf` are noncomputable. -/
noncomputable section

@[rust_fun "core::borrow::{core::borrow::Borrow<&'0 @T, @T>}::borrow"]
def Shared0T.Insts.CoreBorrowBorrow.borrow {T : Type} : T → Result T := ok

/-! ### `alloc`: `concat` flattens, cloning each item. -/

@[rust_fun "alloc::slice::{[@T]}::concat"]
def alloc.slice.Slice.concat {T Item Clause0_Output : Type}
    (c : alloc.slice.Concat (Slice T) Item Clause0_Output) : Slice T → Result Clause0_Output :=
  c.concat

@[rust_fun "alloc::slice::{alloc::slice::Concat<[@V], @T, alloc::vec::Vec<@T>>}::concat"]
def Slice.Insts.AllocSliceConcatTVec.concat {T V : Type} (cl : core.clone.Clone T)
    (b : core.borrow.Borrow V (Slice T)) (s : Slice V) : Result (alloc.vec.Vec T) := do
  let parts ← s.val.mapM b.borrow
  let flat ← (parts.flatMap (·.val)).mapM cl.clone
  (if h : flat.length ≤ Usize.max then ok (alloc.vec.Vec.from flat h) else fail .panic)

/-! ### Scalars and points. -/

@[rust_fun "curve25519_dalek::ristretto::{core::ops::arith::Mul<curve25519_dalek::scalar::Scalar, &'b curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
def curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul :
    Scalar → Point → Result Point := liftFun2 (· • ·)

/-- Overwrites with the identity; the model has no memory to wipe. -/
@[rust_fun "curve25519_dalek::ristretto::{zeroize::Zeroize<curve25519_dalek::ristretto::RistrettoPoint>}::zeroize"]
def curve25519_dalek.ristretto.RistrettoPoint.Insts.ZeroizeZeroize.zeroize :
    Point → Result Point := fun _ => ok 0

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order_wide"]
def curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide :
    Array Std.U8 64#usize → Result Scalar := liftFun1 (fun b => ofBytesWide (bytesOf b.val))

@[rust_fun "curve25519_dalek::scalar::{core::cmp::PartialEq<curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::eq"]
def curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq :
    Scalar → Scalar → Result Bool := liftFun2 (fun a b => decide (a = b))

/-- Overwrites with zero; the model has no memory to wipe. -/
@[rust_fun "curve25519_dalek::scalar::{zeroize::Zeroize<curve25519_dalek::scalar::Scalar>}::zeroize"]
def curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize : Scalar → Result Scalar :=
  fun _ => ok 0

@[rust_const "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::ZERO"]
def curve25519_dalek.scalar.Scalar.ZERO : Result Scalar := ok 0

/-- dalek's `invert` is `self^(ℓ-2)`, so `0` inverts to `0`, as in `ZMod`. -/
@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::invert"]
def curve25519_dalek.scalar.Scalar.invert : Scalar → Result Scalar := liftFun1 (·⁻¹)

/-! ### `solana_signature`, `subtle` and `zeroize`. -/

@[rust_fun "solana_signature::{core::default::Default<solana_signature::Signature>}::default"]
def solana_signature.Signature.Insts.CoreDefaultDefault.default :
    Result solana_signature.Signature := ok (Array.repeat 64#usize 0#u8)

@[rust_fun "solana_signature::{core::convert::AsRef<solana_signature::Signature, [u8]>}::as_ref"]
def solana_signature.Signature.Insts.CoreConvertAsRefSliceU8.as_ref :
    solana_signature.Signature → Result (Slice Std.U8) := liftFun1 Array.to_slice

@[rust_fun "subtle::{core::convert::From<bool, subtle::Choice>}::from"]
def Bool.Insts.CoreConvertFromChoice.from : subtle.Choice → Result Bool := ok

/-- Unequal lengths compare unequal; otherwise every element pair must. -/
@[rust_fun "subtle::{subtle::ConstantTimeEq<[@T]>}::ct_eq"]
def Slice.Insts.SubtleConstantTimeEq.ct_eq {T : Type} (e : subtle.ConstantTimeEq T)
    (a b : Slice T) : Result subtle.Choice :=
  if a.val.length ≠ b.val.length then ok false
  else do
    let cs ← (a.val.zip b.val).mapM (fun (x, y) => e.ct_eq x y)
    ok (cs.all id)

@[rust_fun "subtle::{subtle::ConstantTimeEq<u8>}::ct_eq"]
def U8.Insts.SubtleConstantTimeEq.ct_eq : Std.U8 → Std.U8 → Result subtle.Choice :=
  liftFun2 (fun a b => decide (a = b))

/-- A `DefaultIsZeroes` type zeroizes to its default. -/
@[rust_fun "zeroize::{zeroize::Zeroize<@Z>}::zeroize"]
def zeroize.Zeroize.Blanket.zeroize {Z : Type} (d : zeroize.DefaultIsZeroes Z) : Z → Result Z :=
  fun _ => d.coredefaultDefaultInst.default

@[rust_fun "zeroize::{zeroize::Zeroize<[@Z; @N]>}::zeroize"]
def Array.Insts.ZeroizeZeroize.zeroize {Z : Type} {N : Std.Usize} (z : zeroize.Zeroize Z)
    (a : Array Z N) : Result (Array Z N) := do
  let l ← a.val.mapM z.zeroize
  (if h : l.length = N.val then ok (Array.from l h) else fail .panic)

@[rust_fun "zeroize::{zeroize::Zeroizing<@Z>}::new"]
def zeroize.Zeroizing.new {Z : Type} (_ : zeroize.Zeroize Z) : Z → Result (zeroize.Zeroizing Z) :=
  ok

@[rust_fun "zeroize::{core::ops::deref::Deref<zeroize::Zeroizing<@Z>, @Z>}::deref"]
def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref {Z : Type} (_ : zeroize.Zeroize Z) :
    zeroize.Zeroizing Z → Result Z := ok

@[rust_fun "zeroize::{core::ops::deref::DerefMut<zeroize::Zeroizing<@Z>, @Z>}::deref_mut"]
def zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut {Z : Type} (_ : zeroize.Zeroize Z)
    (z : zeroize.Zeroizing Z) : Result (Z × (Z → zeroize.Zeroizing Z)) := ok (z, id)

/-! ### The crate's own opaque items. -/

opaque encryption.auth_encryption.AeKey.Insts.CoreConvertFromArrayU816.from :
  Array Std.U8 16#usize → Result encryption.auth_encryption.AeKey

def encryption.pedersen.pedersen_h : Result Point := ok H

/-- HKDF-SHA512 into `okm`: RFC 5869 Expand fails above 255 hash lengths, and hkdf leaves
    `okm` as it was. -/
def encryption.derivation.hkdf_sha512_expand (salt ikm info okm : Slice Std.U8) :
    Result (core.result.Result Unit hkdf.errors.InvalidLength × Slice Std.U8) :=
  let n := okm.val.length
  if n ≤ 255 * 64 then
    let out := Kdf.hkdf (bytesOf salt.val) (bytesOf ikm.val) (bytesOf info.val) n
    ok (.Ok (), Slice.from (out.val.map u8)
      (by rw [List.length_map, out.property]; exact okm.property))
  else ok (.Err (), okm)

end
