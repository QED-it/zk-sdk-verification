-- External-function bridge for the `Derivation` target (hand-written; fills Aeneas's
-- FunsExternal template).
--
-- Shared bindings: see `Model/CommonFunsExternal.lean`.
-- Here: `alloc`, `zeroize`, `subtle` on bytes and `solana_signature`, as their Rust meaning;
-- the HKDF helper (pre-patch derivation-hkdf.patch) as `Interface/Kdf.lean`'s `hkdf`, with
-- Expand's length limit as its error channel.
-- Opaque (not `axiom`): `AeKey`'s constructor, by scope.
import ZkSdk.Model.Derivation.Types
import ZkSdk.Model.CommonFunsExternal
import ZkSdk.Interface.Kdf
open Aeneas Aeneas.Std Result
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model

/- `hkdf` is noncomputable. -/
noncomputable section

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

-- The linter flags `zeroize` twice in the name, but Aeneas fixes the name (Rust path
-- `zeroize::Zeroize::zeroize`).
set_option linter.dupNamespace false in
/-- A `DefaultIsZeroes` type zeroizes to its default. -/
@[rust_fun "zeroize::{zeroize::Zeroize<@Z>}::zeroize"]
def zeroize.Zeroize.Blanket.zeroize {Z : Type} (d : zeroize.DefaultIsZeroes Z) : Z → Result Z :=
  fun _ => d.coredefaultDefaultInst.default

/-- `zeroize`'s array impl, over this target's `zeroize::Zeroize`: `zeroizeArray`. -/
@[rust_fun "zeroize::{zeroize::Zeroize<[@Z; @N]>}::zeroize"]
def Array.Insts.ZeroizeZeroize.zeroize {Z : Type} {N : Std.Usize} (z : zeroize.Zeroize Z) :
    Array Z N → Result (Array Z N) :=
  zeroizeArray z.zeroize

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

/-- HKDF-SHA512 into `okm`: when `Kdf.hkdf` fails, hkdf errs and leaves `okm` as it was. -/
def encryption.derivation.hkdf_sha512 (salt ikm info okm : Slice Std.U8) :
    Result (core.result.Result Unit hkdf.errors.InvalidLength × Slice Std.U8) :=
  match Kdf.hkdf (bytesOf salt.val) (bytesOf ikm.val) (bytesOf info.val) okm.val.length with
  | some out => ok (.Ok (), Slice.from (out.val.map u8)
      (by rw [List.length_map, out.property]; exact okm.property))
  | none => ok (.Err (), okm)

end
