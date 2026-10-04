import Aeneas
import ZkSdk.GroupedValidity.Types
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048
open solana_zk_sdk

/-- [core::iter::traits::iterator::Iterator::for_each]:
    Source: '/rustc/library/core/src/iter/traits/iterator.rs', lines 877:4-880:29
    Name pattern: [core::iter::traits::iterator::Iterator::for_each]
    Visibility: public -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::for_each"]
axiom core.iter.traits.iterator.Iterator.for_each.default
  {Self : Type} {F : Type} {Clause0_Item : Type} (IteratorInst :
  core.iter.traits.iterator.Iterator Self Clause0_Item)
  (opsfunctionFnMutFTupleClause0_ItemTupleInst : core.ops.function.FnMut F
  Clause0_Item Unit) :
  Self → F → Result Unit

/-- [core::array::iter::{impl core::iter::traits::iterator::Iterator<T> for core::array::iter::IntoIter<T, N>}::next]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 245:4-245:44
    Name pattern: [core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next]
    Visibility: public -/
@[rust_fun
  "core::array::iter::{core::iter::traits::iterator::Iterator<core::array::iter::IntoIter<@T, @N>, @T>}::next"]
axiom core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next
  {T : Type} {N : Std.Usize} :
  core.array.iter.IntoIter T N → Result ((Option T) ×
    (core.array.iter.IntoIter T N))

/-- [core::array::iter::{impl core::iter::traits::collect::IntoIterator<T, core::array::iter::IntoIter<T, N>> for [T; N]}::into_iter]:
    Source: '/rustc/library/core/src/array/iter.rs', lines 59:4-59:40
    Name pattern: [core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter]
    Visibility: public -/
@[rust_fun
  "core::array::iter::{core::iter::traits::collect::IntoIterator<[@T; @N], @T, core::array::iter::IntoIter<@T, @N>>}::into_iter"]
axiom Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter
  {T : Type} {N : Std.Usize} :
  Array T N → Result (core.array.iter.IntoIter T N)

/-- [core::borrow::{impl core::borrow::Borrow<T> for &'_0 T}::borrow]:
    Source: '/rustc/library/core/src/borrow.rs', lines 230:4-230:26
    Name pattern: [core::borrow::{core::borrow::Borrow<&'0 @T, @T>}::borrow]
    Visibility: public -/
@[rust_fun "core::borrow::{core::borrow::Borrow<&'0 @T, @T>}::borrow"]
axiom Shared0T.Insts.CoreBorrowBorrow.borrow {T : Type} : T → Result T

/-- [core::option::{core::option::Option<T>}::and_then]:
    Source: '/rustc/library/core/src/option.rs', lines 1537:4-1539:61
    Name pattern: [core::option::{core::option::Option<@T>}::and_then]
    Visibility: public -/
@[rust_fun "core::option::{core::option::Option<@T>}::and_then"]
axiom core.option.Option.and_then
  {T : Type} {U : Type} {F : Type} (opsfunctionFnOnceFTupleTOptionInst :
  core.ops.function.FnOnce F T (Option U)) :
  Option T → F → Result (Option U)

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a T> for core::slice::iter::Iter<'a, T>}::for_each]:
    Source: '/rustc/library/core/src/slice/iter/macros.rs', lines 290:12-293:37
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::for_each]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::for_each"]
axiom
  core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.for_each
  {T : Type} {F : Type} (opsfunctionFnMutFTupleSharedATTupleInst :
  core.ops.function.FnMut F T Unit) :
  core.slice.iter.Iter T → F → Result Unit

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a [T]> for core::slice::iter::Chunks<'a, T>}::next]:
    Source: '/rustc/library/core/src/slice/iter.rs', lines 1503:4-1503:41
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Chunks<'a, @T>, &'a [@T]>}::next]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Chunks<'a, @T>, &'a [@T]>}::next"]
axiom
  core.slice.iter.Chunks.Insts.CoreIterTraitsIteratorIteratorSharedASlice.next
  {T : Type} :
  core.slice.iter.Chunks T → Result ((Option (Slice T)) ×
    (core.slice.iter.Chunks T))

/-- [core::slice::iter::{impl core::iter::traits::iterator::Iterator<&'a mut [T]> for core::slice::iter::ChunksMut<'a, T>}::next]:
    Source: '/rustc/library/core/src/slice/iter.rs', lines 1678:4-1678:45
    Name pattern: [core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::ChunksMut<'a, @T>, &'a mut [@T]>}::next]
    Visibility: public -/
@[rust_fun
  "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::ChunksMut<'a, @T>, &'a mut [@T]>}::next"]
axiom
  core.slice.iter.ChunksMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next
  {T : Type} :
  core.slice.iter.ChunksMut T → Result ((Option (Slice T)) ×
    (core.slice.iter.ChunksMut T) × (core.slice.iter.ChunksMut T → Option
    (Slice T) → core.slice.iter.ChunksMut T))

/-- [core::slice::{[T]}::first]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 155:4-155:43
    Name pattern: [core::slice::{[@T]}::first]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::first"]
axiom core.slice.Slice.first {T : Type} : Slice T → Result (Option T)

/-- [core::slice::{[T]}::chunks]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 1154:4-1154:66
    Name pattern: [core::slice::{[@T]}::chunks]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::chunks"]
axiom core.slice.Slice.chunks
  {T : Type} : Slice T → Std.Usize → Result (core.slice.iter.Chunks T)

/-- [core::slice::{[T]}::chunks_mut]:
    Source: '/rustc/library/core/src/slice/mod.rs', lines 1198:4-1198:77
    Name pattern: [core::slice::{[@T]}::chunks_mut]
    Visibility: public -/
@[rust_fun "core::slice::{[@T]}::chunks_mut"]
axiom core.slice.Slice.chunks_mut
  {T : Type} :
  Slice T → Std.Usize → Result ((core.slice.iter.ChunksMut T) ×
    (core.slice.iter.ChunksMut T → Slice T))

/-- [curve25519_dalek::constants::RISTRETTO_BASEPOINT_POINT]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/constants.rs', lines 66:0-66:51
    Name pattern: [curve25519_dalek::constants::RISTRETTO_BASEPOINT_POINT]
    Visibility: public -/
@[rust_const "curve25519_dalek::constants::RISTRETTO_BASEPOINT_POINT"]
axiom curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT
  : Result curve25519_dalek.ristretto.RistrettoPoint

/-- [curve25519_dalek::ristretto::{impl core::clone::Clone for curve25519_dalek::ristretto::CompressedRistretto}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 218:15-218:20
    Name pattern: [curve25519_dalek::ristretto::{core::clone::Clone<curve25519_dalek::ristretto::CompressedRistretto>}::clone]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{core::clone::Clone<curve25519_dalek::ristretto::CompressedRistretto>}::clone"]
axiom curve25519_dalek.ristretto.CompressedRistretto.Insts.CoreCloneClone.clone
  :
  curve25519_dalek.ristretto.CompressedRistretto → Result
    curve25519_dalek.ristretto.CompressedRistretto

/-- [curve25519_dalek::ristretto::{impl subtle::ConstantTimeEq for curve25519_dalek::ristretto::CompressedRistretto}::ct_eq]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 222:4-222:58
    Name pattern: [curve25519_dalek::ristretto::{subtle::ConstantTimeEq<curve25519_dalek::ristretto::CompressedRistretto>}::ct_eq]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{subtle::ConstantTimeEq<curve25519_dalek::ristretto::CompressedRistretto>}::ct_eq"]
axiom
  curve25519_dalek.ristretto.CompressedRistretto.Insts.SubtleConstantTimeEq.ct_eq
  :
  curve25519_dalek.ristretto.CompressedRistretto →
    curve25519_dalek.ristretto.CompressedRistretto → Result subtle.Choice

/-- [curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::to_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 229:4-229:44
    Name pattern: [curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::to_bytes]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::to_bytes"]
axiom curve25519_dalek.ristretto.CompressedRistretto.to_bytes
  :
  curve25519_dalek.ristretto.CompressedRistretto → Result (Array Std.U8
    32#usize)

/-- [curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::as_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 234:4-234:45
    Name pattern: [curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::as_bytes]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::as_bytes"]
axiom curve25519_dalek.ristretto.CompressedRistretto.as_bytes
  :
  curve25519_dalek.ristretto.CompressedRistretto → Result (Array Std.U8
    32#usize)

/-- [curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::from_slice]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 244:4-244:85
    Name pattern: [curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::from_slice]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::from_slice"]
axiom curve25519_dalek.ristretto.CompressedRistretto.from_slice
  :
  Slice Std.U8 → Result (core.result.Result
    curve25519_dalek.ristretto.CompressedRistretto
    core.array.TryFromSliceError)

/-- [curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::decompress]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 255:4-255:54
    Name pattern: [curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::decompress]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::CompressedRistretto}::decompress"]
axiom curve25519_dalek.ristretto.CompressedRistretto.decompress
  :
  curve25519_dalek.ristretto.CompressedRistretto → Result (Option
    curve25519_dalek.ristretto.RistrettoPoint)

/-- [curve25519_dalek::ristretto::{impl curve25519_dalek::traits::Identity for curve25519_dalek::ristretto::CompressedRistretto}::identity]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 337:4-337:40
    Name pattern: [curve25519_dalek::ristretto::{curve25519_dalek::traits::Identity<curve25519_dalek::ristretto::CompressedRistretto>}::identity]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::traits::Identity<curve25519_dalek::ristretto::CompressedRistretto>}::identity"]
axiom
  curve25519_dalek.ristretto.CompressedRistretto.Insts.Curve25519_dalekTraitsIdentity.identity
  : Result curve25519_dalek.ristretto.CompressedRistretto

/-- [curve25519_dalek::ristretto::{impl core::clone::Clone for curve25519_dalek::ristretto::RistrettoPoint}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 484:15-484:20
    Name pattern: [curve25519_dalek::ristretto::{core::clone::Clone<curve25519_dalek::ristretto::RistrettoPoint>}::clone]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{core::clone::Clone<curve25519_dalek::ristretto::RistrettoPoint>}::clone"]
axiom curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreCloneClone.clone
  :
  curve25519_dalek.ristretto.RistrettoPoint → Result
    curve25519_dalek.ristretto.RistrettoPoint

/-- [curve25519_dalek::ristretto::{curve25519_dalek::ristretto::RistrettoPoint}::compress]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 489:4-489:49
    Name pattern: [curve25519_dalek::ristretto::{curve25519_dalek::ristretto::RistrettoPoint}::compress]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::ristretto::RistrettoPoint}::compress"]
axiom curve25519_dalek.ristretto.RistrettoPoint.compress
  :
  curve25519_dalek.ristretto.RistrettoPoint → Result
    curve25519_dalek.ristretto.CompressedRistretto

/-- [curve25519_dalek::ristretto::{impl curve25519_dalek::traits::Identity for curve25519_dalek::ristretto::RistrettoPoint}::identity]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 807:4-807:35
    Name pattern: [curve25519_dalek::ristretto::{curve25519_dalek::traits::Identity<curve25519_dalek::ristretto::RistrettoPoint>}::identity]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::traits::Identity<curve25519_dalek::ristretto::RistrettoPoint>}::identity"]
axiom
  curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsIdentity.identity
  : Result curve25519_dalek.ristretto.RistrettoPoint

/-- [curve25519_dalek::ristretto::{impl subtle::ConstantTimeEq for curve25519_dalek::ristretto::RistrettoPoint}::ct_eq]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 835:4-835:53
    Name pattern: [curve25519_dalek::ristretto::{subtle::ConstantTimeEq<curve25519_dalek::ristretto::RistrettoPoint>}::ct_eq]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{subtle::ConstantTimeEq<curve25519_dalek::ristretto::RistrettoPoint>}::ct_eq"]
axiom
  curve25519_dalek.ristretto.RistrettoPoint.Insts.SubtleConstantTimeEq.ct_eq
  :
  curve25519_dalek.ristretto.RistrettoPoint →
    curve25519_dalek.ristretto.RistrettoPoint → Result subtle.Choice

/-- [curve25519_dalek::ristretto::{impl core::ops::arith::Mul<&'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint> for &'_1 curve25519_dalek::scalar::Scalar}::mul]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 942:4-942:61
    Name pattern: [curve25519_dalek::ristretto::{core::ops::arith::Mul<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::mul]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{core::ops::arith::Mul<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::mul"]
axiom
  Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul
  :
  curve25519_dalek.scalar.Scalar → curve25519_dalek.ristretto.RistrettoPoint
    → Result curve25519_dalek.ristretto.RistrettoPoint

/-- [curve25519_dalek::ristretto::{impl curve25519_dalek::traits::MultiscalarMul<curve25519_dalek::ristretto::RistrettoPoint> for curve25519_dalek::ristretto::RistrettoPoint}::multiscalar_mul]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 981:4-986:40
    Name pattern: [curve25519_dalek::ristretto::{curve25519_dalek::traits::MultiscalarMul<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::multiscalar_mul]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::traits::MultiscalarMul<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::multiscalar_mul"]
axiom
  curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul
  {I : Type} {J : Type} {Clause0_Item : Type} {Clause0_IntoIter : Type}
  {Clause2_Item : Type} {Clause2_IntoIter : Type}
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator I Clause0_Item Clause0_IntoIter)
  (coreborrowBorrowClause0_ItemScalarInst : core.borrow.Borrow Clause0_Item
  curve25519_dalek.scalar.Scalar) (coreitertraitscollectIntoIteratorInst1 :
  core.iter.traits.collect.IntoIterator J Clause2_Item Clause2_IntoIter)
  (coreborrowBorrowClause2_ItemRistrettoPointInst : core.borrow.Borrow
  Clause2_Item curve25519_dalek.ristretto.RistrettoPoint) :
  I → J → Result curve25519_dalek.ristretto.RistrettoPoint

/-- [curve25519_dalek::traits::VartimeMultiscalarMul::vartime_multiscalar_mul]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/traits.rs', lines 249:4-255:27
    Name pattern: [curve25519_dalek::traits::VartimeMultiscalarMul::vartime_multiscalar_mul]
    Visibility: public -/
@[trait_default, rust_fun
  "curve25519_dalek::traits::VartimeMultiscalarMul::vartime_multiscalar_mul"]
axiom
  curve25519_dalek.traits.VartimeMultiscalarMul.vartime_multiscalar_mul.default
  {Self : Type} {I : Type} {J : Type} {Clause0_Point : Type} {Clause1_Item :
  Type} {Clause1_IntoIter : Type} {Clause3_Item : Type} {Clause3_IntoIter :
  Type} (VartimeMultiscalarMulInst :
  curve25519_dalek.traits.VartimeMultiscalarMul Self Clause0_Point)
  (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator I Clause1_Item Clause1_IntoIter)
  (coreborrowBorrowClause1_ItemScalarInst : core.borrow.Borrow Clause1_Item
  curve25519_dalek.scalar.Scalar) (coreitertraitscollectIntoIteratorInst1 :
  core.iter.traits.collect.IntoIterator J Clause3_Item Clause3_IntoIter)
  (coreborrowBorrowInst : core.borrow.Borrow Clause3_Item Clause0_Point)
  (corecloneCloneInst : core.clone.Clone Clause0_Point) :
  I → J → Result Clause0_Point

/-- [curve25519_dalek::ristretto::{impl curve25519_dalek::traits::VartimeMultiscalarMul<curve25519_dalek::ristretto::RistrettoPoint> for curve25519_dalek::ristretto::RistrettoPoint}::optional_multiscalar_mul]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 997:4-1001:55
    Name pattern: [curve25519_dalek::ristretto::{curve25519_dalek::traits::VartimeMultiscalarMul<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::optional_multiscalar_mul]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::ristretto::{curve25519_dalek::traits::VartimeMultiscalarMul<curve25519_dalek::ristretto::RistrettoPoint, curve25519_dalek::ristretto::RistrettoPoint>}::optional_multiscalar_mul"]
axiom
  curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsVartimeMultiscalarMulRistrettoPoint.optional_multiscalar_mul
  {I : Type} {J : Type} {Clause0_Item : Type} {Clause0_IntoIter : Type}
  {Clause2_IntoIter : Type} (coreitertraitscollectIntoIteratorInst :
  core.iter.traits.collect.IntoIterator I Clause0_Item Clause0_IntoIter)
  (coreborrowBorrowClause0_ItemScalarInst : core.borrow.Borrow Clause0_Item
  curve25519_dalek.scalar.Scalar)
  (coreitertraitscollectIntoIteratorJOptionRistrettoPointClause2_IntoIterInst :
  core.iter.traits.collect.IntoIterator J (Option
  curve25519_dalek.ristretto.RistrettoPoint) Clause2_IntoIter) :
  I → J → Result (Option curve25519_dalek.ristretto.RistrettoPoint)

/-- [curve25519_dalek::scalar::{impl core::clone::Clone for curve25519_dalek::scalar::Scalar}::clone]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/scalar.rs', lines 194:15-194:20
    Name pattern: [curve25519_dalek::scalar::{core::clone::Clone<curve25519_dalek::scalar::Scalar>}::clone]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::scalar::{core::clone::Clone<curve25519_dalek::scalar::Scalar>}::clone"]
axiom curve25519_dalek.scalar.Scalar.Insts.CoreCloneClone.clone
  : curve25519_dalek.scalar.Scalar → Result curve25519_dalek.scalar.Scalar

/-- [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order_wide]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/scalar.rs', lines 250:4-250:64
    Name pattern: [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order_wide]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_bytes_mod_order_wide"]
axiom curve25519_dalek.scalar.Scalar.from_bytes_mod_order_wide
  : Array Std.U8 64#usize → Result curve25519_dalek.scalar.Scalar

/-- [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_canonical_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/scalar.rs', lines 261:4-261:68
    Name pattern: [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_canonical_bytes]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::from_canonical_bytes"]
axiom curve25519_dalek.scalar.Scalar.from_canonical_bytes
  :
  Array Std.U8 32#usize → Result (subtle.CtOption
    curve25519_dalek.scalar.Scalar)

/-- [curve25519_dalek::scalar::{impl core::ops::arith::Mul<&'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar> for &'_1 curve25519_dalek::scalar::Scalar}::mul]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/scalar.rs', lines 325:4-325:44
    Name pattern: [curve25519_dalek::scalar::{core::ops::arith::Mul<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::scalar::{core::ops::arith::Mul<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::mul"]
axiom Shared0Scalar.Insts.CoreOpsArithMulSharedAScalarScalar.mul
  :
  curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar → Result
    curve25519_dalek.scalar.Scalar

/-- [curve25519_dalek::scalar::{impl core::ops::arith::Add<&'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar> for &'_1 curve25519_dalek::scalar::Scalar}::add]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/scalar.rs', lines 343:4-343:44
    Name pattern: [curve25519_dalek::scalar::{core::ops::arith::Add<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::add]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::scalar::{core::ops::arith::Add<&'0 curve25519_dalek::scalar::Scalar, &'a curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::add"]
axiom Shared0Scalar.Insts.CoreOpsArithAddSharedAScalarScalar.add
  :
  curve25519_dalek.scalar.Scalar → curve25519_dalek.scalar.Scalar → Result
    curve25519_dalek.scalar.Scalar

/-- [curve25519_dalek::scalar::{impl core::ops::arith::Neg<curve25519_dalek::scalar::Scalar> for &'_0 curve25519_dalek::scalar::Scalar}::neg]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/scalar.rs', lines 375:4-375:26
    Name pattern: [curve25519_dalek::scalar::{core::ops::arith::Neg<&'0 curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::neg]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::scalar::{core::ops::arith::Neg<&'0 curve25519_dalek::scalar::Scalar, curve25519_dalek::scalar::Scalar>}::neg"]
axiom Shared0Scalar.Insts.CoreOpsArithNegScalar.neg
  : curve25519_dalek.scalar.Scalar → Result curve25519_dalek.scalar.Scalar

/-- [curve25519_dalek::scalar::{impl zeroize::Zeroize for curve25519_dalek::scalar::Scalar}::zeroize]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/scalar.rs', lines 557:4-557:25
    Name pattern: [curve25519_dalek::scalar::{zeroize::Zeroize<curve25519_dalek::scalar::Scalar>}::zeroize]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::scalar::{zeroize::Zeroize<curve25519_dalek::scalar::Scalar>}::zeroize"]
axiom curve25519_dalek.scalar.Scalar.Insts.ZeroizeZeroize.zeroize
  : curve25519_dalek.scalar.Scalar → Result curve25519_dalek.scalar.Scalar

/-- [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::ONE]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/scalar.rs', lines 567:4-567:23
    Name pattern: [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::ONE]
    Visibility: public -/
@[rust_const
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::ONE"]
axiom curve25519_dalek.scalar.Scalar.ONE
  : Result curve25519_dalek.scalar.Scalar

/-- [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::random]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/scalar.rs', lines 597:4-597:65
    Name pattern: [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::random]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::random"]
axiom curve25519_dalek.scalar.Scalar.random
  {R : Type} (rand_coreCryptoRngCoreInst : rand_core.CryptoRngCore R) :
  R → Result (curve25519_dalek.scalar.Scalar × R)

/-- [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::as_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/scalar.rs', lines 706:4-706:45
    Name pattern: [curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::as_bytes]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::as_bytes"]
axiom curve25519_dalek.scalar.Scalar.as_bytes
  : curve25519_dalek.scalar.Scalar → Result (Array Std.U8 32#usize)

/-- [curve25519_dalek::traits::{impl curve25519_dalek::traits::IsIdentity for T}::is_identity]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/traits.rs', lines 45:4-45:33
    Name pattern: [curve25519_dalek::traits::{curve25519_dalek::traits::IsIdentity<@T>}::is_identity]
    Visibility: public -/
@[rust_fun
  "curve25519_dalek::traits::{curve25519_dalek::traits::IsIdentity<@T>}::is_identity"]
axiom curve25519_dalek.traits.IsIdentity.Blanket.is_identity
  {T : Type} (subtleConstantTimeEqInst : subtle.ConstantTimeEq T) (IdentityInst
  : curve25519_dalek.traits.Identity T) :
  T → Result Bool

/-- [rand_core::{impl rand_core::CryptoRngCore for T}::as_rngcore]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rand_core-0.6.4/src/lib.rs', lines 235:4-235:48
    Name pattern: [rand_core::{rand_core::CryptoRngCore<@T>}::as_rngcore]
    Visibility: public -/
@[rust_fun "rand_core::{rand_core::CryptoRngCore<@T>}::as_rngcore"]
axiom rand_core.CryptoRngCore.Blanket.as_rngcore
  {T : Type} (CryptoRngInst : rand_core.CryptoRng T) (RngCoreInst :
  rand_core.RngCore T) :
  T → Result ((Dyn (fun _dyn => rand_core.RngCore _dyn)) × (Dyn (fun _dyn =>
    rand_core.RngCore _dyn) → T))

/-- [rand_core::os::{impl rand_core::RngCore for rand_core::os::OsRng}::try_fill_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rand_core-0.6.4/src/os.rs', lines 67:4-67:70
    Name pattern: [rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::try_fill_bytes]
    Visibility: public -/
@[rust_fun
  "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::try_fill_bytes"]
axiom rand_core.os.OsRng.Insts.Rand_coreRngCore.try_fill_bytes
  :
  rand_core.os.OsRng → Slice Std.U8 → Result ((core.result.Result Unit
    rand_core.error.Error) × rand_core.os.OsRng × (Slice Std.U8))

/-- [rand_core::os::{impl rand_core::RngCore for rand_core::os::OsRng}::fill_bytes]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rand_core-0.6.4/src/os.rs', lines 61:4-61:45
    Name pattern: [rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::fill_bytes]
    Visibility: public -/
@[rust_fun
  "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::fill_bytes"]
axiom rand_core.os.OsRng.Insts.Rand_coreRngCore.fill_bytes
  :
  rand_core.os.OsRng → Slice Std.U8 → Result (rand_core.os.OsRng × (Slice
    Std.U8))

/-- [rand_core::os::{impl rand_core::RngCore for rand_core::os::OsRng}::next_u64]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rand_core-0.6.4/src/os.rs', lines 57:4-57:33
    Name pattern: [rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::next_u64]
    Visibility: public -/
@[rust_fun
  "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::next_u64"]
axiom rand_core.os.OsRng.Insts.Rand_coreRngCore.next_u64
  : rand_core.os.OsRng → Result (Std.U64 × rand_core.os.OsRng)

/-- [rand_core::os::{impl rand_core::RngCore for rand_core::os::OsRng}::next_u32]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rand_core-0.6.4/src/os.rs', lines 53:4-53:33
    Name pattern: [rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::next_u32]
    Visibility: public -/
@[rust_fun
  "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::next_u32"]
axiom rand_core.os.OsRng.Insts.Rand_coreRngCore.next_u32
  : rand_core.os.OsRng → Result (Std.U32 × rand_core.os.OsRng)

/-- [solana_zk_sdk_pod::UNIT_LEN]
    Source: 'zk-sdk-pod/src/lib.rs', lines 11:0-11:25
    Name pattern: [solana_zk_sdk_pod::UNIT_LEN]
    Visibility: public -/
@[rust_const "solana_zk_sdk_pod::UNIT_LEN"]
axiom solana_zk_sdk_pod.UNIT_LEN : Result Std.Usize

/-- [solana_zk_sdk_pod::RISTRETTO_POINT_LEN]
    Source: 'zk-sdk-pod/src/lib.rs', lines 13:0-13:36
    Name pattern: [solana_zk_sdk_pod::RISTRETTO_POINT_LEN]
    Visibility: public -/
@[rust_const "solana_zk_sdk_pod::RISTRETTO_POINT_LEN"]
axiom solana_zk_sdk_pod.RISTRETTO_POINT_LEN : Result Std.Usize

/-- [solana_zk_sdk_pod::SCALAR_LEN]
    Source: 'zk-sdk-pod/src/lib.rs', lines 15:0-15:27
    Name pattern: [solana_zk_sdk_pod::SCALAR_LEN]
    Visibility: public -/
@[rust_const "solana_zk_sdk_pod::SCALAR_LEN"]
axiom solana_zk_sdk_pod.SCALAR_LEN : Result Std.Usize

/-- [subtle::{subtle::CtOption<T>}::into_option]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/subtle-2.6.1/src/lib.rs', lines 815:4-815:41
    Name pattern: [subtle::{subtle::CtOption<@T>}::into_option]
    Visibility: public -/
@[rust_fun "subtle::{subtle::CtOption<@T>}::into_option"]
axiom subtle.CtOption.into_option
  {T : Type} : subtle.CtOption T → Result (Option T)

/-- [solana_zk_sdk::encryption::pedersen::pedersen_h]:
    Source: 'zk-sdk/src/encryption/pedersen.rs', lines 347:0-349:1 -/
axiom encryption.pedersen.pedersen_h
  : Result curve25519_dalek.ristretto.RistrettoPoint

/-- [solana_zk_sdk::transcript::aeneas_merlin_append_message]:
    Source: 'zk-sdk/src/transcript.rs', lines 12:0-21:1 -/
axiom transcript.aeneas_merlin_append_message
  :
  merlin.transcript.Transcript → Slice Std.U8 → Slice Std.U8 → Result
    merlin.transcript.Transcript

/-- [solana_zk_sdk::transcript::aeneas_merlin_challenge_bytes]:
    Source: 'zk-sdk/src/transcript.rs', lines 28:0-37:1 -/
axiom transcript.aeneas_merlin_challenge_bytes
  :
  merlin.transcript.Transcript → Slice Std.U8 → Slice Std.U8 → Result
    (merlin.transcript.Transcript × (Slice Std.U8))

/-- [solana_zk_sdk::transcript::aeneas_merlin_append_u64]:
    Source: 'zk-sdk/src/transcript.rs', lines 40:0-45:1 -/
axiom transcript.aeneas_merlin_append_u64
  :
  merlin.transcript.Transcript → Slice Std.U8 → Std.U64 → Result
    merlin.transcript.Transcript
