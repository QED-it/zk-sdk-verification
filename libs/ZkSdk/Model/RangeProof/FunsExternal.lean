-- External-function bridge for the `RangeProof` target (hand-written; fills Aeneas's FunsExternal
-- template).
--
-- Shared bindings: see `Model/CommonFunsExternal.lean`, `Model/TranscriptFunsExternal.lean`.
-- Here: the `core` iterator adapters and consumers the verifiers chain, `usize::checked_shl` and
-- `try_from`, the pod lengths and commitment, and dalek's `IsIdentity`, over this target's traits.
-- Hand-modeled: the generators, over two opaque point sequences. Opaque (not `axiom`): those,
-- the crate's own off-path items, and the batched proofs' context transcript.
import ZkSdk.Model.RangeProof.Types
import ZkSdk.Model.CommonFunsExternal
import ZkSdk.Model.TranscriptFunsExternal
open Aeneas Aeneas.Std Result ControlFlow
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model

/-- `TranscriptProtocol::validate_and_append_point`, over this target's `TranscriptError`. -/
@[simp] noncomputable def
    merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point :=
  TranscriptProtocol.validate_and_append_point errors.TranscriptError.ValidationError

/-! ### Iterator adapters -/

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::map"]
def core.iter.traits.iterator.Iterator.map.default {Self B F Item : Type _}
    (_ : core.iter.traits.iterator.Iterator Self Item) (_ : core.ops.function.FnMut F Item B)
    (self : Self) (f : F) : Result (core.iter.adapters.map.Map Self F) :=
  ok ⟨self, f⟩

@[rust_fun "core::iter::adapters::map::{core::iter::traits::iterator::Iterator<core::iter::adapters::map::Map<@I, @F>, @B>}::next"]
def core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator.next {B I F Item : Type _}
    (it : core.iter.traits.iterator.Iterator I Item) (fn : core.ops.function.FnMut F Item B)
    (m : core.iter.adapters.map.Map I F) : Result (Option B × core.iter.adapters.map.Map I F) := do
  let (o, iter) ← it.next m.iter
  match o with
  | none => ok (none, ⟨iter, m.f⟩)
  | some x => do
    let (y, f) ← fn.call_mut m.f x
    ok (some y, ⟨iter, f⟩)

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::chain"]
def core.iter.traits.iterator.Iterator.chain.default {Self U Item IntoIter : Type _}
    (_ : core.iter.traits.iterator.Iterator Self Item)
    (ii : core.iter.traits.collect.IntoIterator U Item IntoIter) (self : Self) (other : U) :
    Result (core.iter.adapters.chain.Chain Self IntoIter) := do
  let b ← ii.into_iter other
  ok ⟨some self, b⟩

/-- Once `a` yields `none` it is dropped, and never polled again. -/
@[rust_fun "core::iter::adapters::chain::{core::iter::traits::iterator::Iterator<core::iter::adapters::chain::Chain<@A, @B>, @Clause0_Item>}::next"]
def core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator.next {A B Item : Type _}
    (ia : core.iter.traits.iterator.Iterator A Item)
    (ib : core.iter.traits.iterator.Iterator B Item) (c : core.iter.adapters.chain.Chain A B) :
    Result (Option Item × core.iter.adapters.chain.Chain A B) := do
  match c.a with
  | some a =>
    let (o, a) ← ia.next a
    match o with
    | some x => ok (some x, ⟨some a, c.b⟩)
    | none => do
      let (o, b) ← ib.next c.b
      ok (o, ⟨none, b⟩)
  | none =>
    let (o, b) ← ib.next c.b
    ok (o, ⟨none, b⟩)

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::flat_map"]
def core.iter.traits.iterator.Iterator.flat_map.default {Self U F Item Item1 IntoIter : Type _}
    (_ : core.iter.traits.iterator.Iterator Self Item)
    (_ : core.iter.traits.collect.IntoIterator U Item1 IntoIter)
    (_ : core.ops.function.FnMut F Item U) (self : Self) (f : F) :
    Result (core.iter.adapters.flatten.FlatMap Self U F Item1 IntoIter) :=
  ok ⟨self, f, none⟩

/-- Drains the inner iterator; when it ends, maps the next outer item to a new one. -/
@[rust_fun "core::iter::adapters::flatten::{core::iter::traits::iterator::Iterator<core::iter::adapters::flatten::FlatMap<@I, @U, @F, @Clause1_Item, @Clause1_IntoIter>, @Clause1_Item>}::next"]
def core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsIteratorIterator.next
    {I U F Item Item1 IntoIter : Type _} (it : core.iter.traits.iterator.Iterator I Item)
    (ii : core.iter.traits.collect.IntoIterator U Item1 IntoIter)
    (fn : core.ops.function.FnMut F Item U) :
    core.iter.adapters.flatten.FlatMap I U F Item1 IntoIter →
      Result (Option Item1 × core.iter.adapters.flatten.FlatMap I U F Item1 IntoIter) :=
  loop fun s => do
    match s.front with
    | some inner =>
      let (o, inner) ← ii.iteratorInst.next inner
      match o with
      | some x => ok (done (some x, ⟨s.outer, s.f, some inner⟩))
      | none => ok (cont ⟨s.outer, s.f, none⟩)
    | none =>
      let (o, outer) ← it.next s.outer
      match o with
      | none => ok (done (none, ⟨outer, s.f, none⟩))
      | some x => do
        let (u, f) ← fn.call_mut s.f x
        let inner ← ii.into_iter u
        ok (cont ⟨outer, f, some inner⟩)

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::take_while"]
def core.iter.traits.iterator.Iterator.take_while.default {Self P Item : Type _}
    (_ : core.iter.traits.iterator.Iterator Self Item) (_ : core.ops.function.FnMut P Item Bool)
    (self : Self) (pred : P) : Result (core.iter.adapters.take_while.TakeWhile Self P) :=
  ok ⟨self, pred, false⟩

/-- The first item `pred` rejects is consumed, and ends the iteration. -/
@[rust_fun "core::iter::adapters::take_while::{core::iter::traits::iterator::Iterator<core::iter::adapters::take_while::TakeWhile<@I, @P>, @Clause0_Item>}::next"]
def core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next
    {I P Item : Type _} (it : core.iter.traits.iterator.Iterator I Item)
    (fn : core.ops.function.FnMut P Item Bool) (s : core.iter.adapters.take_while.TakeWhile I P) :
    Result (Option Item × core.iter.adapters.take_while.TakeWhile I P) := do
  if s.stopped then ok (none, s)
  else
    let (o, inner) ← it.next s.inner
    match o with
    | none => ok (none, ⟨inner, s.pred, false⟩)
    | some x => do
      let (b, pred) ← fn.call_mut s.pred x
      if b then ok (some x, ⟨inner, pred, false⟩) else ok (none, ⟨inner, pred, true⟩)

/- The Rust path repeats the module name, as Aeneas's name for it does. -/
set_option linter.dupNamespace false in
@[rust_fun "core::iter::sources::once::once"]
def core.iter.sources.once.once {T : Type _} (x : T) : Result (core.iter.sources.once.Once T) :=
  ok (some x)

@[rust_fun "core::iter::sources::once::{core::iter::traits::iterator::Iterator<core::iter::sources::once::Once<@T>, @T>}::next"]
def core.iter.sources.once.Once.Insts.CoreIterTraitsIteratorIterator.next {T : Type _}
    (o : core.iter.sources.once.Once T) : Result (Option T × core.iter.sources.once.Once T) :=
  ok (o, none)

/-! ### Iterator consumers -/

@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::sum"]
def core.iter.traits.iterator.Iterator.sum.default {Self S Item : Type}
    (it : core.iter.traits.iterator.Iterator Self Item)
    (sum : core.iter.traits.accum.Sum S Item) : Self → Result S :=
  sum.sum it

/-- Overflow panics, as every integer operation of the model does. -/
@[rust_fun "core::iter::traits::accum::{core::iter::traits::accum::Sum<usize, &'a usize>}::sum"]
def Usize.Insts.CoreIterTraitsAccumSumSharedAUsize.sum {I : Type}
    (it : core.iter.traits.iterator.Iterator I Std.Usize) (i : I) : Result Std.Usize := do
  let l ← drain it (Usize.max + 1) i
  l.foldlM (· + ·) 0#usize

/-- Stops at the first item the predicate accepts. -/
@[rust_fun "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::any"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any {T F : Type}
    (fn : core.ops.function.FnMut F T Bool) (i : core.slice.iter.Iter T) (f : F) :
    Result (Bool × core.slice.iter.Iter T) :=
  loop (fun (s : core.slice.iter.Iter T × F) => do
    let (o, i) ← core.slice.iter.IteratorSliceIter.next s.1
    match o with
    | none => ok (done (false, i))
    | some x => do
      let (b, f) ← fn.call_mut s.2 x
      if b then ok (done (true, i)) else ok (cont (i, f))) (i, f)

/-- Stops at the first item the predicate rejects. -/
@[trait_default, rust_fun "core::iter::traits::iterator::Iterator::all"]
def core.iter.traits.iterator.Iterator.all.default {Self F Item : Type}
    (it : core.iter.traits.iterator.Iterator Self Item) (fn : core.ops.function.FnMut F Item Bool)
    (i : Self) (f : F) : Result (Bool × Self) :=
  loop (fun (s : Self × F) => do
    let (o, i) ← it.next s.1
    match o with
    | none => ok (done (true, i))
    | some x => do
      let (b, f) ← fn.call_mut s.2 x
      if b then ok (cont (i, f)) else ok (done (false, i))) (i, f)

@[rust_fun "core::slice::iter::{core::iter::traits::iterator::Iterator<core::slice::iter::Iter<'a, @T>, &'a @T>}::all"]
def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all {T F : Type}
    (fn : core.ops.function.FnMut F T Bool) :
    core.slice.iter.Iter T → F → Result (Bool × core.slice.iter.Iter T) :=
  core.iter.traits.iterator.Iterator.all.default (core.iter.traits.iterator.IteratorSliceIter T) fn

/-- `collect::<Result<V, E>>()`: the items until the first `Err`, which is returned; else
    their collection. -/
@[rust_fun "core::result::{core::iter::traits::collect::FromIterator<core::result::Result<@V, @E>, core::result::Result<@T, @E>>}::from_iter"]
def core.result.Result.Insts.CoreIterTraitsCollectFromIteratorResult.from_iter
    {T E V I IntoIter : Type} (fi : core.iter.traits.collect.FromIterator V T)
    (ii : core.iter.traits.collect.IntoIterator I (core.result.Result T E) IntoIter) (xs : I) :
    Result (core.result.Result V E) := do
  let it ← ii.into_iter xs
  let r ← loop (fun (s : IntoIter × List T) => do
    let (o, it) ← ii.iteratorInst.next s.1
    match o with
    | none => ok (done (core.result.Result.Ok s.2.reverse))
    | some (.Ok x) => ok (cont (it, x :: s.2))
    | some (.Err e) => ok (done (.Err e))) (it, [])
  match r with
  | .Ok l => do
    let v ← fi.from_iter (listIntoIterator T) l
    ok (.Ok v)
  | .Err e => ok (.Err e)

/-! ### `core::num`, pod lengths and commitment -/

/-- `None` on a shift of the width or more; bits shifted out are dropped. -/
@[rust_fun "core::num::{usize}::checked_shl"]
def core.num.Usize.checked_shl (x : Std.Usize) (s : Std.U32) : Result (Option Std.Usize) :=
  ok (if s.val < UScalarTy.Usize.numBits then some ⟨x.bv.shiftLeft s.val⟩ else none)

/-- A `u32` fits: Aeneas's `usize` has 32 bits or more. -/
@[rust_fun "core::convert::num::ptr_try_from_impls::{core::convert::TryFrom<usize, u32, core::num::error::TryFromIntError>}::try_from"]
def Usize.Insts.CoreConvertTryFromU32TryFromIntError.try_from (x : Std.U32) :
    Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  ok (.Ok (UScalar.cast .Usize x))

@[rust_fun "core::num::error::{core::fmt::Debug<core::num::error::TryFromIntError>}::fmt"]
opaque core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt :
  core.num.error.TryFromIntError → core.fmt.Formatter →
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter)

@[rust_const "solana_zk_elgamal_proof_interface::proof_data::batched_range_proof::MAX_COMMITMENTS"]
def solana_zk_elgamal_proof_interface.proof_data.batched_range_proof.MAX_COMMITMENTS :
    Result Std.Usize := ok 8#usize

/-- The derived `PartialEq`: equal bytes. -/
@[rust_fun "solana_zk_sdk_pod::encryption::pedersen::{core::cmp::PartialEq<solana_zk_sdk_pod::encryption::pedersen::PodPedersenCommitment, solana_zk_sdk_pod::encryption::pedersen::PodPedersenCommitment>}::eq"]
def solana_zk_sdk_pod.encryption.pedersen.PodPedersenCommitment.Insts.CoreCmpPartialEqPodPedersenCommitment.eq
    (a b : Array Std.U8 32#usize) : Result Bool := ok (decide (a = b))

@[rust_const "solana_zk_sdk_pod::range_proof::RANGE_PROOF_MODULO_INNER_PRODUCT_PROOF_LEN"]
def solana_zk_sdk_pod.range_proof.RANGE_PROOF_MODULO_INNER_PRODUCT_PROOF_LEN : Result Std.Usize :=
  ok 224#usize

@[rust_const "solana_zk_sdk_pod::range_proof::INNER_PRODUCT_PROOF_U64_LEN"]
def solana_zk_sdk_pod.range_proof.INNER_PRODUCT_PROOF_U64_LEN : Result Std.Usize := ok 448#usize

@[rust_const "solana_zk_sdk_pod::range_proof::RANGE_PROOF_U64_LEN"]
def solana_zk_sdk_pod.range_proof.RANGE_PROOF_U64_LEN : Result Std.Usize := ok 672#usize

@[rust_const "solana_zk_sdk_pod::range_proof::INNER_PRODUCT_PROOF_U128_LEN"]
def solana_zk_sdk_pod.range_proof.INNER_PRODUCT_PROOF_U128_LEN : Result Std.Usize := ok 512#usize

@[rust_const "solana_zk_sdk_pod::range_proof::RANGE_PROOF_U128_LEN"]
def solana_zk_sdk_pod.range_proof.RANGE_PROOF_U128_LEN : Result Std.Usize := ok 736#usize

@[rust_const "solana_zk_sdk_pod::range_proof::INNER_PRODUCT_PROOF_U256_LEN"]
def solana_zk_sdk_pod.range_proof.INNER_PRODUCT_PROOF_U256_LEN : Result Std.Usize := ok 576#usize

@[rust_const "solana_zk_sdk_pod::range_proof::RANGE_PROOF_U256_LEN"]
def solana_zk_sdk_pod.range_proof.RANGE_PROOF_U256_LEN : Result Std.Usize := ok 800#usize

/-! ### Curve -/

/-- `IsIdentity::is_identity`: `self.ct_eq(&T::identity())`. -/
@[rust_fun "curve25519_dalek::traits::{curve25519_dalek::traits::IsIdentity<@T>}::is_identity"]
def curve25519_dalek.traits.IsIdentity.Blanket.is_identity {T : Type}
    (ctEqInst : subtle.ConstantTimeEq T) (identityInst : curve25519_dalek.traits.Identity T)
    (x : T) : Result Bool := do
  let identity ← identityInst.identity
  ctEqInst.ct_eq x identity

/-! ### The generators and the crate's own opaque items (`opaque_extra` in `targets.toml`) -/

/-- The `i`-th `G` and `H` generators: SHAKE256 output mapped to points, not modeled. -/
noncomputable opaque solana_zk_sdk.range_proof.generators.gensG : Nat → Point
noncomputable opaque solana_zk_sdk.range_proof.generators.gensH : Nat → Point

/-- `RangeProofGens::new`: the first `capacity` generators of each kind, at most `u32::MAX`. -/
def solana_zk_sdk.range_proof.generators.RangeProofGens.new (capacity : Std.Usize) :
    Result (core.result.Result range_proof.generators.RangeProofGens
      range_proof.errors.RangeProofGeneratorError) :=
  if capacity.val > U32.max then ok (.Err .MaximumGeneratorLengthExceeded)
  else ok (.Ok ⟨capacity⟩)

noncomputable def solana_zk_sdk.range_proof.generators.RangeProofGens.G
    (gens : range_proof.generators.RangeProofGens) (n : Std.Usize) :
    Result range_proof.generators.GensIter :=
  ok ⟨range_proof.generators.gensG, gens.gens_capacity, n, 0#usize⟩

noncomputable def solana_zk_sdk.range_proof.generators.RangeProofGens.H
    (gens : range_proof.generators.RangeProofGens) (n : Std.Usize) :
    Result range_proof.generators.GensIter :=
  ok ⟨range_proof.generators.gensH, gens.gens_capacity, n, 0#usize⟩

/-- `GensIter::next`: `array[gen_idx]` while `gen_idx < n`; past the capacity, the index panics. -/
def solana_zk_sdk.range_proof.generators.GensIter.Insts.CoreIterTraitsIteratorIteratorSharedARistrettoPoint.next
    (it : range_proof.generators.GensIter) :
    Result (Option Point × range_proof.generators.GensIter) :=
  if it.gen_idx ≥ it.n then ok (none, it)
  else if it.gen_idx < it.len then do
    let i ← it.gen_idx + 1#usize
    ok (some (it.array it.gen_idx.val), { it with gen_idx := i })
  else fail .panic

/-- The parser and the pod encoders' helper: off the verify path. -/
opaque solana_zk_sdk.range_proof.range.RangeProof.from_bytes : Slice Std.U8 →
  Result (core.result.Result range_proof.range.RangeProof
    range_proof.errors.RangeProofVerificationError)

opaque solana_zk_sdk.range_proof.range.copy_range_proof_modulo_inner_product_proof :
  range_proof.range.RangeProof → Slice Std.U8 → Result (Slice Std.U8)

/-- The context's transcript: a boundary, as the sigma proofs' proof-data transcripts are in no
    target. -/
opaque solana_zk_sdk.zk_elgamal_proof_program.batched_range_proof.batched_range_proof_transcript :
  solana_zk_elgamal_proof_interface.proof_data.batched_range_proof.BatchedRangeProofContext →
    Result merlin.transcript.Transcript
