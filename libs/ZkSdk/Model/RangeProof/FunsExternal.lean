-- External-function bridge for the `RangeProof` target (hand-written; fills Aeneas's FunsExternal
-- template).
--
-- Shared bindings: see `Model/CommonFunsExternal.lean`, `Model/TranscriptFunsExternal.lean`.
-- Here: the pod lengths and commitment, `MAX_COMMITMENTS`, and what is over this target's traits:
-- `validate_and_append_point`, dalek's `IsIdentity`, `subtle`'s `conditional_assign`, `Vec`'s
-- `zeroize`.
-- Hand-modeled: the generators, over two opaque point sequences, and the inner-product prover.
-- Opaque (not `axiom`): those sequences, the prover's `s_L`, `s_R` draw, and the crate's own
-- off-path items.
import ZkSdk.Model.RangeProof.Types
import ZkSdk.Model.CommonFunsExternal
import ZkSdk.Model.TranscriptFunsExternal
open Aeneas Aeneas.Std Result
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model

/-- `TranscriptProtocol::validate_and_append_point`, over this target's `TranscriptError`. -/
@[simp] noncomputable def
    merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point :=
  TranscriptProtocol.validate_and_append_point errors.TranscriptError.ValidationError

/-! ### Pod lengths and commitment -/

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

/-- The trait's default: `*self = conditional_select(self, other, choice)`. -/
@[trait_default, rust_fun "subtle::ConditionallySelectable::conditional_assign"]
def subtle.ConditionallySelectable.conditional_assign.default {Self : Type}
    (inst : subtle.ConditionallySelectable Self) (self other : Self) (choice : subtle.Choice) :
    Result Self :=
  inst.conditional_select self other choice

/-- Zeroizes the items, then clears: an empty `Vec`. -/
@[rust_fun "zeroize::{zeroize::Zeroize<alloc::vec::Vec<@Z>>}::zeroize"]
def alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize {Z : Type} (_ : zeroize.Zeroize Z) :
    alloc.vec.Vec Z → Result (alloc.vec.Vec Z) := fun _ => ok (alloc.vec.Vec.new Z)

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

/-- `s_L` and `s_R`, in one draw (`range-prover-nonces.patch`): off the verify path. -/
opaque solana_zk_sdk.range_proof.range.random_vectors :
  Std.Usize → Result (alloc.vec.Vec Scalar × alloc.vec.Vec Scalar)

/-! ### The inner-product prover, hand-modeled -/

open ZkSdk.Transcript in
/-- `InnerProductProof::new`'s rounds on `a`, `b`, `G`, `H`: `k` times, halve them, push and
    absorb `L` and `R`, draw `u` and fold; then `a[0]`, `b[0]`. The lengths stay equal and even:
    `new` checks them. -/
noncomputable def solana_zk_sdk.range_proof.inner_product.rounds (Q : Point) :
    ℕ → List Scalar → List Scalar → List Point → List Point →
    alloc.vec.Vec CompressedPoint → alloc.vec.Vec CompressedPoint → merlin.transcript.Transcript →
    Result (range_proof.inner_product.InnerProductProof × merlin.transcript.Transcript)
  | 0, a, b, _, _, Ls, Rs, t =>
    match a, b with
    | x :: _, y :: _ => ok (⟨Ls, Rs, x, y⟩, t)
    | _, _ => fail .panic
  | k + 1, a, b, G, H, Ls, Rs, t => do
    let n := a.length / 2
    let (aL, aR) := a.splitAt n
    let (bL, bR) := b.splitAt n
    let (GL, GR) := G.splitAt n
    let (HL, HR) := H.splitAt n
    let L := compress (msm (aL ++ bR ++ [msm' aL bR]) (GR ++ HL ++ [Q]))
    let R := compress (msm (aR ++ bL ++ [msm' aR bL]) (GL ++ HR ++ [Q]))
    let Ls ← Ls.push L
    let Rs ← Rs.push R
    let (u, t) := challengeScalar (appendPoint (appendPoint t b!"L" L) b!"R" R) b!"u"
    rounds Q k (aL.zipWith (fun l r => l * u + u⁻¹ * r) aR)
      (bL.zipWith (fun l r => l * u⁻¹ + u * r) bR) (GL.zipWith (fun l r => msm [u⁻¹, u] [l, r]) GR)
      (HL.zipWith (fun l r => msm [u, u⁻¹] [l, r]) HR) Ls Rs t
where
  /-- `util::inner_product` on equal lengths. -/
  msm' (x y : List Scalar) : Scalar := (x.zipWith (· * ·) y).sum

open ZkSdk.Transcript in
/-- `InnerProductProof::new`, hand-modeled: Aeneas fails on its loops. The length and
    power-of-two checks, the domain separator, then `rounds` on the generators scaled by their
    factors: the Rust's first round puts each factor on the scalar instead, the same points. -/
noncomputable def solana_zk_sdk.range_proof.inner_product.InnerProductProof.new (Q : Point)
    (G_factors H_factors : Slice Scalar) (G_vec H_vec : alloc.vec.Vec Point)
    (a_vec b_vec : alloc.vec.Vec Scalar) (t : merlin.transcript.Transcript) :
    Result (core.result.Result range_proof.inner_product.InnerProductProof
      range_proof.errors.RangeProofGenerationError × merlin.transcript.Transcript) :=
  let n := G_vec.length
  if [H_vec.length, a_vec.length, b_vec.length, G_factors.length, H_factors.length].any (· ≠ n)
  then ok (.Err .GeneratorLengthMismatch, t)
  else if 2 ^ n.log2 ≠ n then ok (.Err .InvalidBitSize, t)
  else do
    let (p, t) ← range_proof.inner_product.rounds Q n.log2 a_vec.val b_vec.val
      (G_factors.val.zipWith (· • ·) G_vec.val) (H_factors.val.zipWith (· • ·) H_vec.val)
      (alloc.vec.Vec.new _) (alloc.vec.Vec.new _) (innerProductSep t n)
    ok (.Ok p, t)
