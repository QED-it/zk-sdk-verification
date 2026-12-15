-- External-function bridge for the `RangeProof` target (hand-written; fills Aeneas's FunsExternal
-- template).
--
-- Shared bindings: see `Model/CommonFunsExternal.lean`, `Model/TranscriptFunsExternal.lean`.
-- Here: the pod lengths and commitment, `MAX_COMMITMENTS`, and what is over this target's traits:
-- `validate_and_append_point` and dalek's `IsIdentity`.
-- Hand-modeled: the generators, over two opaque point sequences. Opaque (not `axiom`): those,
-- the crate's own off-path items, and the batched proofs' context transcript.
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
