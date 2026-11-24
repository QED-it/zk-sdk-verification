-- External-function bridge for the `Sigma` target (hand-written; fills Aeneas's FunsExternal
-- template).
--
-- Shared bindings: see `Model/CommonFunsExternal.lean`, `Model/TranscriptFunsExternal.lean`.
-- Here: dalek's `IsIdentity` and `vartime_multiscalar_mul` default, over this target's traits.
-- Opaque (not `axiom`): randomness and the proofs' own `to_bytes`. `conditional_select_ristretto`
-- is a definition.
import ZkSdk.Model.Sigma.Types
import ZkSdk.Model.CommonFunsExternal
import ZkSdk.Model.TranscriptFunsExternal
open Aeneas Aeneas.Std Result
open solana_zk_sdk ZkSdk ZkSdk.Curve ZkSdk.Model

/-- `TranscriptProtocol::validate_and_append_point`, over this target's `TranscriptError`. -/
@[simp] noncomputable def
    merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol.validate_and_append_point :=
  TranscriptProtocol.validate_and_append_point errors.TranscriptError.ValidationError

/-! ### Curve -/

/-- `IsIdentity::is_identity`: `self.ct_eq(&T::identity())`. -/
@[rust_fun "curve25519_dalek::traits::{curve25519_dalek::traits::IsIdentity<@T>}::is_identity"]
def curve25519_dalek.traits.IsIdentity.Blanket.is_identity {T : Type}
    (ctEqInst : subtle.ConstantTimeEq T) (identityInst : curve25519_dalek.traits.Identity T)
    (x : T) : Result Bool := do
  let identity ← identityInst.identity
  ctEqInst.ct_eq x identity

/-- dalek's default: `optional_multiscalar_mul` on the points wrapped in `Some`, then `expect`. -/
@[trait_default, rust_fun "curve25519_dalek::traits::VartimeMultiscalarMul::vartime_multiscalar_mul"]
def curve25519_dalek.traits.VartimeMultiscalarMul.vartime_multiscalar_mul.default
    {Self I J P Clause1_Item Clause1_IntoIter Clause3_Item Clause3_IntoIter : Type}
    (inst : curve25519_dalek.traits.VartimeMultiscalarMul Self P)
    (ii : core.iter.traits.collect.IntoIterator I Clause1_Item Clause1_IntoIter)
    (bi : core.borrow.Borrow Clause1_Item Scalar)
    (ij : core.iter.traits.collect.IntoIterator J Clause3_Item Clause3_IntoIter)
    (bj : core.borrow.Borrow Clause3_Item P) (_ : core.clone.Clone P)
    (scalars : I) (points : J) : Result P := do
  let ps ← collect ij bj.borrow points
  let r ← inst.optional_multiscalar_mul ii bi (listIntoIterator (Option P)) scalars (ps.map some)
  match r with | some p => ok p | none => fail .panic

/-! ### Randomness (the prover's) and the crate's own opaque items: off the verify path -/

@[rust_fun "curve25519_dalek::scalar::{curve25519_dalek::scalar::Scalar}::random"]
opaque curve25519_dalek.scalar.Scalar.random {R : Type} (_ : rand_core.CryptoRngCore R) :
  R → Result (Scalar × R)

@[rust_fun "rand_core::{rand_core::CryptoRngCore<@T>}::as_rngcore"]
opaque rand_core.CryptoRngCore.Blanket.as_rngcore {T : Type} (_ : rand_core.CryptoRng T)
    (_ : rand_core.RngCore T) :
  T → Result (Dyn (fun d => rand_core.RngCore d) × (Dyn (fun d => rand_core.RngCore d) → T))

@[rust_fun "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::try_fill_bytes"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.try_fill_bytes :
  rand_core.os.OsRng → Slice Std.U8 →
    Result (core.result.Result Unit rand_core.error.Error × rand_core.os.OsRng × Slice Std.U8)

@[rust_fun "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::fill_bytes"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.fill_bytes :
  rand_core.os.OsRng → Slice Std.U8 → Result (rand_core.os.OsRng × Slice Std.U8)

@[rust_fun "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::next_u64"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.next_u64 :
  rand_core.os.OsRng → Result (Std.U64 × rand_core.os.OsRng)

@[rust_fun "rand_core::os::{rand_core::RngCore<rand_core::os::OsRng>}::next_u32"]
opaque rand_core.os.OsRng.Insts.Rand_coreRngCore.next_u32 :
  rand_core.os.OsRng → Result (Std.U32 × rand_core.os.OsRng)

/-- The proofs' own serialisation (`opaque_extra` in `targets.toml`); the batched proofs'
    `to_bytes` call the grouped ones'. -/
opaque solana_zk_sdk.sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof.to_bytes :
  sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof → Result (Array Std.U8 192#usize)

opaque solana_zk_sdk.sigma_proofs.ciphertext_ciphertext_equality.CiphertextCiphertextEqualityProof.to_bytes :
  sigma_proofs.ciphertext_ciphertext_equality.CiphertextCiphertextEqualityProof → Result (Array Std.U8 224#usize)

opaque solana_zk_sdk.sigma_proofs.zero_ciphertext.ZeroCiphertextProof.to_bytes :
  sigma_proofs.zero_ciphertext.ZeroCiphertextProof → Result (Array Std.U8 96#usize)

opaque solana_zk_sdk.sigma_proofs.grouped_ciphertext_validity.handles_2.GroupedCiphertext2HandlesValidityProof.to_bytes :
  sigma_proofs.grouped_ciphertext_validity.handles_2.GroupedCiphertext2HandlesValidityProof →
    Result (Array Std.U8 160#usize)

opaque solana_zk_sdk.sigma_proofs.grouped_ciphertext_validity.handles_3.GroupedCiphertext3HandlesValidityProof.to_bytes :
  sigma_proofs.grouped_ciphertext_validity.handles_3.GroupedCiphertext3HandlesValidityProof →
    Result (Array Std.U8 192#usize)

opaque solana_zk_sdk.sigma_proofs.percentage_with_cap.PercentageWithCapProof.to_bytes :
  sigma_proofs.percentage_with_cap.PercentageWithCapProof → Result (Array Std.U8 256#usize)

opaque solana_zk_sdk.sigma_proofs.pubkey_validity.PubkeyValidityProof.to_bytes :
  sigma_proofs.pubkey_validity.PubkeyValidityProof → Result (Array Std.U8 64#usize)

/-- The percentage-with-cap prover's constant-time pick between its two branch proofs
    (`opaque_extra`): `b` on a set choice, else `a`, the bytewise `u8::conditional_select` of the
    source. -/
def solana_zk_sdk.sigma_proofs.percentage_with_cap.conditional_select_ristretto
    (a b : CompressedPoint) (choice : subtle.Choice) : Result CompressedPoint :=
  ok (if choice then b else a)
