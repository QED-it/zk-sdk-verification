-- External-function bridge for the `CiphertextCommitmentEquality` target (hand-written; fills
-- Aeneas's FunsExternal template).
--
-- Shared bindings: see `Model/CommonFunsExternal.lean`, `Model/TranscriptFunsExternal.lean`.
-- Here: dalek's `IsIdentity` and `vartime_multiscalar_mul` default, over this target's traits.
-- Opaque (not `axiom`): randomness and the proof's own `to_bytes`.
import ZkSdk.Model.CiphertextCommitmentEquality.Types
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

/-- Zeroizes each element, as `zeroize`'s array impl does (as in `Model/Derivation/`). -/
@[rust_fun "zeroize::{zeroize::Zeroize<[@Z; @N]>}::zeroize"]
def Array.Insts.ZeroizeZeroize.zeroize {Z : Type} {N : Std.Usize} (z : zeroize.Zeroize Z)
    (a : Array Z N) : Result (Array Z N) := do
  let l ← a.val.mapM z.zeroize
  (if h : l.length = N.val then ok (Array.from l h) else fail .panic)

/-- The prover's three nonces (`sigma-nonces.patch`, `opaque_extra` in `scopes/ZkSdk.toml`). -/
@[rust_fun "solana_zk_sdk::sigma_proofs::ciphertext_commitment_equality::random_nonces"]
opaque sigma_proofs.ciphertext_commitment_equality.random_nonces :
  rand_core.os.OsRng → Result (Array Scalar 3#usize × rand_core.os.OsRng)

/-- The proof's own serialisation (`opaque_extra` in `scopes/ZkSdk.toml`). -/
opaque solana_zk_sdk.sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof.to_bytes :
  sigma_proofs.ciphertext_commitment_equality.CiphertextCommitmentEqualityProof → Result (Array Std.U8 192#usize)
