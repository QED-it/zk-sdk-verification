/-
`Spec/Transcript.lean` - axiomatized transcript and key-derivation interface (M0 Step 3,
first cut). The second of the two axiomatized interfaces named by `docs/zk-sdk-scope.md`;
`Spec/Curve.lean` is the first.

**Model.** The transcript state *is* its event history: `State := List Item`. Absorbing is
appending, and one axiom - `challengeOf` - maps a history, a label, and the dest length
to squeezed bytes. merlin's STROBE state is not literally a list, so this is a model of
it, justified by the fact that STROBE's framing is injective on the absorbed sequence;
the differential harness tests the model against the running Rust.

A1.6 ("challenges are injective on the absorbed message sequence") splits here: the
determinism half is definitional (`challenge_determined`); the injectivity half is the axiom
`challengeOf_injective` - idealized collision resistance of the STROBE sponge, not
differentially testable, to be enumerated in `Assumption.lean`. The per-verifier content
stays in the lemmas pinning down which sequence each verifier absorbs ("the sdk absorbs the
right data in the right order").

`Transcript::new` starts with merlin's STROBE init (`Strobe128("Merlin v1.0")`), then
the domain under `b"dom-sep"`. `append_u64` is sugar for `append_message` of the 8-byte
LE encoding: merlin does not distinguish those at the sponge.

Deferred (this is a first cut): the nine per-proof-type domain-separator constants and their
distinctness lemmas, and a byte-level realization of `challengeOf`.
-/
import ZkSdk.Spec.Curve

/- Everything downstream of the `challengeOf`/`hkdf` axioms is noncomputable. -/
noncomputable section

namespace ZkSdk.Transcript

/-- A transcript label - the `&'static [u8]` first argument of every merlin operation. -/
abbrev Label := Bytes

/-- One transcript event. `init` is merlin's `Strobe128` protocol string, not a labeled
    append. `challenge` is recorded because merlin's `challenge_bytes` mutates the state:
    protocols that squeeze more than once (the range proof squeezes `y, z, x, w, u`) absorb
    into a state that depends on the earlier squeezes. merlin `meta_ad`s the dest length,
    so `outLen` is part of the event. `append_u64` is not a constructor: it is `msg` of
    the 8-byte LE encoding. -/
inductive Item
  | init (protocol : Bytes)
  | msg (label : Label) (bytes : Bytes)
  | challenge (label : Label) (outLen : Nat)
  deriving DecidableEq

/-- The transcript state: its event history. -/
abbrev State := List Item

/-- `b"dom-sep"`, the label merlin frames domain separators under. -/
def domSep : Label := ofString "dom-sep"

/-- merlin's STROBE protocol identifier, `Strobe128("Merlin v1.0")`. -/
def merlinInit : Bytes := ofString "Merlin v1.0"

/-- `solana_zk_sdk::TRANSCRIPT_DOMAIN`. -/
def transcriptDomain : Bytes := ofString "solana-zk-elgamal-proof-program-v1"

/-- Little-endian 8-byte encoding; merlin's `u64::to_le_bytes`. Low 64 bits of `n`. -/
def le8 (n : Nat) : Bytes :=
  (List.range 8).map fun i => UInt8.ofNat (n >>> (8 * i))

theorem le8_length (n : Nat) : (le8 n).length = 8 := by
  simp [le8]

/-! ### The merlin operations (`merlin::Transcript`) -/

/-- `Transcript::new` - STROBE init, then the domain absorbed under `b"dom-sep"`. -/
def new (domain : Bytes) : State := [.init merlinInit, .msg domSep domain]

/-- `Transcript::append_message`. -/
def absorb (t : State) (label : Label) (bytes : Bytes) : State := t ++ [.msg label bytes]

/-- `Transcript::append_u64` - merlin implements this as `append_message` of LE8. -/
def absorbU64 (t : State) (label : Label) (n : Nat) : State := absorb t label (le8 n)

/-- **The core axiom of this interface**: the bytes merlin squeezes, as a function of the
    history absorbed so far, the squeeze label, and the dest length. Everything else here
    is a definition or a property of this function. -/
axiom challengeOf : State → Label → Nat → Bytes

/-- merlin fills `dest` exactly: the squeezed buffer has length `outLen`. -/
axiom challengeOf_length (t : State) (l : Label) (outLen : Nat) :
    (challengeOf t l outLen).length = outLen

/-- Idealized collision resistance, the injectivity half of A1.6: under a fixed label
    and dest length, distinct histories squeeze distinct bytes. An assumption, not a
    testable fact - to be enumerated in `Assumption.lean`. -/
axiom challengeOf_injective {t u : State} (l : Label) (outLen : Nat) :
    challengeOf t l outLen = challengeOf u l outLen → t = u

/-- `Transcript::challenge_bytes` - the squeezed bytes, plus the advanced state.
    `outLen` defaults to 64, the only dest length `challenge_scalar` passes. -/
def squeeze (t : State) (label : Label) (outLen : Nat := 64) : State × Bytes :=
  (t ++ [.challenge label outLen], challengeOf t label outLen)

/-! ### The sdk wrappers (`zk-sdk/src/transcript.rs`, `TranscriptProtocol`) -/

/-- `new_zk_elgamal_transcript`: STROBE init, the global domain, then `label` under
    `b"dom-sep"`. -/
def newZkElgamal (label : Label) : State := absorb (new transcriptDomain) domSep label

/-- `append_scalar`. -/
def appendScalar (t : State) (l : Label) (s : Curve.Scalar) : State :=
  absorb t l (Curve.scalarBytes s)

/-- `append_point`. -/
def appendPoint (t : State) (l : Label) (p : Curve.CompressedPoint) : State :=
  absorb t l (Curve.cpBytes p)

/-- `validate_and_append_point` (A1.7). `none` is the `TranscriptError::ValidationError`
    branch: the identity is rejected *before* anything is absorbed. -/
def validateAndAppendPoint (t : State) (l : Label) (p : Curve.CompressedPoint) : Option State :=
  if Curve.isIdentity p then none else some (appendPoint t l p)

/-- `challenge_scalar` (A1.8): squeeze 64 bytes, reduce wide. -/
def challengeScalar (t : State) (l : Label) : State × Curve.Scalar :=
  let (t', b) := squeeze t l 64
  (t', Curve.ofBytesWide b)

/-! ### Free consequences -/

/-- merlin's `append_u64` is `append_message` of the 8-byte LE encoding. -/
theorem absorbU64_eq (t : State) (l : Label) (n : Nat) :
    absorbU64 t l n = t ++ [.msg l (le8 n)] := rfl

/-- A1.7, the half that is definitional: a rejected point leaves no trace, and an accepted
    one absorbs exactly its encoding. -/
theorem validateAndAppendPoint_eq (t : State) (l : Label) (p : Curve.CompressedPoint) :
    validateAndAppendPoint t l p =
      if Curve.isIdentity p then none else some (t ++ [.msg l (Curve.cpBytes p)]) := rfl

/-- A1.6, the determinism half: the challenge depends on nothing but the absorbed history,
    the label, and the dest length. Definitional, by construction of `State` - recorded here
    so the M0 review can see that this half is carried by the model rather than proven
    against it. -/
theorem challenge_determined {t u : State} (l : Label) (outLen : Nat) (h : t = u) :
    (squeeze t l outLen).2 = (squeeze u l outLen).2 := by rw [h]

/-- A1.6, the injectivity half: equal challenges under the same label and dest length
    force equal absorbed histories. Rests on the `challengeOf_injective` assumption, not
    free like the above. -/
theorem challenge_injective {t u : State} (l : Label) (outLen : Nat)
    (h : (squeeze t l outLen).2 = (squeeze u l outLen).2) : t = u :=
  challengeOf_injective l outLen h

end ZkSdk.Transcript

/-!
## Key derivation (A1.5)

`encryption::derivation` derives `(ElGamalKeypair, AeKey)` through **HKDF-SHA512** (RFC 5869)
- not a sponge, and not sha3. It shares this file because it is the same kind of object (a
trusted, differentially-tested hash interface), not because it shares a model.

The in-scope sha3 uses at pin `baecd1c` are elsewhere, and neither is modeled here:

* the Pedersen `H` generator (`Sha3_512` hash-to-point), which lives in `Spec/Curve.lean`;
* the Bulletproofs `GeneratorsChain` (`Shake256`, `range_proof/generators.rs`), reachable
  from `RangeProof::verify` through `RangeProofGens::new`. The `RangeProof` extraction
  currently axiomatizes it as raw `sha3`/`digest` externals (`sha3.Shake256Core`,
  `sha3.Shake256ReaderCore`, the `digest` API). Which trusted interface that chain belongs
  to is a Step-7 classification, deliberately not settled here.

(`elgamal.rs` also carries a `#[deprecated]` `Sha3_512` KDF, on the owner-side provisioning
path and unreachable from any `verify`.)
-/

namespace ZkSdk.Kdf

/-- HKDF-SHA512 as `Extract(salt, ikm)` then `Expand(info, len)`, collapsed into the one
    deterministic function the sdk actually calls. -/
axiom hkdf : (salt ikm info : Bytes) → (len : Nat) → Bytes

axiom hkdf_length (salt ikm info : Bytes) (len : Nat) : (hkdf salt ikm info len).length = len

/-- `HKDF_SALT` - the protocol identifier, and the version domain separation of A1.5. -/
def salt : Bytes := ofString "solana-conf-bal/v1"
/-- `AE_HKDF_INFO`. -/
def aeInfo : Bytes := ofString "ae"
/-- `ELGAMAL_HKDF_INFO`. -/
def elgamalInfo : Bytes := ofString "elgamal"

/-- The derived ElGamal secret scalar: 64 bytes expanded, then reduced wide. -/
def elgamalSecret (ikm : Bytes) : Curve.Scalar :=
  Curve.ofBytesWide (hkdf salt ikm elgamalInfo 64)

/-- The derived AES key (16 bytes); opaque to this development beyond its length. -/
def aeKey (ikm : Bytes) : Bytes := hkdf salt ikm aeInfo 16

/-- The wide-reduction contract applies to the derived scalar, since `hkdf` produced
    exactly 64 bytes. -/
theorem elgamalSecret_spec (ikm : Bytes) :
    Curve.toZMod (elgamalSecret ikm) = (leNat (hkdf salt ikm elgamalInfo 64) : ZMod Curve.ell) :=
  Curve.ofBytesWide_spec _ (hkdf_length _ _ _ _)

end ZkSdk.Kdf
