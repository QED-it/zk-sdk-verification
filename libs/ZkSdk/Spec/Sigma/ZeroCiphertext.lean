/-
`Spec/Sigma/ZeroCiphertext.lean` - zero-ciphertext verifier (A2.3), the sigma template.
Prover shows `s·D = C` for keypair `(P, s)` via `Y_P = y·P, Y_D = y·D, z = c·s + y`;
documented checks `z·P = c·H + Y_P`, `z·D = c·C + Y_D`, which `verify` folds by `w` into
one MSM. Decoded level (as A1.4): deserialization failure is outside the statement.
Correctness is stated against the batched equation the code tests. Both theorems proven.

**Not covered here** (the A2.3 residue, for the Step-7 review):

  * *No link to the Rust.* `ZeroCiphertext` is `no-lean` (all four functions dropped,
    see `docs/gaps/ZkSdk.md`), so `verify` below is hand-written from the source and its
    faithfulness is an assumption, to be discharged by the A2 differential harness
    (proptest vectors against the running `verify`) - which does not exist yet.
  * *The `w` batching gap.* The code tests one `w`, which is strictly weaker than the
    pair of documented equations; the two coincide only when quantified over all `w`.
    The loss (`1/ell` per bad proof) is a soundness statement, and soundness is assumed
    per `docs/zk-sdk-scope.md`, so nothing here bounds it.
  * *The byte level.* `from_bytes`, canonical scalar decoding and decompression are all
    outside a decoded-point statement, leaving `Error.deserialization` and
    `Error.multiscalarMul` unreachable in this model. `Curve.cpBytes` also carries neither
    a length nor an injectivity axiom, so `ElGamal.Ciphertext.toBytes` injectivity - the
    surface A2.4-A2.6 need - is not merely unproven but currently unprovable.
  * *Transcript sync.* `prove` returns only the proof, so the prover/verifier end-state
    agreement that `zero_ciphertext.rs`'s own test asserts is unstated.
-/
import ZkSdk.Spec.Sigma

noncomputable section
open Classical

namespace ZkSdk.Sigma.ZeroCiphertext

open ZkSdk.Curve ZkSdk.Transcript ZkSdk.ElGamal

structure Proof where
  Y_P : Point
  Y_D : Point
  z : Scalar

/-- The MSM `verify` tests: `z·P - c·H - Y_P + w·(z·D - c·C - Y_D)`. -/
def check (P : Point) (ct : Ciphertext) (pf : Proof) (c w : Scalar) : Point :=
  pf.z • P - c • H - pf.Y_P + w • (pf.z • ct.handle - c • ct.commitment - pf.Y_D)

/-- Transcript state `c` is squeezed from: context, domain separator, `Y_P`, `Y_D`. -/
def stateC (t : State) (P : Point) (ct : Ciphertext) (Y_P Y_D : Point) : State :=
  appendPoint' (appendPoint' (zeroCiphertextSep
    (absorbCiphertext (absorbPoint t b!"pubkey" P) b!"ciphertext" ct)) b!"Y_P" Y_P) b!"Y_D" Y_D

def challengeC (t : State) (P : Point) (ct : Ciphertext) (Y_P Y_D : Point) : Scalar :=
  (challengeScalar' (stateC t P ct Y_P Y_D) b!"c").2

/-- `w` and the final state: squeezed after `z`. -/
def challengeW (t : State) (P : Point) (ct : Ciphertext) (Y_P Y_D : Point) (z : Scalar) :=
  challengeScalar' (appendScalar' (challengeScalar' (stateC t P ct Y_P Y_D) b!"c").1 b!"z" z) b!"w"

/-- `ZeroCiphertextProof::verify`, in the Rust order; returns the advanced transcript. -/
def verify (t : State) (P : Point) (ct : Ciphertext) (pf : Proof) : Except Error State :=
  if P = 0 ∨ ct.commitment = 0 ∨ ct.handle = 0 then .error .identityPoint else
  let t := zeroCiphertextSep (absorbCiphertext (absorbPoint t b!"pubkey" P) b!"ciphertext" ct)
  match validateAndAppendPoint' t b!"Y_P" pf.Y_P with
  | none => .error .transcript
  | some t =>
    let (t, c) := challengeScalar' (appendPoint' t b!"Y_D" pf.Y_D) b!"c"
    let (t, w) := challengeScalar' (appendScalar' t b!"z" pf.z) b!"w"
    if check P ct pf c w = 0 then .ok t else .error .algebraicRelation

/-- `ZeroCiphertextProof::new`, nonce `y` explicit. -/
def prove (t : State) (P : Point) (s : Scalar) (ct : Ciphertext) (y : Scalar) : Proof :=
  ⟨y • P, y • ct.handle, challengeC t P ct (y • P) (y • ct.handle) * s + y⟩

/-- The absorbed sequence over the input encodings; what the harness runs. -/
def wireState (t : State) (pubkeyBytes ctBytes ypBytes ydBytes zBytes : Bytes) : State :=
  absorbBytes t b!"pubkey" pubkeyBytes
  |> (absorbBytes · b!"ciphertext" ctBytes)
  |> zeroCiphertextSep
  |> (absorbBytes · b!"Y_P" ypBytes)
  |> (absorbBytes · b!"Y_D" ydBytes)
  |> (recordChallenge · b!"c")
  |> (absorbBytes · b!"z" zBytes)
  |> (recordChallenge · b!"w")

/-- The harness tests the definition the theorems use. -/
theorem wireState_eq (t : State) (P : Point) (ct : Ciphertext) (pf : Proof) :
    wireState t (pointBytes P) ct.toBytes (pointBytes pf.Y_P) (pointBytes pf.Y_D)
        (scalarBytes pf.z) = (challengeW t P ct pf.Y_P pf.Y_D pf.z).1 :=
  rfl

/-- **A2.3 correctness**: accepted iff the identity guards pass and the batched equation
    holds at the transcript-derived challenges. Definitional in content - it pins the guard
    set as exactly these four and carries no algebra; `completeness` is what has content. -/
theorem verify_accepts_iff (t : State) (P : Point) (ct : Ciphertext) (pf : Proof) :
    (∃ t', verify t P ct pf = .ok t') ↔
      P ≠ 0 ∧ ct.commitment ≠ 0 ∧ ct.handle ≠ 0 ∧ pf.Y_P ≠ 0 ∧
      check P ct pf (challengeC t P ct pf.Y_P pf.Y_D) (challengeW t P ct pf.Y_P pf.Y_D pf.z).2 = 0 := by
  simp only [verify, validateAndAppendPoint'_eq, challengeC, challengeW, stateC,
    challengeScalar', challengeScalar, squeeze]
  split_ifs <;> first | tauto | simp_all [ite_eq_iff]

/-- **A2.3 completeness**: an honest proof for a ciphertext of `0` is accepted. Side
    conditions are the guards: `r = 0` gives `C = 0`, `y = 0` gives `Y_P = 0`. -/
theorem completeness {P : Point} {s : Scalar} (hk : IsKeypair P s) {r y : Scalar}
    (hr : r ≠ 0) (hy : y ≠ 0) (t : State) :
    ∃ t', verify t P (encryptWith P 0 r) (prove t P s (encryptWith P 0 r) y) = .ok t' := by
  have hP := hk.pubkey_ne_zero
  rw [verify_accepts_iff]
  refine ⟨hP, ?_, ?_, ?_, ?_⟩ <;> simp [check, prove, encryptWith, Pedersen.commit, hr, hy, hP,
    H_ne_zero, add_smul, mul_smul, smul_comm s r P, hk.2]

end ZkSdk.Sigma.ZeroCiphertext
