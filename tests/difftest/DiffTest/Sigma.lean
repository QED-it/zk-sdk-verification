-- The sigma tests' Lean half, shared: a spec's `verify` on a test's `vectors.txt`, run on the
-- points' encodings since points are axioms, with merlin's challenges from the vectors.
import ZkSdk.Spec.Sigma.Protocol
import DiffTest
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma

/-- A guard on encodings: none is the identity's (32 zero bytes). -/
def noIdentity (l : List Bytes) : Bool := l.all (· != cpBytes compressedZero)

theorem noIdentity_iff (l : List Point) : noIdentity (l.map pointBytes) ↔ ∀ P ∈ l, P ≠ 0 := by
  have h (P : Point) : pointBytes P ≠ cpBytes compressedZero ↔ P ≠ 0 := by
    rw [ne_eq, ne_eq, ← isIdentity_compress]
    simp [pointBytes, isIdentity, CompressedPoint.ext_iff, cpBytes]
  simp [noIdentity, h]

/-- What a transcript reads of a protocol: `sep`, `handles`, `commitmentLabels` and
    `responseLabels`. A test states its protocol's, since a `Protocol` is not computable. -/
abbrev Labels (k m : ℕ) := Bytes × Option ℕ × (Fin m → Label) × (Fin k → Label)

/-- `P`'s `Labels`. -/
def ZkSdk.Sigma.Protocol.labels {n k m : ℕ} (P : Protocol n k m) : Labels k m :=
  (P.sep, P.handles, P.commitmentLabels, P.responseLabels)

/-- `msm` on a batched check's terms, each a scalar and a point (evaluated by dalek, `msm.rs`). -/
noncomputable def evalMsm (terms : List (Scalar × Point)) : Point :=
  msm (terms.map (·.1)) (terms.map (·.2))

/-- The transcript `challengeC` reaches after `ctx`'s instance, on the encodings `x` of `X` and
    `y` of `Y`: each challenge's state is `appendChallenge` (`challengeScalar`'s, whose scalar is
    `oracle`'s). A batched verifier (A2.6) adds its separator `batch`, then draws `t`, before the
    protocol's separator. -/
def transcriptC {n k m : ℕ} (ctx : Context n) (labels : Labels k m) (t : State)
    (x : Fin n → Bytes) (y : Fin m → Bytes) (batch : Option (State → State) := none) : State :=
  let (sep, handles, commitmentLabels, _) := labels
  let t := ctx.entries.foldl (fun t e => absorb t e.1 (e.2.flatMap x)) t
  let t := match batch with
    | none => t
    | some batchSep => appendChallenge (batchSep t) b!"t" wideLen
  let t := appendDomSep t sep
  let t := match handles with
    | none => t
    | some h => absorbU64 t handlesLabel h
  let t := (List.finRange m).foldl (fun t i => absorb t (commitmentLabels i) (y i)) t
  appendChallenge t b!"c" wideLen

theorem transcriptC_eq {n k m : ℕ} (P : Protocol n k m) (ctx : Context n) (t : State)
    (X : PointVec n) (Y : PointVec m) :
    transcriptC ctx P.labels t (fun i => pointBytes (X i)) (fun i => pointBytes (Y i)) =
      (P.challengeC (absorbContext ctx X t) Y).2 := rfl

/-- The transcript `challengeCAndW` reaches: `transcriptC`, then the responses `z` and `w`. -/
def transcript {n k m : ℕ} (ctx : Context n) (labels : Labels k m) (t : State) (x : Fin n → Bytes)
    (y : Fin m → Bytes) (z : ScalarVec k) (batch : Option (State → State) := none) : State :=
  let (_, _, _, responseLabels) := labels
  let t := transcriptC ctx labels t x y batch
  let t := (List.finRange k).foldl (fun t j => appendScalar t (responseLabels j) (z j)) t
  appendChallenge t b!"w" wideLen

theorem transcript_eq {n k m : ℕ} (P : Protocol n k m) (ctx : Context n) (t : State)
    (X : PointVec n) (π : Proof k m) :
    transcript ctx P.labels t (fun i => pointBytes (X i)) (fun i => pointBytes (π.Y i)) π.z =
      (P.challengeCAndW (absorbContext ctx X t) π.Y π.z).2.2 := rfl

/-- `transcript_eq` for a batched verifier: after the instance, its separator `batchSep`, then
    the challenge `t` (A2.6's `challengeT`). -/
theorem transcript_batch_eq {n k m : ℕ} (P : Protocol n k m) (ctx : Context n) (t : State)
    (X : PointVec n) (π : Proof k m) (batchSep : State → State) :
    transcript ctx P.labels t (fun i => pointBytes (X i)) (fun i => pointBytes (π.Y i)) π.z
        (some batchSep) =
      (P.challengeCAndW (challengeScalar (batchSep (absorbContext ctx X t)) b!"t").2 π.Y
        π.z).2.2 := rfl

/-- Runs `<test>/vectors.txt`: per line a name, the proof data in hex, then each challenge's
    bytes. The data's 32-byte chunks are `X` (`X i` is chunk `x i`), then `Y`, then `z`. Per
    vector: `reject: deserialization` if a `z` is not canonical (the sdk's `from_bytes`),
    `reject: input guard` or `reject: commitment guard` if an `X i` of `input` or a `Y i` of
    `commitment` is the identity; else the transcript from `newZkElgamal label`, and `terms` at
    the challenges, for `msm.rs`. The transcript absorbs `z` and draws `w`, except for A2.8
    (`drawsW := false`), whose sdk verifier has one constraint and stops at `c`
    (`transcriptC_eq`). A batched verifier (A2.6, `batch`) first draws `t`, which `terms` takes
    before `c` and `w` (`transcript_batch_eq`). -/
def batchedSigmaTest {n k m : ℕ} (test : String) (ctx : Context n) (labels : Labels k m)
    (label : Label) (input : List (Fin n)) (commitment : List (Fin m))
    (terms : (Fin n → String) → (Fin m → String) → Scalar → Scalar → Scalar → ScalarVec k →
      List (Scalar × String)) (x : Fin n → ℕ := (↑)) (drawsW : Bool := true)
    (batch : Option (State → State) := none) : IO Unit := do
  for line in (← IO.FS.readFile s!"tests/difftest/{test}/vectors.txt").splitOn "\n" do
    let name :: data :: prfs := line.splitOn " " | continue
    let chunk (i : ℕ) := ((unhex data.toList).drop (32 * i)).take 32
    let (X, Y, z) := (chunk ∘ x, fun i : Fin m => chunk (n + i), fun j : Fin k => chunk (n + m + j))
    let prfs := prfs.map (unhex ·.toList)
    IO.println s!"vector {name}"
    if (List.finRange k).any fun j => ell ≤ leNat (z j) then IO.println "reject: deserialization"
    else if !noIdentity (input.map X) then IO.println "reject: input guard"
    else if !noIdentity (commitment.map Y) then IO.println "reject: commitment guard"
    else
      let z := ofBytesWide ∘ z
      -- The challenges: `t` if batched, then `c` and `w`.
      let τ := if batch.isSome then ofBytesWide (prfs.getD 0 []) else 0
      let i := if batch.isSome then 1 else 0
      let (c, w) := (ofBytesWide (prfs.getD i []), ofBytesWide (prfs.getD (i + 1) []))
      let t := if drawsW then transcript ctx labels (newZkElgamal label) X Y z batch
        else transcriptC ctx labels (newZkElgamal label) X Y batch
      for s in fmt prfs (encode t) ++ (terms (hex ∘ X) (hex ∘ Y) τ c w z).map fun (a, p) =>
          s!"msm {hex (scalarBytes a)} {p}" do
        IO.println s

/-- `batchedSigmaTest` for a verifier that is not batched: no `t`, which `terms` does not take. -/
def sigmaTest {n k m : ℕ} (test : String) (ctx : Context n) (labels : Labels k m) (label : Label)
    (input : List (Fin n)) (commitment : List (Fin m))
    (terms : (Fin n → String) → (Fin m → String) → Scalar → Scalar → ScalarVec k →
      List (Scalar × String)) (x : Fin n → ℕ := (↑)) (drawsW : Bool := true) : IO Unit :=
  batchedSigmaTest test ctx labels label input commitment (fun X Y _ => terms X Y) x drawsW
