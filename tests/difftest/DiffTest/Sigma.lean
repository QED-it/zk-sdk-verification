-- The sigma tests' shared Lean half: a spec's `verify` on `sigma.rs`'s vectors, on the points'
-- encodings (points are axioms) and merlin's challenges.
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

/-- `msm` on a batched check's terms (dalek evaluates them: `msm.rs`). -/
noncomputable def evalMsm (terms : List (Scalar × Point)) : Point :=
  msm (terms.map (·.1)) (terms.map (·.2))

/-- `challengeC`'s transcript on the encodings `x` of `X` and `y` of `Y`, each challenge's state
    `appendChallenge` (its scalar is `oracle`'s). `after` steps between the instance and the
    separator: A2.6 draws `t`, A2.7 absorbs its cap. -/
def transcriptC {n k m : ℕ} (ctx : Context n) (labels : Labels k m) (t : State)
    (x : Fin n → Bytes) (y : Fin m → Bytes) (after : State → State := id) : State :=
  let t := ctx.entries.foldl (fun t e => absorb t e.1 (e.2.flatMap x)) t
  let t := appendDomSep (after t) labels.sep
  let t := match labels.handles with
    | none => t
    | some h => absorbU64 t handlesLabel h
  let t := (List.finRange m).foldl (fun t i => absorb t (labels.commitmentLabels i) (y i)) t
  appendChallenge t b!"c" wideLen

theorem transcriptC_eq {n k m : ℕ} (P : Protocol n k m) (ctx : Context n) (t : State)
    (X : PointVec n) (Y : PointVec m) (after : State → State) :
    transcriptC ctx P.toLabels t (fun i => pointBytes (X i)) (fun i => pointBytes (Y i)) after =
      (P.challengeC (after (absorbContext ctx X t)) Y).2 := rfl

/-- The transcript `challengeCAndW` reaches: `transcriptC`, then the responses `z` and `w`. -/
def transcript {n k m : ℕ} (ctx : Context n) (labels : Labels k m) (t : State) (x : Fin n → Bytes)
    (y : Fin m → Bytes) (z : ScalarVec k) (after : State → State := id) : State :=
  let t := transcriptC ctx labels t x y after
  let t := (List.finRange k).foldl (fun t j => appendScalar t (labels.responseLabels j) (z j)) t
  appendChallenge t b!"w" wideLen

theorem transcript_eq {n k m : ℕ} (P : Protocol n k m) (ctx : Context n) (t : State)
    (X : PointVec n) (π : Proof k m) (after : State → State) :
    transcript ctx P.toLabels t (fun i => pointBytes (X i)) (fun i => pointBytes (π.Y i)) π.z
      after = (P.challengeCAndW (after (absorbContext ctx X t)) π.Y π.z).2.2 := rfl

/-- The 32-byte chunk `i` of a vector's data. -/
def chunk (data : Bytes) (i : ℕ) : Bytes := (data.drop (32 * i)).take 32

/-- A vector's rejection before the batched check, if any: a non-canonical `z` (`from_bytes`),
    or the identity in `input` or `commitment`. -/
def guards (z input commitment : List Bytes) : Except String Unit :=
  if z.any (ell ≤ leNat ·) then .error "deserialization"
  else if !noIdentity input then .error "input guard"
  else if !noIdentity commitment then .error "commitment guard"
  else .ok ()

/-- Runs `target/<test>.vectors` (per line a name, the data, the challenges, in hex), printing
    per vector `run`'s rejection, or its transcript and batched-check terms (for `msm.rs`). -/
def runVectors (test : String)
    (run : Bytes → (ℕ → Scalar) → Except String (State × List (Scalar × String))) : IO Unit := do
  for line in (← IO.FS.readFile s!"tests/difftest/target/{test}.vectors").splitOn "\n" do
    let name :: data :: prfs := line.splitOn " " | continue
    let prfs := prfs.map (unhex ·.toList)
    IO.println s!"vector {name}"
    match run (unhex data.toList) (ofBytesWide <| prfs.getD · []) with
    | .error reason => IO.println s!"reject: {reason}"
    | .ok (t, terms) =>
      for s in fmt prfs (encode t) ++ terms.map fun (a, p) => s!"msm {hex (scalarBytes a)} {p}" do
        IO.println s

/-- `runVectors` on a `Protocol`'s spec, the data's chunks `X` (`X i` at `x i`), `Y`, `z`. A
    vector passing `guards` on `guardIdx` gives its transcript from `newZkElgamal label` and
    `terms` at the challenges: `t` if `batch` (A2.6's draw after the instance), `c`, and `w`
    unless `drawsW := false` (A2.8 stops at `c`). -/
def batchedSigmaTest {n k m : ℕ} (test : String) (ctx : Context n) (labels : Labels k m)
    (label : Label) (guardIdx : List (Fin n) × List (Fin m))
    (terms : (Fin n → String) → (Fin m → String) → Scalar → Scalar → Scalar → ScalarVec k →
      List (Scalar × String)) (x : Fin n → ℕ := (↑)) (drawsW : Bool := true)
    (batch : Option (State → State) := none) : IO Unit :=
  runVectors test fun data ch => do
    let (X, Y, z) := (chunk data ∘ x, fun i : Fin m => chunk data (n + i),
      fun j : Fin k => chunk data (n + m + j))
    guards (List.ofFn z) (guardIdx.1.map X) (guardIdx.2.map Y)
    let z := ofBytesWide ∘ z
    let (τ, c, w) := if batch.isSome then (ch 0, ch 1, ch 2) else (0, ch 0, ch 1)
    let t := if drawsW then transcript ctx labels (newZkElgamal label) X Y z (batch.getD id)
      else transcriptC ctx labels (newZkElgamal label) X Y (batch.getD id)
    return (t, terms (hex ∘ X) (hex ∘ Y) τ c w z)

/-- `batchedSigmaTest` for a verifier that is not batched: no `t`. -/
def sigmaTest {n k m : ℕ} (test : String) (ctx : Context n) (labels : Labels k m) (label : Label)
    (guardIdx : List (Fin n) × List (Fin m))
    (terms : (Fin n → String) → (Fin m → String) → Scalar → Scalar → ScalarVec k →
      List (Scalar × String)) (x : Fin n → ℕ := (↑)) (drawsW : Bool := true) : IO Unit :=
  batchedSigmaTest test ctx labels label guardIdx (fun X Y _ => terms X Y) x drawsW
