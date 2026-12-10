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

/-- The transcript `challengeCAndW` reaches after `ctx`'s instance, on the encodings `x` of `X`
    and `y` of `Y`: each challenge's state is `appendChallenge` (`challengeScalar`'s, whose scalar
    is `oracle`'s). -/
def transcript {n k m : ℕ} (ctx : Context n) (labels : Labels k m) (t : State) (x : Fin n → Bytes)
    (y : Fin m → Bytes) (z : ScalarVec k) : State :=
  let (sep, handles, commitmentLabels, responseLabels) := labels
  let t := ctx.entries.foldl (fun t e => absorb t e.1 (e.2.flatMap x)) t
  let t := appendDomSep t sep
  let t := match handles with
    | none => t
    | some h => absorbU64 t handlesLabel h
  let t := (List.finRange m).foldl (fun t i => absorb t (commitmentLabels i) (y i)) t
  let t := appendChallenge t b!"c" wideLen
  let t := (List.finRange k).foldl (fun t j => appendScalar t (responseLabels j) (z j)) t
  appendChallenge t b!"w" wideLen

theorem transcript_eq {n k m : ℕ} (P : Protocol n k m) (ctx : Context n) (t : State)
    (X : PointVec n) (π : Proof k m) :
    transcript ctx (P.sep, P.handles, P.commitmentLabels, P.responseLabels) t
        (fun i => pointBytes (X i)) (fun i => pointBytes (π.Y i)) π.z =
      (P.challengeCAndW (absorbContext ctx X t) π.Y π.z).2.2 := rfl

/-- Runs `<test>/vectors.txt`: per line a name, the instance and the proof in hex, then each
    challenge's bytes. Per vector, on its 32-byte chunks: `deserialization` if one of `scalars` is
    not canonical (the sdk's `from_bytes`), `input guard` or `commitment guard` if one of `input`
    or `commitment` is the identity; else `spec`'s transcript and batched check's terms, on the
    chunks and the challenges, for `msm.rs`. -/
def sigmaTest (test : String) (scalars input commitment : List Nat)
    (spec : (Nat → Bytes) → (Nat → Scalar) → State × List (Scalar × String)) : IO Unit := do
  for line in (← IO.FS.readFile s!"tests/difftest/{test}/vectors.txt").splitOn "\n" do
    let name :: data :: prfs := line.splitOn " " | continue
    let chunk (i : Nat) := ((unhex data.toList).drop (32 * i)).take 32
    let prfs := prfs.map (unhex ·.toList)
    IO.println s!"vector {name}"
    if scalars.any fun i => ell ≤ leNat (chunk i) then IO.println "deserialization"
    else if !noIdentity (input.map chunk) then IO.println "input guard"
    else if !noIdentity (commitment.map chunk) then IO.println "commitment guard"
    else
      let (t, terms) := spec chunk fun i => ofBytesWide (prfs.getD i [])
      for s in fmt prfs (encode t) ++ terms.map fun (a, p) => s!"msm {hex (scalarBytes a)} {p}" do
        IO.println s
