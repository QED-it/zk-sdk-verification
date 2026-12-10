-- A2.1 differential test, Lean half: the spec's `verify` on `vectors.txt`, run on the points'
-- encodings since points are axioms (`transcript_eq`, `verify_iff`: these are the spec's).
-- Per vector: the transcript, then the outcome, or the batched check's terms, evaluated by dalek
-- (`msm.rs`). The challenges `c` and `w` are merlin's bytes, carried by the vectors.
import ZkSdk.Spec.Sigma.CiphertextCommitmentEquality
import DiffTest
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.CiphertextCommitmentEquality

/-! ### The spec on encodings -/

/-- `inputGuard` on the encodings `x` of `X`: no `x i` encodes the identity (32 zero bytes). -/
def inputGuardE (x : Fin 4 → Bytes) : Bool := decide (∀ i, x i ≠ cpBytes compressedZero)

/-- `commitmentGuard` on the encodings `y` of `Y`: no `y i` encodes the identity. -/
def commitmentGuardE (y : Fin 3 → Bytes) : Bool := decide (∀ i, y i ≠ cpBytes compressedZero)

/-- The transcript `verify` reaches from `t`, on the encodings `x` of `X` and `y` of `Y`, and the
    responses `z`: the instance (`absorbContext`), then `challengeCAndW`'s, each challenge's state
    `appendChallenge` (`challengeScalar`'s, whose scalar is `oracle`'s). -/
def transcript (t : State) (x : Fin 4 → Bytes) (y : Fin 3 → Bytes) (z : ScalarVec 3) : State :=
  let t := context.entries.foldl (fun t e => absorb t e.1 (e.2.flatMap x)) t
  let t := appendDomSep t Transcript.ciphertextCommitmentEquality
  let t := (List.finRange 3).foldl
    (fun t i => absorb t (![b!"Y_0", b!"Y_1", b!"Y_2"] i) (y i)) t
  let t := appendChallenge t b!"c" wideLen
  let t := (List.finRange 3).foldl
    (fun t j => appendScalar t (![b!"z_s", b!"z_x", b!"z_r"] j) (z j)) t
  appendChallenge t b!"w" wideLen

/-- A point of the batched check: `X i`, `Y i`, `G` or `H`. -/
inductive Atom
  | X (i : Fin 4)
  | Y (i : Fin 3)
  | G
  | H

/-- The batched check's terms, in the sdk's `msm` order. -/
def msmTerms (c w : Scalar) (z : ScalarVec 3) : List (Scalar × Atom) :=
  [(z 0, .X 0), (-c, .H), (-1, .Y 0),
    (w * z 1, .G), (w * z 0, .X 2), (-w * c, .X 1), (-w, .Y 1),
    (w * w * z 1, .G), (w * w * z 2, .H), (-w * w * c, .X 3), (-w * w, .Y 2)]

/-- The point an atom names. -/
noncomputable def Atom.point (X : PointVec 4) (Y : PointVec 3) : Atom → Point
  | .X i => X i
  | .Y i => Y i
  | .G => Curve.G
  | .H => Curve.H

theorem transcript_eq (t : State) (X : PointVec 4) (π : Proof 3 3) :
    transcript t (fun i => pointBytes (X i)) (fun i => pointBytes (π.Y i)) π.z =
      (protocol.challengeCAndW (absorbContext context X t) π.Y π.z).2.2 := rfl

/-- The spec's `verify` is the guards on the encodings (`inputGuardE`, `commitmentGuardE`), then
    the sum of `msmTerms`, on the points the atoms name, at the challenges `c` and `w`. -/
theorem verify_iff (t : State) (X : PointVec 4) (π : Proof 3 3) :
    verify t X π ↔
      inputGuardE (fun i => pointBytes (X i)) ∧ commitmentGuardE (fun i => pointBytes (π.Y i)) ∧
      let (c, w, _) := protocol.challengeCAndW (absorbContext context X t) π.Y π.z
      ((msmTerms c w π.z).map fun (a, p) => a • p.point X π.Y).sum = (0 : Point) := by
  have h (P : Point) : pointBytes P ≠ cpBytes compressedZero ↔ P ≠ 0 := by
    rw [ne_eq, ne_eq, ← isIdentity_compress]
    simp [pointBytes, isIdentity, CompressedPoint.ext_iff, cpBytes]
  have hmsm (c w : Scalar) : ((msmTerms c w π.z).map fun (a, p) => a • p.point X π.Y).sum =
      batch w (protocol.lhs X π.z - (c • protocol.rhs X + π.Y)) := by
    simp [msmTerms, Atom.point, batch, protocol, Fin.sum_univ_three, Matrix.vecHead,
      Matrix.vecTail]
    module
  simp [verify, inputGuard, commitmentGuard, Protocol.verify, inputGuardE, commitmentGuardE,
    Fin.forall_fin_succ, h, hmsm]

/-! ### The test -/

/-- Hex digits, two per byte, as `hex` prints them. -/
def unhex : List Char → Bytes
  | a :: b :: r =>
    let d (c : Char) := if c.isDigit then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
    (16 * d a + d b).toUInt8 :: unhex r
  | _ => []

/-- A scalar from its canonical 32 bytes (`Scalar::from_canonical_bytes`), `none` if they are not
    canonical: the sdk's `from_bytes` rejects the proof. -/
def scalar (b : Bytes) : Option Scalar :=
  if leNat b < ell then some (leNat b : ZMod ell) else none

/-- `encode`'s ops, each PRF with the bytes merlin squeezed (`prfs`, in order). -/
def fmt (prfs : List Bytes) : List StrobeOp → List String
  | .metaAD d :: r => s!"meta-AD : {hex d}" :: fmt prfs r
  | .ad d :: r => s!"AD : {hex d}" :: fmt prfs r
  | .prf _ :: r => s!"PRF: {hex (prfs.headD [])}" :: fmt prfs.tail r
  | [] => []

-- Per vector: `P`, `C ‖ D`, `C'`, the proof `Y_0, Y_1, Y_2, z_s, z_x, z_r`, then the bytes of `c`
-- and `w`.
#eval show IO Unit from do
  let vectors ← IO.FS.readFile "tests/difftest/a2_1/vectors.txt"
  for line in vectors.splitOn "\n" do
    let fields := line.splitOn " "
    if fields.length != 7 then continue
    let b := fun (i : Nat) => unhex (fields.getD i "").toList
    IO.println s!"vector {fields.getD 0 ""}"
    let x : Fin 4 → Bytes := ![b 1, (b 2).take 32, (b 2).drop 32, b 3]
    let chunk := fun (i : Nat) => ((b 4).drop (32 * i)).take 32
    let y : Fin 3 → Bytes := fun i => chunk i
    let t := newZkElgamal b!"ciphertext-commitment-equality-instruction"
    -- Rejected before any absorption: prints the initial transcript, then the outcome.
    let rejectBeforeAbsorbing := fun (outcome : String) => do
      for s in fmt [] (encode t) do IO.println s
      IO.println outcome
    match scalar (chunk 3), scalar (chunk 4), scalar (chunk 5) with
    | some z_s, some z_x, some z_r =>
      if !inputGuardE x then rejectBeforeAbsorbing "input guard"
      -- The sdk absorbs `Y_i` before checking `Y_{i+1}`: its transcript here is not the spec's.
      else if !commitmentGuardE y then IO.println "commitment guard"
      else
        for s in fmt [b 5, b 6] (encode (transcript t x y ![z_s, z_x, z_r])) do IO.println s
        let name : Atom → String
          | .X i => hex (x i) | .Y i => hex (y i) | .G => "G" | .H => "H"
        for (a, p) in msmTerms (ofBytesWide (b 5)) (ofBytesWide (b 6)) ![z_s, z_x, z_r] do
          IO.println s!"msm {hex (scalarBytes a)} {name p}"
    | _, _, _ => rejectBeforeAbsorbing "deserialization"
