-- A2.1 differential test, Lean half: the spec's `verify` on `vectors.txt`, run on the points'
-- encodings (`transcript_eq`, `verify_iff`), with merlin's challenges from the vectors.
import ZkSdk.Spec.Sigma.CiphertextCommitmentEquality
import DiffTest
set_option autoImplicit false
open ZkSdk ZkSdk.Curve ZkSdk.Transcript ZkSdk.Sigma ZkSdk.CiphertextCommitmentEquality

/-! ### The spec on encodings -/

/-- A guard on encodings: no `v i` encodes the identity (32 zero bytes). -/
def noIdentity {n : ℕ} (v : Fin n → Bytes) : Bool := decide (∀ i, v i ≠ cpBytes compressedZero)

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

/-- The batched check's terms on the points `X`, `Y`, `G`, `H`, in the sdk's `msm` order. -/
def msmTerms {α : Type} (X : Fin 4 → α) (Y : Fin 3 → α) (G H : α) (c w : Scalar)
    (z : ScalarVec 3) : List (Scalar × α) :=
  [(z 0, X 0), (-c, H), (-1, Y 0),
    (w * z 1, G), (w * z 0, X 2), (-w * c, X 1), (-w, Y 1),
    (w * w * z 1, G), (w * w * z 2, H), (-w * w * c, X 3), (-w * w, Y 2)]

theorem transcript_eq (t : State) (X : PointVec 4) (π : Proof 3 3) :
    transcript t (fun i => pointBytes (X i)) (fun i => pointBytes (π.Y i)) π.z =
      (protocol.challengeCAndW (absorbContext context X t) π.Y π.z).2.2 := rfl

/-- The spec's `verify` is the guards on the encodings, then the sum of `msmTerms` at the
    challenges `c` and `w`. -/
theorem verify_iff (t : State) (X : PointVec 4) (π : Proof 3 3) :
    verify t X π ↔
      noIdentity (fun i => pointBytes (X i)) ∧ noIdentity (fun i => pointBytes (π.Y i)) ∧
      let (c, w, _) := protocol.challengeCAndW (absorbContext context X t) π.Y π.z
      ((msmTerms X π.Y G H c w π.z).map fun (a, p) => a • p).sum = (0 : Point) := by
  have h (P : Point) : pointBytes P ≠ cpBytes compressedZero ↔ P ≠ 0 := by
    rw [ne_eq, ne_eq, ← isIdentity_compress]
    simp [pointBytes, isIdentity, CompressedPoint.ext_iff, cpBytes]
  have hmsm (c w : Scalar) : ((msmTerms X π.Y G H c w π.z).map fun (a, p) => a • p).sum =
      batch w (protocol.lhs X π.z - (c • protocol.rhs X + π.Y)) := by
    simp [msmTerms, batch, protocol, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
    module
  simp [verify, inputGuard, commitmentGuard, Protocol.verify, noIdentity, Fin.forall_fin_succ, h,
    hmsm]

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

-- Per vector: the transcript, then the outcome or the batched check's terms, which `msm.rs`
-- evaluates.
#eval show IO Unit from do
  for line in (← IO.FS.readFile "tests/difftest/a2_1/vectors.txt").splitOn "\n" do
    let [name, p, ct, cm, proof, c, w] := line.splitOn " " | continue
    -- `P, C, D, C', Y_0, Y_1, Y_2, z_s, z_x, z_r`
    let chunk (i : Nat) := ((unhex (p ++ ct ++ cm ++ proof).toList).drop (32 * i)).take 32
    let (x, y) : (Fin 4 → Bytes) × (Fin 3 → Bytes) := (fun i => chunk i, fun i => chunk (4 + i))
    let (c, w) := (unhex c.toList, unhex w.toList)
    let t := newZkElgamal b!"ciphertext-commitment-equality-instruction"
    let (ops, out) := match scalar (chunk 7), scalar (chunk 8), scalar (chunk 9) with
      | some z_s, some z_x, some z_r =>
        if !noIdentity x then (fmt [] (encode t), ["input guard"])
        -- The sdk absorbs `Y_i` before checking `Y_{i+1}`: its transcript is not the spec's.
        else if !noIdentity y then ([], ["commitment guard"])
        else
          let z := ![z_s, z_x, z_r]
          (fmt [c, w] (encode (transcript t x y z)),
            (msmTerms (hex ∘ x) (hex ∘ y) "G" "H" (ofBytesWide c) (ofBytesWide w) z).map
              fun (a, p) => s!"msm {hex (scalarBytes a)} {p}")
      | _, _, _ => (fmt [] (encode t), ["deserialization"])
    for s in s!"vector {name}" :: ops ++ out do IO.println s
