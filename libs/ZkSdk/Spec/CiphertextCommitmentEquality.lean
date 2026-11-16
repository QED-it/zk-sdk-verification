/-
`Spec/CiphertextCommitmentEquality.lean` - A2.1, statements only. Target:
`CiphertextCommitmentEquality` (`scopes/ZkSdk.toml`). Source:
`zk-sdk/src/sigma_proofs/ciphertext_commitment_equality.rs`.

The proof shows that a twisted ElGamal ciphertext `(C, D)` under pubkey `P` and a Pedersen
commitment `C'` hold the same amount `x`. The prover knows the secret key `s` of `P` and the
commitment's opening `r`. Since `C - s·D = x·G` (`ElGamal.decrypt`), the relations are

    s·P = H,    x·G + s·D = C,    x·G + r·H = C'.

The prover commits to nonces `yₛ, yₓ, yᵣ` with one point per relation,

    Y₀ = yₛ·P,    Y₁ = yₓ·G + yₛ·D,    Y₂ = yₓ·G + yᵣ·H,

takes the challenge `c`, and answers `zₛ = c·s + yₛ`, `zₓ = c·x + yₓ`, `zᵣ = c·r + yᵣ`. The
verifier checks each relation against its commitment (`Equations`):

    zₛ·P = c·H + Y₀,    zₓ·G + zₛ·D = c·C + Y₁,    zₓ·G + zᵣ·H = c·C' + Y₂.

A2.1 is `Completeness`, `BatchedOfAccepts` and `AcceptsOfBatched`, with
`Sigma.BatchRootBound`. `Accepts` is the documented verifier, `AcceptsBatched` the sdk's batched
form of it; the bridge (not yet written) will show `verify` accepts exactly when
`AcceptsBatched` holds.
-/
import ZkSdk.Spec.Sigma

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.CiphertextCommitmentEquality

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- What the proof is about: pubkey `P`, ciphertext `(C, D)` and commitment `C'`. -/
structure Instance where
  pubkey : Point
  ciphertext : Ciphertext
  commitment : Point

/-- The proof as it arrives: the three nonce commitments, encoded, and the three responses. -/
structure Proof where
  Y0 : CompressedPoint
  Y1 : CompressedPoint
  Y2 : CompressedPoint
  zs : Scalar
  zx : Scalar
  zr : Scalar

/-- The input guard: no input point is the identity. -/
def InputsValid (st : Instance) : Prop :=
  st.pubkey ≠ 0 ∧ st.ciphertext.commitment ≠ 0 ∧ st.ciphertext.handle ≠ 0 ∧ st.commitment ≠ 0

/-! ### Transcript -/

/-- The transcript before the nonce commitments: the instance, under the labels `pubkey`,
    `ciphertext` and `commitment`, then the proof's domain separator. Prover and verifier
    both start here, so `c` and `w` are bound to the instance. -/
def context (t : State) (st : Instance) : State :=
  ciphertextCommitmentEqualitySep <|
    absorb (absorb (absorb t b!"pubkey" (pointBytes st.pubkey))
      b!"ciphertext" (ciphertextBytes st.ciphertext))
      b!"commitment" (pointBytes st.commitment)

/-- The verifier's transcript: `context`, then each `Yᵢ`, rejecting the identity encoding
    (`none`, A1.7), the challenge `c`, the three responses, and the challenge `w`. Returns
    `c`, `w` and the final state. -/
def challenges (t : State) (st : Instance) (π : Proof) : Option (Scalar × Scalar × State) := do
  let t ← validateAndAppendPoint (context t st) b!"Y_0" π.Y0
  let t ← validateAndAppendPoint t b!"Y_1" π.Y1
  let t ← validateAndAppendPoint t b!"Y_2" π.Y2
  let (c, t) := challengeScalar t b!"c"
  let t := appendScalar (appendScalar (appendScalar t b!"z_s" π.zs) b!"z_x" π.zx) b!"z_r" π.zr
  let (w, t) := challengeScalar t b!"w"
  pure (c, w, t)

/-! ### The verifier -/

/-- The three verification equations, at the decoded nonce commitments and the challenge. -/
def Equations (st : Instance) (π : Proof) (Y₀ Y₁ Y₂ : Point) (c : Scalar) : Prop :=
  π.zs • st.pubkey = c • H + Y₀ ∧
  π.zx • G + π.zs • st.ciphertext.handle = c • st.ciphertext.commitment + Y₁ ∧
  π.zx • G + π.zr • H = c • st.commitment + Y₂

/-- `Equations`, each as left side minus right side: they hold iff every entry is `0`. -/
def residuals (st : Instance) (π : Proof) (Y₀ Y₁ Y₂ : Point) (c : Scalar) : List Point :=
  [π.zs • st.pubkey - (c • H + Y₀),
   π.zx • G + π.zs • st.ciphertext.handle - (c • st.ciphertext.commitment + Y₁),
   π.zx • G + π.zr • H - (c • st.commitment + Y₂)]

/-- The documented verifier: the input guard, the transcript (which rejects an identity
    `Yᵢ`), every `Yᵢ` decodes, and `Equations` hold at the transcript's `c`. -/
def Accepts (t : State) (st : Instance) (π : Proof) : Prop :=
  InputsValid st ∧
    ∃ c w t' Y₀ Y₁ Y₂, challenges t st π = some (c, w, t') ∧
      decompress π.Y0 = some Y₀ ∧ decompress π.Y1 = some Y₁ ∧ decompress π.Y2 = some Y₂ ∧
      Equations st π Y₀ Y₁ Y₂ c

/-- The sdk's verifier: `Accepts`, with the three equations checked as one batched equation
    at the transcript's `w` (`Sigma.batch`). -/
def AcceptsBatched (t : State) (st : Instance) (π : Proof) : Prop :=
  InputsValid st ∧
    ∃ c w t' Y₀ Y₁ Y₂, challenges t st π = some (c, w, t') ∧
      decompress π.Y0 = some Y₀ ∧ decompress π.Y1 = some Y₁ ∧ decompress π.Y2 = some Y₂ ∧
      batch w (residuals st π Y₀ Y₁ Y₂ c) = 0

/-! ### The honest prover -/

/-- The honest proof, from the secret key `s`, the amount `x`, the commitment opening `r` and
    the nonces `yₛ, yₓ, yᵣ`. -/
def prove (t : State) (st : Instance) (s x r yₛ yₓ yᵣ : Scalar) : Proof :=
  let Y0 := compress (yₛ • st.pubkey)
  let Y1 := compress (yₓ • G + yₛ • st.ciphertext.handle)
  let Y2 := compress (yₓ • G + yᵣ • H)
  let t := appendPoint (appendPoint (appendPoint (context t st) b!"Y_0" Y0) b!"Y_1" Y1)
    b!"Y_2" Y2
  let c := (challengeScalar t b!"c").1
  ⟨Y0, Y1, Y2, c * s + yₛ, c * x + yₓ, c * r + yᵣ⟩

/-! ### A2.1 -/

/-- A2.1, completeness: for a well-formed keypair `(P, s)`, a ciphertext of `x` under `P`, and
    a commitment to `x`, the honest proof is accepted. Assumed: the inputs pass the guard, and
    no nonce commitment is the identity (a nonce choice the sdk's verifier also rejects). With
    `BatchedOfAccepts`, the sdk's batched check accepts it too. -/
def Completeness : Prop :=
  ∀ (t : State) (kp : Keypair) (x rₑ r yₛ yₓ yᵣ : Scalar), IsKeypair kp →
    let st : Instance := ⟨kp.publicKey, encrypt kp.publicKey x rₑ, commit x r⟩
    InputsValid st →
    yₛ • st.pubkey ≠ 0 → yₓ • G + yₛ • st.ciphertext.handle ≠ 0 → yₓ • G + yᵣ • H ≠ 0 →
    Accepts t st (prove t st kp.privateKey x r yₛ yₓ yᵣ)

/-- A2.1, batching accepts what the documented verifier accepts. -/
def BatchedOfAccepts : Prop :=
  ∀ (t : State) (st : Instance) (π : Proof), Accepts t st π → AcceptsBatched t st π

/-- A2.1, batching rejects what the documented verifier rejects, unless `w` is a root of the
    nonzero residual polynomial: by `Sigma.BatchRootBound`, at most 2 of the `ℓ` scalars.
    It follows from the definitions by cases (every residual is `0`, or one is not); the
    content is `Sigma.BatchRootBound`, and that the residuals are fixed before `w` is drawn. -/
def AcceptsOfBatched : Prop :=
  ∀ (t : State) (st : Instance) (π : Proof), AcceptsBatched t st π →
    Accepts t st π ∨
      ∃ c w t' Y₀ Y₁ Y₂, challenges t st π = some (c, w, t') ∧
        decompress π.Y0 = some Y₀ ∧ decompress π.Y1 = some Y₁ ∧ decompress π.Y2 = some Y₂ ∧
        (∃ E ∈ residuals st π Y₀ Y₁ Y₂ c, E ≠ 0) ∧ batch w (residuals st π Y₀ Y₁ Y₂ c) = 0

end ZkSdk.CiphertextCommitmentEquality
