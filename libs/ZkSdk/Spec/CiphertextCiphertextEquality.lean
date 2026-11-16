/-
`Spec/CiphertextCiphertextEquality.lean` - A2.2, statements only. Target:
`CiphertextCiphertextEquality` (`scopes/ZkSdk.toml`). Source:
`zk-sdk/src/sigma_proofs/ciphertext_ciphertext_equality.rs`.

The proof shows that two twisted ElGamal ciphertexts, `(C₁, D₁)` under pubkey `P₁` and
`(C₂, D₂)` under pubkey `P₂`, hold the same amount `x`. The prover knows the secret key `s` of
`P₁` and the opening `r` of the second ciphertext. Since `C₁ - s·D₁ = x·G`
(`ElGamal.decrypt`), the relations are

    s·P₁ = H,    x·G + s·D₁ = C₁,    x·G + r·H = C₂,    r·P₂ = D₂.

The prover commits to nonces `yₛ, yₓ, yᵣ` with one point per relation,

    Y₀ = yₛ·P₁,    Y₁ = yₓ·G + yₛ·D₁,    Y₂ = yₓ·G + yᵣ·H,    Y₃ = yᵣ·P₂,

takes the challenge `c`, and answers `zₛ = c·s + yₛ`, `zₓ = c·x + yₓ`, `zᵣ = c·r + yᵣ`. The
verifier checks each relation against its commitment (`Equations`):

    zₛ·P₁ = c·H + Y₀,    zₓ·G + zₛ·D₁ = c·C₁ + Y₁,    zₓ·G + zᵣ·H = c·C₂ + Y₂,
    zᵣ·P₂ = c·D₂ + Y₃.

The input guard covers both pubkeys and the first ciphertext only: the second ciphertext may
be the identity, a common state in Token-2022 (the source's comment on `verify`).

A2.2 is `Completeness`, `BatchedOfAccepts` and `AcceptsOfBatched`, with
`Sigma.BatchRootBound`. `Accepts` is the documented verifier, `AcceptsBatched` the sdk's batched
form of it; the bridge (not yet written) will show `verify` accepts exactly when
`AcceptsBatched` holds.
-/
import ZkSdk.Spec.Sigma

/- Everything downstream of `compress` and the transcript `oracle` is noncomputable. -/
noncomputable section

namespace ZkSdk.CiphertextCiphertextEquality

open ZkSdk.Curve ZkSdk.Pedersen ZkSdk.ElGamal ZkSdk.Transcript ZkSdk.Sigma

/-- What the proof is about: pubkeys `P₁`, `P₂` and ciphertexts `(C₁, D₁)`, `(C₂, D₂)`. -/
structure Instance where
  pubkey₁ : Point
  pubkey₂ : Point
  ciphertext₁ : Ciphertext
  ciphertext₂ : Ciphertext

/-- The proof as it arrives: the four nonce commitments, encoded, and the three responses. -/
structure Proof where
  Y0 : CompressedPoint
  Y1 : CompressedPoint
  Y2 : CompressedPoint
  Y3 : CompressedPoint
  zs : Scalar
  zx : Scalar
  zr : Scalar

/-- The input guard: neither pubkey, nor either point of the first ciphertext, is the
    identity. The second ciphertext is not checked. -/
def InputsValid (st : Instance) : Prop :=
  st.pubkey₁ ≠ 0 ∧ st.pubkey₂ ≠ 0 ∧ st.ciphertext₁.commitment ≠ 0 ∧ st.ciphertext₁.handle ≠ 0

/-! ### Transcript -/

/-- The transcript before the nonce commitments: the instance, under the labels
    `first-pubkey`, `second-pubkey`, `first-ciphertext` and `second-ciphertext`, then the
    proof's domain separator. Prover and verifier both start here, so `c` and `w` are bound
    to the instance. -/
def context (t : State) (st : Instance) : State :=
  ciphertextCiphertextEqualitySep <|
    absorb (absorb (absorb (absorb t
      b!"first-pubkey" (pointBytes st.pubkey₁))
      b!"second-pubkey" (pointBytes st.pubkey₂))
      b!"first-ciphertext" (ciphertextBytes st.ciphertext₁))
      b!"second-ciphertext" (ciphertextBytes st.ciphertext₂)

/-- The verifier's transcript: `context`, then each `Yᵢ`, rejecting the identity encoding
    (`none`, A1.7), the challenge `c`, the three responses, and the challenge `w`. Returns
    `c`, `w` and the final state. -/
def challenges (t : State) (st : Instance) (π : Proof) : Option (Scalar × Scalar × State) := do
  let t ← validateAndAppendPoint (context t st) b!"Y_0" π.Y0
  let t ← validateAndAppendPoint t b!"Y_1" π.Y1
  let t ← validateAndAppendPoint t b!"Y_2" π.Y2
  let t ← validateAndAppendPoint t b!"Y_3" π.Y3
  let (c, t) := challengeScalar t b!"c"
  let t := appendScalar (appendScalar (appendScalar t b!"z_s" π.zs) b!"z_x" π.zx) b!"z_r" π.zr
  let (w, t) := challengeScalar t b!"w"
  pure (c, w, t)

/-! ### The verifier -/

/-- The four verification equations, at the decoded nonce commitments and the challenge. -/
def Equations (st : Instance) (π : Proof) (Y₀ Y₁ Y₂ Y₃ : Point) (c : Scalar) : Prop :=
  π.zs • st.pubkey₁ = c • H + Y₀ ∧
  π.zx • G + π.zs • st.ciphertext₁.handle = c • st.ciphertext₁.commitment + Y₁ ∧
  π.zx • G + π.zr • H = c • st.ciphertext₂.commitment + Y₂ ∧
  π.zr • st.pubkey₂ = c • st.ciphertext₂.handle + Y₃

/-- `Equations`, each as left side minus right side: they hold iff every entry is `0`. -/
def residuals (st : Instance) (π : Proof) (Y₀ Y₁ Y₂ Y₃ : Point) (c : Scalar) : List Point :=
  [π.zs • st.pubkey₁ - (c • H + Y₀),
   π.zx • G + π.zs • st.ciphertext₁.handle - (c • st.ciphertext₁.commitment + Y₁),
   π.zx • G + π.zr • H - (c • st.ciphertext₂.commitment + Y₂),
   π.zr • st.pubkey₂ - (c • st.ciphertext₂.handle + Y₃)]

/-- The documented verifier: the input guard, the transcript (which rejects an identity
    `Yᵢ`), every `Yᵢ` decodes, and `Equations` hold at the transcript's `c`. -/
def Accepts (t : State) (st : Instance) (π : Proof) : Prop :=
  InputsValid st ∧
    ∃ c w t' Y₀ Y₁ Y₂ Y₃, challenges t st π = some (c, w, t') ∧
      decompress π.Y0 = some Y₀ ∧ decompress π.Y1 = some Y₁ ∧
      decompress π.Y2 = some Y₂ ∧ decompress π.Y3 = some Y₃ ∧
      Equations st π Y₀ Y₁ Y₂ Y₃ c

/-- The sdk's verifier: `Accepts`, with the four equations checked as one batched equation at
    the transcript's `w` (`Sigma.batch`). -/
def AcceptsBatched (t : State) (st : Instance) (π : Proof) : Prop :=
  InputsValid st ∧
    ∃ c w t' Y₀ Y₁ Y₂ Y₃, challenges t st π = some (c, w, t') ∧
      decompress π.Y0 = some Y₀ ∧ decompress π.Y1 = some Y₁ ∧
      decompress π.Y2 = some Y₂ ∧ decompress π.Y3 = some Y₃ ∧
      batch w (residuals st π Y₀ Y₁ Y₂ Y₃ c) = 0

/-! ### The honest prover -/

/-- The honest proof, from the first secret key `s`, the amount `x`, the second ciphertext's
    opening `r` and the nonces `yₛ, yₓ, yᵣ`. -/
def prove (t : State) (st : Instance) (s x r yₛ yₓ yᵣ : Scalar) : Proof :=
  let Y0 := compress (yₛ • st.pubkey₁)
  let Y1 := compress (yₓ • G + yₛ • st.ciphertext₁.handle)
  let Y2 := compress (yₓ • G + yᵣ • H)
  let Y3 := compress (yᵣ • st.pubkey₂)
  let t := appendPoint (appendPoint (appendPoint (appendPoint (context t st)
    b!"Y_0" Y0) b!"Y_1" Y1) b!"Y_2" Y2) b!"Y_3" Y3
  let c := (challengeScalar t b!"c").1
  ⟨Y0, Y1, Y2, Y3, c * s + yₛ, c * x + yₓ, c * r + yᵣ⟩

/-! ### A2.2 -/

/-- A2.2, completeness: for a well-formed first keypair `(P₁, s)`, any second pubkey `P₂`, and
    ciphertexts of the same `x` under each, the honest proof is accepted. Assumed: the inputs
    pass the guard, and no nonce commitment is the identity (a nonce choice the sdk's
    verifier also rejects). With `BatchedOfAccepts`, the sdk's batched check accepts it too. -/
def Completeness : Prop :=
  ∀ (t : State) (kp : Keypair) (P₂ : Point) (x r₁ r yₛ yₓ yᵣ : Scalar), IsKeypair kp →
    let st : Instance := ⟨kp.publicKey, P₂, encrypt kp.publicKey x r₁, encrypt P₂ x r⟩
    InputsValid st →
    yₛ • st.pubkey₁ ≠ 0 → yₓ • G + yₛ • st.ciphertext₁.handle ≠ 0 → yₓ • G + yᵣ • H ≠ 0 →
    yᵣ • st.pubkey₂ ≠ 0 →
    Accepts t st (prove t st kp.privateKey x r yₛ yₓ yᵣ)

/-- A2.2, batching accepts what the documented verifier accepts. -/
def BatchedOfAccepts : Prop :=
  ∀ (t : State) (st : Instance) (π : Proof), Accepts t st π → AcceptsBatched t st π

/-- A2.2, batching rejects what the documented verifier rejects, unless `w` is a root of the
    nonzero residual polynomial: by `Sigma.BatchRootBound`, at most 3 of the `ℓ` scalars.
    It follows from the definitions by cases (every residual is `0`, or one is not); the
    content is `Sigma.BatchRootBound`, and that the residuals are fixed before `w` is drawn. -/
def AcceptsOfBatched : Prop :=
  ∀ (t : State) (st : Instance) (π : Proof), AcceptsBatched t st π →
    Accepts t st π ∨
      ∃ c w t' Y₀ Y₁ Y₂ Y₃, challenges t st π = some (c, w, t') ∧
        decompress π.Y0 = some Y₀ ∧ decompress π.Y1 = some Y₁ ∧
        decompress π.Y2 = some Y₂ ∧ decompress π.Y3 = some Y₃ ∧
        (∃ E ∈ residuals st π Y₀ Y₁ Y₂ Y₃ c, E ≠ 0) ∧
        batch w (residuals st π Y₀ Y₁ Y₂ Y₃ c) = 0

end ZkSdk.CiphertextCiphertextEquality
