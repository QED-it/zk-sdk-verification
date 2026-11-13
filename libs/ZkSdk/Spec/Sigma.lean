/-
`Spec/Sigma.lean` - what the sigma-proof specs (A2) share: the bytes their transcripts absorb,
and the batching of verification equations.

Each sigma verifier checks a few equations, each written `Eᵢ = 0` for a point `Eᵢ` (the
equation's left side minus its right side). The sdk checks them together, as one multiscalar
multiplication `E₀ + w·E₁ + w²·E₂ + ... = 0` for a transcript challenge `w` (`batch`). This
passes whenever every `Eᵢ = 0`. When some `Eᵢ ≠ 0`, the sum is a nonzero polynomial in `w` of
degree below `n`, so it passes for at most `n - 1` of the `ℓ` values of `w` (`BatchRootBound`).

Statements are `Prop` definitions, reviewed before their proofs exist; each becomes a
`theorem` once proven.
-/
import ZkSdk.Spec.ElGamal
import ZkSdk.Spec.Transcript

/- `compress` and `batch`'s decidable equality on points are noncomputable. -/
noncomputable section

namespace ZkSdk.Sigma

open ZkSdk.Curve ZkSdk.ElGamal

/-- A point as a transcript absorbs it: its 32-byte encoding. -/
def pointBytes (P : Point) : Bytes := cpBytes (compress P)

/-- `ElGamalCiphertext::to_bytes`: the commitment's encoding, then the handle's. -/
def ciphertextBytes (c : Ciphertext) : Bytes := pointBytes c.commitment ++ pointBytes c.handle

/-- `E₀ + w·E₁ + w²·E₂ + ...`, in Horner form `E₀ + w·(E₁ + w·(E₂ + ...))`. -/
def batch (w : Scalar) : List Point → Point
  | [] => 0
  | E :: Es => E + w • batch w Es

/-- Statement: if some equation fails, the batched check passes for at most `n - 1` of the
    `ℓ` values of `w`. With A1.8 (`w` is near-uniform), a failing equation is caught except
    with probability about `(n - 1) / ℓ`. -/
def BatchRootBound : Prop :=
  ∀ Es : List Point, (∃ E ∈ Es, E ≠ 0) →
    (Finset.univ.filter (fun w : Scalar => batch w Es = 0)).card ≤ Es.length - 1

end ZkSdk.Sigma
