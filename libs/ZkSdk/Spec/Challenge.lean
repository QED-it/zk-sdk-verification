/-
`Spec/Challenge.lean` - the challenge-reduction statement (theorem A1.8), extending
`Spec/Transcript.lean` without modifying it (A1.6 is definitional there - `State` is the
absorbed history; A1.7 is `validateAndAppendPoint_eq`). A1.8's
content: merlin squeezes 64 bytes and `from_bytes_mod_order_wide` reduces them mod `ℓ`,
and over uniform 64-byte input the residues are equidistributed to within one preimage -
statistical distance from uniform below `ℓ/2^512 < 2^-259`.
-/
import ZkSdk.Spec.Transcript
import Mathlib.SetTheory.Cardinal.Finite

namespace ZkSdk.Transcript

/-- A1.8, the squeezed scalar's value: the 64 challenge bytes, little-endian, reduced
    mod `ℓ`. Definitional now that `Scalar` is `ZMod ℓ` and `ofBytesWide` is a definition;
    the code-agreement half is a binding on dalek's `from_bytes_mod_order_wide`, added with
    the bridge that needs it. -/
theorem challengeScalar_spec (t : State) (l : Label) :
    (challengeScalar t l).2 = (leNat (challengeOf t l) : ZMod Curve.ell) := rfl

/-- A1.8, equidistribution of the wide reduction: every residue mod `ℓ` has `⌊2^512/ℓ⌋`
    or `⌈2^512/ℓ⌉` preimages among the `2^512` inputs. Counting argument; stub. -/
theorem wide_reduction_equidistributed (z : ZMod Curve.ell) :
    Nat.card {n : Fin (2 ^ 512) // ((n : Nat) : ZMod Curve.ell) = z} = 2 ^ 512 / Curve.ell ∨
    Nat.card {n : Fin (2 ^ 512) // ((n : Nat) : ZMod Curve.ell) = z} = 2 ^ 512 / Curve.ell + 1 :=
  sorry

end ZkSdk.Transcript
