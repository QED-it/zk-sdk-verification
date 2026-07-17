/-
`Spec/Curve.lean` — axiomatized curve-arithmetic interface (M0 Step 3, first cut).

The Ristretto group arithmetic lives in `curve25519-dalek` and is the code that cannot
go through Aeneas (unsafe, SIMD, constant-time bit-twiddling). Per the proposal it is
*axiomatized*, not verified from source: we expose it as a trusted interface and every
theorem that rests on it does so through this file. These `axiom`s are therefore
expected to appear in the `#print axioms` trust surface (Tier 2, trusted base).

The interface is stated with Mathlib's algebraic structures so downstream proofs get the
group/module laws (associativity, distributivity of scalar mul over addition, …) for
free. Scope of this first cut: what the Pedersen commitment (A1.1) needs — a scalar
field, a point group, a scalar action, and the two Pedersen generators.
-/
import Mathlib.Algebra.Module.Basic

namespace CT.Curve

/-- The Ristretto scalar field (`curve25519_dalek::scalar::Scalar`; order the prime `ℓ`). -/
axiom Scalar : Type

/-- The Ristretto prime-order group of points (`curve25519_dalek::ristretto::RistrettoPoint`). -/
axiom Point : Type

axiom instFieldScalar : Field Scalar
axiom instAddCommGroupPoint : AddCommGroup Point
/-- Scalar multiplication `·` of a group point by a field scalar, and its module laws
    (notably `add_smul`: `(a + b) • P = a • P + b • P`), matching curve25519-dalek's
    `Scalar * RistrettoPoint`. -/
axiom instModulePoint : @Module Scalar Point instFieldScalar.toCommRing.toSemiring
  instAddCommGroupPoint.toAddCommMonoid

attribute [instance] instFieldScalar instAddCommGroupPoint instModulePoint

/-- Pedersen base point `G` — `RISTRETTO_BASEPOINT_POINT`. -/
axiom G : Point
/-- Pedersen base point `H` — `hash_from_bytes::<Sha3_512>(G.compress())`. Independent
    generator; its discrete log w.r.t. `G` is unknown (the basis of binding, A1.2). -/
axiom H : Point

end CT.Curve
