-- CT Verification — Lean 4 proof package (skeleton).
--
-- Later M0 steps populate this package:
--   * Spec/Curve.lean        — axiomatized curve-arithmetic interface (M0 Step 3)
--   * Assumption.lean        — the named-assumption set (M0 Step 4)
--   * Spec/ theorem stubs     — every A1.1 … B3.7 + C, stated and stubbed (M0 Step 5)
--
-- Aeneas-generated models land under CtVerification/Generated/ (gitignored; regenerated
-- from the vendored source) and import the `Aeneas` backend library, which pulls
-- Mathlib v4.31.0. See docs/m0-plan.md.

-- Spec: protocol-math specifications the extracted code is proven against.
import CtVerification.Spec.Curve
import CtVerification.Spec.Transcript
import CtVerification.Spec.Pedersen
