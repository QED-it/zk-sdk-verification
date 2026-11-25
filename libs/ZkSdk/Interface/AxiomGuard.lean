/-
`Interface/AxiomGuard.lean` - `#guard_axioms`, the axiom whitelist: a delivered theorem may
depend only on Lean's `propext`, `Classical.choice`, `Quot.sound` and the axioms declared in
`Interface/`, so a `sorry` or any other axiom fails `lake build`.
-/
import Lean

open Lean Elab Command

/-- `#guard_axioms t₁ ... tₙ` fails unless each `tᵢ` exists and depends only on Lean's axioms
    and those declared in `Interface/`. -/
elab "#guard_axioms " ids:ident+ : command => do
  let env ← getEnv
  -- An axiom of this file is trusted if this file is in `Interface/`: by path, as `lean` run on
  -- a file without `lake` names no module.
  let here := ((← getFileName).splitOn "/ZkSdk/Interface/").length > 1
  for id in ids do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    for a in ← collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a ||
          (env.getModuleIdxFor? a).elim here
            fun i => (`ZkSdk.Interface).isPrefixOf env.header.moduleNames[i.toNat]! do
        throwErrorAt id "{n} depends on {a}, an axiom outside `Interface/`"
