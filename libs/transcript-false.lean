/-
`challengeOf_length` and `challengeOf_injective` are jointly inconsistent: together they
inject the infinite `State` into the 64-byte strings. So `False` is provable in any file
importing `Spec/Transcript.lean`, and with it every statement there.

Outside the `ZkSdk.+` glob, so `lake build` ignores this file.
Run: `lake env lean libs/transcript-false.lean` - silence is a pass.
-/
import ZkSdk.Spec.Transcript
import Mathlib.Data.Fintype.Vector

namespace ZkSdk.Transcript.Inconsistency

/-- Mathlib has no `Finite UInt8`; the only scaffolding here. -/
instance : Finite UInt8 :=
  Finite.of_injective UInt8.toFin fun _ _ h => UInt8.toNat_inj.mp (congrArg Fin.val h)

/-- `State` is infinite (`Item.init` carries arbitrary bytes); the 64-byte strings are not. -/
theorem boom : False :=
  haveI : Nonempty Item := ⟨.init []⟩
  not_injective_infinite_finite (β := List.Vector UInt8 64)
    (fun t : State => ⟨challengeOf t [], challengeOf_length t []⟩)
    fun _ _ h => challengeOf_injective [] (congrArg Subtype.val h)

/--
info: 'ZkSdk.Transcript.Inconsistency.boom' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 challengeOf,
 challengeOf_injective,
 challengeOf_length]
-/
#guard_msgs in
#print axioms boom

end ZkSdk.Transcript.Inconsistency
