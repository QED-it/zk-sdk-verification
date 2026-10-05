-- External-type bridge for the `Transcript` target (hand-written; fills Aeneas's
-- TypesExternal_Template).
--
-- The dalek and `subtle` types are shared, in `Model/CommonTypesExternal.lean`. Here:
-- merlin's `Transcript`, identified with `ZkSdk.Interface.Transcript` so the generated model
-- is typed against the trusted interface. `abbrev`, not `def`: `simp` must see through it.
import Aeneas
import ZkSdk.Model.CommonTypesExternal
import ZkSdk.Interface.Transcript
open Aeneas Aeneas.Std Result

@[rust_type "merlin::transcript::Transcript"]
abbrev merlin.transcript.Transcript : Type := ZkSdk.Transcript.State
