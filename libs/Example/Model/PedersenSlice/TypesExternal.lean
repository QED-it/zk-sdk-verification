-- External-type bridge (hand-written; fills Aeneas's TypesExternal_Template).
--
-- Aeneas emits the curve25519-dalek types it cannot translate as opaque holes. Here we
-- fill those holes by *identifying* them with the axiomatized interface in
-- `ZkSdk.Interface.Curve`, so the generated model (`Example.Model.PedersenSlice.Types`) is
-- typed against the trusted curve interface rather than against fresh, disconnected axioms.
-- The `@[rust_type "..."]` attribute is Aeneas's linkage from the Rust path to this def.
-- `abbrev`, not `def`: `simp` must see through the dalek names to the interface's, or bridge
-- proofs stall.
--
-- Exactly the two holes the slice's template declares, nothing more.
import Aeneas
import ZkSdk.Interface.Curve
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false

@[rust_type "curve25519_dalek::ristretto::RistrettoPoint"]
abbrev curve25519_dalek.ristretto.RistrettoPoint : Type := ZkSdk.Curve.Point

@[rust_type "curve25519_dalek::scalar::Scalar"]
abbrev curve25519_dalek.scalar.Scalar : Type := ZkSdk.Curve.Scalar
