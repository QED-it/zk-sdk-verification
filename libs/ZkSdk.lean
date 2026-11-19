/- The `ZkSdk` scope, one directory per layer (`docs/zk-sdk-scope.md`, Method):

   * `Bytes.lean`  - shared vocabulary, no axioms.
   * `Interface/`  - the trusted surface: every `axiom` of the development.
   * `Spec/`       - statements and proofs, one file per `scopes/ZkSdk.toml` target, plus
                     shared specs (`Sigma.lean`).
   * `Model/`      - Charon/Aeneas output, plus the `*External.lean` fills typing it
                     against `Interface/`, over `Common.lean` and `TranscriptProtocol.lean`.
                     Imports nothing from `Bridge/`.
   * `Bridge/`     - the model-to-spec proofs, one file per target.

   Imported here: everything but the per-target models and bridges. Each target's
   `TypesExternal` declares the dalek type names, so no two share an environment; the
   lakefile glob builds them. -/
import ZkSdk.Bytes
import ZkSdk.Interface.Curve
import ZkSdk.Interface.Transcript
import ZkSdk.Interface.Kdf
import ZkSdk.Spec.Pedersen
import ZkSdk.Spec.ElGamal
import ZkSdk.Spec.Transcript
import ZkSdk.Spec.Derivation
import ZkSdk.Spec.Sigma
import ZkSdk.Spec.CiphertextCommitmentEquality
import ZkSdk.Spec.ZeroCiphertext
import ZkSdk.Model.Common
import ZkSdk.Model.TranscriptProtocol
