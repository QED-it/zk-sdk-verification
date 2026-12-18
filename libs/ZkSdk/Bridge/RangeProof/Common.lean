/-
`Bridge/RangeProof/Common.lean` - what the range proof bridges share, over the one `RangeProof`
model. Built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).

- `labels`: the extracted labels are the spec's.
-/
import ZkSdk.Model.RangeProof.Funs

open Aeneas Aeneas.Std solana_zk_sdk ZkSdk.Model

namespace ZkSdk.Bridge.RangeProof

/-- The extracted labels are the spec's. -/
theorem labels :
    bytesOf range_proof.labels.A.val = b!"A" ∧ bytesOf range_proof.labels.S.val = b!"S" ∧
      bytesOf range_proof.labels.Y.val = b!"y" ∧ bytesOf range_proof.labels.Z.val = b!"z" ∧
      bytesOf range_proof.labels.T_1.val = b!"T_1" ∧ bytesOf range_proof.labels.T_2.val = b!"T_2" ∧
      bytesOf range_proof.labels.X.val = b!"x" ∧ bytesOf range_proof.labels.T_X.val = b!"t_x" ∧
      bytesOf range_proof.labels.T_X_BLINDING.val = b!"t_x_blinding" ∧
      bytesOf range_proof.labels.E_BLINDING.val = b!"e_blinding" ∧
      bytesOf range_proof.labels.W.val = b!"w" ∧ bytesOf range_proof.labels.C.val = b!"c" ∧
      bytesOf range_proof.labels.IPP_A.val = b!"ipp_a" ∧
      bytesOf range_proof.labels.IPP_B.val = b!"ipp_b" ∧ bytesOf range_proof.labels.D.val = b!"d" ∧
      bytesOf range_proof.labels.L.val = b!"L" ∧ bytesOf range_proof.labels.R.val = b!"R" ∧
      bytesOf range_proof.labels.U.val = b!"u" := by
  decide +kernel

end ZkSdk.Bridge.RangeProof
