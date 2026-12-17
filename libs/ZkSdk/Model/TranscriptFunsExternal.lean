-- The `Sigma` and `RangeProof` targets' `TranscriptProtocol` methods (hand-written;
-- `crate::transcript` is opaque there), aliased to `Model/TranscriptProtocol.lean`.
-- `validate_and_append_point` returns the target's own `TranscriptError`, so each target's fill
-- binds it.
import ZkSdk.Model.TranscriptProtocol

namespace merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol

export ZkSdk.TranscriptProtocol (new_zk_elgamal_transcript append_scalar append_point
  challenge_scalar
  ciphertext_ciphertext_equality_proof_domain_separator
  ciphertext_commitment_equality_proof_domain_separator zero_ciphertext_proof_domain_separator
  grouped_ciphertext_validity_proof_domain_separator
  batched_grouped_ciphertext_validity_proof_domain_separator
  percentage_with_cap_proof_domain_separator pubkey_proof_domain_separator
  range_proof_domain_separator inner_product_proof_domain_separator)

end merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol
