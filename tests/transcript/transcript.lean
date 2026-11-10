-- Transcript differential test, Lean half: `src/main.rs`'s calls on the extracted model,
-- printed as `encode` of each final state (`scripts/differential_testing.py`).
import ZkSdk.Model.Transcript.Funs
set_option autoImplicit false
open Aeneas Aeneas.Std Result ZkSdk ZkSdk.Bridge ZkSdk.Transcript solana_zk_sdk
open merlin.transcript.Transcript.Insts.Solana_zk_sdkTranscriptTranscriptProtocol

/-- A Rust byte slice. -/
def sl (b : Bytes) (h : b.length ≤ Usize.max := by scalar_tac) : Slice Std.U8 :=
  Slice.from (b.map u8) (by simpa using h)

def cp (b : Bytes) (h : b.length = 32 := by rfl) : Curve.CompressedPoint := ⟨b, h⟩

def chain (label : Slice Std.U8) : Result (State × List Bool) := do
  let t ← new_zk_elgamal_transcript label
  let t ← [0#u64, 1#u64, core.num.U64.MAX].foldlM (fun t n => do
    let t ← range_proof_domain_separator t n
    let t ← inner_product_proof_domain_separator t n
    let t ← grouped_ciphertext_validity_proof_domain_separator t n
    batched_grouped_ciphertext_validity_proof_domain_separator t n) t
  let t ← ciphertext_ciphertext_equality_proof_domain_separator t
  let t ← ciphertext_commitment_equality_proof_domain_separator t
  let t ← zero_ciphertext_proof_domain_separator t
  let t ← percentage_with_cap_proof_domain_separator t
  let t ← pubkey_proof_domain_separator t
  let t ← [(0 : Curve.Scalar), 1, -1].foldlM (fun t s => append_scalar t (sl b!"s") s) t
  let (t, oks) ← [cp (.replicate 32 0), cp (.replicate 31 0 ++ [1]), cp (.replicate 32 0xff)]
    |>.foldlM (fun (t, oks) p => do
      let t ← append_point t (sl b!"P") p
      let (r, t) ← validate_and_append_point t (sl b!"V") p
      ok (t, oks ++ [r matches .Ok _])) (t, [])
  -- Not `challenge_scalar`: its scalar comes from `oracle`, so it cannot be evaluated.
  -- Its new state is `appendChallenge t l 64`: it is `challengeScalar`
  -- (`challenge_scalar_eq_challengeScalar`), whose state is `squeeze`'s, by definition.
  let t := appendChallenge t b!"c" Curve.wideLen
  let t ← append_scalar t (sl b!"s") 1
  ok (appendChallenge t b!"c" Curve.wideLen, oks)

def hex (b : Bytes) : String :=
  -- 256 + x has 3 hex digits; drop the leading 1 to zero-pad
  String.ofList (b.flatMap fun x => (Nat.toDigits 16 (256 + x.toNat)).tail)

/-- `encode`'s ops; the PRF length is already in its meta-AD. -/
def fmt : StrobeOp → String
  | .metaAD d => s!"meta-AD : {hex d}"
  | .ad d => s!"AD : {hex d}"
  | .prf _ => "PRF:"

#eval show IO Unit from do
  let .ok rs := ([sl b!"", sl b!"label"].mapM chain).match | throw (.userError "the model failed")
  for op in rs.flatMap (encode ·.1) do IO.println (fmt op)
  IO.println s!"validate {rs.flatMap (·.2)}"
