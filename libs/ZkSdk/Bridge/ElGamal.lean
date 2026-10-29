/-
`Bridge/ElGamal.lean` - the extracted ElGamal code against `Spec/ElGamal.lean`. Per target,
built by the lakefile glob, not imported from `libs/ZkSdk.lean` (see there).

- ElGamal key generation (A1.3): `ElGamalPubkey::new`, `ElGamalKeypair::new` and
  `ElGamal::keygen_with_scalar` compute `keypair`, its `none` being their
  `assert!(s != &Scalar::ZERO)` failure. `ElGamal::keygen` and `ElGamalKeypair::new_rand`
  compute it on the secret drawn by `ElGamalSecretKey::new_rand` (opaque randomness).
  `ElGamalKeypair::try_from` is `keypair` of the decoded secret, checked against the decoded
  public key. Any `Ok` it returns is well-formed (`IsKeypair`).
- ElGamal encryption (A1.4): the `ElGamal::encrypt*` and `ElGamalPubkey::encrypt*` methods
  compute `encrypt`, the random ones on the opening drawn by `PedersenOpening::new_rand`
  (opaque randomness), and fail as the amount's `into` does.
- ElGamal decryption (A1.4): the `ElGamal`/`ElGamalSecretKey`/`ElGamalCiphertext` `decrypt`
  methods hand `DiscreteLog::new_for_g` the point `decrypt`; the `decrypt_u32` variants
  then decode it with the opaque `DiscreteLog::decode_u32`.
- Operations on ciphertexts (A1.4): the ciphertext `Add`, `Sub`, `Mul` by a scalar (`c * k`,
  `k * c`) or a `u64` (`c * n`, `n * c`), `add_amount` and `subtract_amount` are the spec's
  `+`, `-` and `•`.
- Not covered:
  - `ElGamalKeypair::new_for_tests` and serde `Deserialize` (not extracted) build a keypair
    without `ElGamalPubkey::new`.
  - `ElGamalSecretKey::from_seed` (A1.5's HKDF) and the `SeedDerivable` keypair built on it are
    excluded from this target (`scopes/ZkSdk.toml`).
  - Key files (JSON) are excluded from this target (`scopes/ZkSdk.toml`).
  - `#[cfg(test)]` and `#[deprecated]` functions are not extracted.
  - The discrete-log solver (`DiscreteLog::new_for_g`, `DiscreteLog::decode_u32`) is opaque:
    recovering `x` from `x·G` is out of scope.
  - Byte encodings (`to_bytes`, `from_bytes`) and getters carry no A1.3/A1.4 statement, except
    `ElGamalKeypair::try_from`, which checks the decoded keypair.
-/
import ZkSdk.Model.ElGamal.Funs
import ZkSdk.Spec.ElGamal

open Aeneas Aeneas.Std Result solana_zk_sdk ZkSdk.Curve ZkSdk.Bridge

namespace ZkSdk.Bridge

/-! ### Conversions between Rust and spec values -/

/-- A Rust `ElGamalCiphertext` as a spec `Ciphertext`: the pair (commitment, handle). -/
@[simp] def _root_.solana_zk_sdk.encryption.elgamal.ElGamalCiphertext.toSpec
    (c : encryption.elgamal.ElGamalCiphertext) : ZkSdk.ElGamal.Ciphertext :=
  (c.commitment, c.handle)

/-- A spec `Ciphertext` as a Rust `ElGamalCiphertext`. -/
@[simp] def _root_.ZkSdk.ElGamal.Ciphertext.toRust (c : ZkSdk.ElGamal.Ciphertext) :
    encryption.elgamal.ElGamalCiphertext :=
  { commitment := c.commitment, handle := c.handle }

/-- A spec `Keypair` as a Rust `ElGamalKeypair`. -/
@[simp] def _root_.ZkSdk.ElGamal.Keypair.toRust (kp : ZkSdk.ElGamal.Keypair) :
    encryption.elgamal.ElGamalKeypair :=
  { «public» := kp.publicKey, secret := kp.privateKey }

/-! ### Pedersen commitments in this target -/

/-- This target's copy of `Pedersen::with` commits to the amount `x`, converted to a scalar,
    with opening `r`, as `Bridge/Pedersen.lean`'s `with_eq_commit` (the two targets' models
    cannot be co-imported). -/
theorem pedersen_with_eq_commit {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (amount : T) (r : Scalar) :
    encryption.pedersen.Pedersen.with into amount r =
      (do let x ← into.into amount
          ok (ZkSdk.Pedersen.commit x r)) := by
  simp [encryption.pedersen.Pedersen.with, encryption.pedersen.PedersenOpening.get_scalar,
    encryption.pedersen.pedersen_h, encryption.pedersen.G,
    curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT, msm, ZkSdk.Pedersen.commit,
    curve25519_dalek.ristretto.RistrettoPoint.Insts.Curve25519_dalekTraitsMultiscalarMulRistrettoPoint.multiscalar_mul,
    collect, SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    Shared0T.Insts.CoreBorrowBorrow.borrow]

/-! ### Byte slicing

`ElGamalKeypair::try_from` splits its input as `bytes[..32]` and `bytes[32..]`. The model
indexes with `RangeTo` and `RangeFrom`; in range, that is `take` and `drop`. -/

/-- `s[..n]`; Aeneas's `Slice.drop` is `s[n..]`. -/
def _root_.Aeneas.Std.Slice.take {α : Type} (s : Slice α) (n : Usize) : Slice α :=
  .from (s.val.take n.val) (by scalar_tac)

/-- In range, `s[..n]` is `s.take n` (out of range, the Rust panics). -/
@[simp] theorem index_range_to {α : Type} (s : Slice α) (n : Usize) (h : n.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s
      { «end» := n } = ok (s.take n) := by
  simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, h,
    Slice.take]

/-- In range, `s[n..]` is `s.drop n` (out of range, the Rust panics). -/
@[simp] theorem index_range_from {α : Type} (s : Slice α) (n : Usize) (h : n.val ≤ s.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s
      { start := n } = ok (s.drop n) := by
  simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index, h]

end ZkSdk.Bridge

/-! ### Key generation (A1.3)

`pubkey_new_eq_keypair` first. Not in `elgamal.rs` order: the other proofs build on
`pubkey_new_eq_keypair`, and `ElGamalPubkey::new` comes late in `elgamal.rs`, so each theorem
follows the ones it uses. -/

/-- A1.3, refinement: `ElGamalPubkey::new` is the public half of `keypair`. -/
theorem ZkSdk.ElGamal.pubkey_new_eq_keypair (s : Scalar) :
    encryption.elgamal.ElGamalPubkey.new s =
      Result.ofOption ((keypair s).map Keypair.publicKey) .assertionFailure := by
  by_cases hs : s = 0 <;>
    simp [hs, keypair, Result.ofOption, encryption.elgamal.ElGamalPubkey.new,
      curve25519_dalek.scalar.Scalar.ZERO, core.cmp.PartialEq.ne.default,
      curve25519_dalek.scalar.Scalar.Insts.CoreCmpPartialEqScalar.eq, liftFun2, massert,
      curve25519_dalek.scalar.Scalar.invert, encryption.pedersen.pedersen_h,
      curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul]

/-- A1.3, refinement: `ElGamalKeypair::new` is `keypair`, as an `ElGamalKeypair` record. -/
theorem ZkSdk.ElGamal.keypair_new_eq_keypair (s : Scalar) :
    encryption.elgamal.ElGamalKeypair.new s =
      Result.ofOption ((keypair s).map Keypair.toRust) .assertionFailure := by
  by_cases hs : s = 0 <;>
    simp [hs, encryption.elgamal.ElGamalKeypair.new, pubkey_new_eq_keypair, keypair,
      Result.ofOption]

/-- A1.3, refinement: `ElGamal::keygen_with_scalar` is `keypair`, as an `ElGamalKeypair` record. -/
theorem ZkSdk.ElGamal.keygen_with_scalar_eq_keypair (s : Scalar) :
    encryption.elgamal.ElGamal.keygen_with_scalar s =
      Result.ofOption ((keypair s).map Keypair.toRust) .assertionFailure := by
  by_cases hs : s = 0 <;>
    simp [hs, encryption.elgamal.ElGamal.keygen_with_scalar, pubkey_new_eq_keypair, keypair,
      Result.ofOption]

/-- A1.3, refinement: `ElGamal::keygen` is `keypair` of the secret drawn by
    `ElGamalSecretKey::new_rand`. -/
theorem ZkSdk.ElGamal.keygen_eq_keypair :
    encryption.elgamal.ElGamal.keygen =
      (do let s ← encryption.elgamal.ElGamalSecretKey.new_rand
          Result.ofOption ((keypair s).map Keypair.toRust) .assertionFailure) := by
  simp only [encryption.elgamal.ElGamal.keygen, encryption.elgamal.ElGamalSecretKey.new_rand,
    zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    keygen_with_scalar_eq_keypair, bind_assoc]
  congr 1; funext ⟨s, _⟩; simp

/-- A1.3, refinement: `ElGamalKeypair::new_rand` is `ElGamal::keygen`, so `keypair` of the
    secret drawn by `ElGamalSecretKey::new_rand`. -/
theorem ZkSdk.ElGamal.keypair_new_rand_eq_keypair :
    encryption.elgamal.ElGamalKeypair.new_rand =
      (do let s ← encryption.elgamal.ElGamalSecretKey.new_rand
          Result.ofOption ((keypair s).map Keypair.toRust) .assertionFailure) := by
  simp [encryption.elgamal.ElGamalKeypair.new_rand, keygen_eq_keypair]

/-- A1.3, refinement: on 64 bytes whose halves decode to a public key `P` and a secret `s`,
    `ElGamalKeypair::try_from` is `keypair s` checked against `P`: it panics on `s = 0`, returns
    `Ok (keypair s)` when its public key is `P`, and `Err KeypairDeserialization` otherwise. -/
theorem ZkSdk.ElGamal.keypair_try_from_eq_keypair (bytes : Slice Std.U8) (P : Point) (s : Scalar)
    (hlen : bytes.len = 64#usize)
    -- Decoding `bytes[..32]` does not fail, and gives the public key `P`.
    (hP :
      encryption.elgamal.ElGamalPubkey.Insts.CoreConvertTryFromShared0SliceU8ElGamalError.try_from
        (bytes.take 32#usize) = ok (.Ok P))
    -- Decoding `bytes[32..]` does not fail, and gives the secret `s`.
    (hs :
      encryption.elgamal.ElGamalSecretKey.Insts.CoreConvertTryFromShared0SliceU8ElGamalError.try_from
        (bytes.drop 32#usize) = ok (.Ok s)) :
    encryption.elgamal.ElGamalKeypair.Insts.CoreConvertTryFromShared0SliceU8ElGamalError.try_from
        bytes =
      match keypair s with
      | none => fail .assertionFailure
      | some kp => ok (if kp.publicKey = P then .Ok kp.toRust
          else .Err errors.ElGamalError.KeypairDeserialization) := by
  have h32 : (32#usize).val ≤ bytes.length := by scalar_tac
  simp only [encryption.elgamal.ElGamalKeypair.Insts.CoreConvertTryFromShared0SliceU8ElGamalError.try_from,
    solana_zk_sdk_pod.encryption.ELGAMAL_KEYPAIR_LEN,
    solana_zk_sdk_pod.encryption.ELGAMAL_PUBKEY_LEN, bind_tc_ok, hlen, bne_self_eq_false,
    Bool.false_eq_true, if_false, index_range_to bytes _ h32, index_range_from bytes _ h32, hP, hs,
    core.result.Result.Insts.CoreOpsTry.branch, pubkey_new_eq_keypair]
  by_cases h0 : s = 0
  · simp [keypair, h0, Result.ofOption]
  -- `ElGamalPubkey::new s` is `s⁻¹ • H`, compared with the decoded `P`.
  by_cases hP' : P = s⁻¹ • H
  · subst hP'
    simp [keypair, h0, Result.ofOption, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default,
      encryption.elgamal.ElGamalPubkey.Insts.CoreCmpPartialEqElGamalPubkey.eq,
      curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreCmpPartialEqRistrettoPoint.eq]
  · simp [keypair, h0, hP', Ne.symm hP', Result.ofOption, core.cmp.PartialEq.ne.trait_default,
      core.cmp.PartialEq.ne.default,
      encryption.elgamal.ElGamalPubkey.Insts.CoreCmpPartialEqElGamalPubkey.eq,
      curve25519_dalek.ristretto.RistrettoPoint.Insts.CoreCmpPartialEqRistrettoPoint.eq]

/-- A1.3, corollary: any `Ok` out of `ElGamalKeypair::try_from` is a well-formed keypair. -/
theorem ZkSdk.ElGamal.keypair_try_from_isKeypair (bytes : Slice Std.U8)
    (kp : encryption.elgamal.ElGamalKeypair)
    (h :
      encryption.elgamal.ElGamalKeypair.Insts.CoreConvertTryFromShared0SliceU8ElGamalError.try_from
        bytes = ok (.Ok kp)) :
    IsKeypair ⟨kp.public, kp.secret⟩ := by
  -- Each step of `try_from` succeeds, else `h` is contradictory: `try_from` returns `Err` or
  -- fails.
  -- `bytes` has 64 bytes.
  have hlen : bytes.len = 64#usize := by
    by_contra hne
    simp [encryption.elgamal.ElGamalKeypair.Insts.CoreConvertTryFromShared0SliceU8ElGamalError.try_from,
      solana_zk_sdk_pod.encryption.ELGAMAL_KEYPAIR_LEN, UScalar.eq_equiv] at h hne
    simp [hne] at h
  -- `h'` unfolds `try_from` to close the failing steps; `h` stays folded for the final `rw`.
  have h' := h
  simp only [encryption.elgamal.ElGamalKeypair.Insts.CoreConvertTryFromShared0SliceU8ElGamalError.try_from,
    solana_zk_sdk_pod.encryption.ELGAMAL_KEYPAIR_LEN,
    solana_zk_sdk_pod.encryption.ELGAMAL_PUBKEY_LEN, bind_tc_ok, hlen, bne_self_eq_false,
    Bool.false_eq_true, if_false] at h'
  -- `bytes[..32]` gives some `pb`.
  cases hpb : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)
      bytes { «end» := 32#usize } with
  | vis _ _ | div => simp [hpb] at h'
  | ret pb =>
  -- `pb` decodes to some public key `P`.
  cases hP :
    encryption.elgamal.ElGamalPubkey.Insts.CoreConvertTryFromShared0SliceU8ElGamalError.try_from
      pb with
  | vis _ _ | div => simp [hpb, hP] at h'
  | ret rP =>
  cases rP with
  | Err _ => simp [hpb, hP, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h'
  | Ok P =>
  -- `bytes[32..]` gives some `sb`.
  cases hsb : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)
      bytes { start := 32#usize } with
  | vis _ _ | div => simp [hpb, hP, hsb, core.result.Result.Insts.CoreOpsTry.branch] at h'
  | ret sb =>
  -- `sb` decodes to some secret `s`.
  cases hs :
    encryption.elgamal.ElGamalSecretKey.Insts.CoreConvertTryFromShared0SliceU8ElGamalError.try_from
      sb with
  | vis _ _ | div => simp [hpb, hP, hsb, hs, core.result.Result.Insts.CoreOpsTry.branch] at h'
  | ret rs =>
  cases rs with
  | Err _ => simp [hpb, hP, hsb, hs, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual] at h'
  | Ok s =>
  -- Every step succeeds: `try_from` is `keypair s`, checked against `P`.
  rw [keypair_try_from_eq_keypair bytes pb sb P s hlen hpb hsb hP hs] at h
  -- So `kp` is `keypair s`, well-formed by `keypair_isKeypair`.
  have hwf := keypair_isKeypair s
  cases hk : keypair s with
  | none => simp [hk] at h
  | some k =>
    simp only [hk] at h hwf
    split_ifs at h <;> simp at h
    subst h
    exact hwf.1

/-! ### Encryption, decryption and ciphertext operations (A1.4)

In `elgamal.rs` order. -/

/-- A1.4, refinement: `ElGamal::encrypt` is `encrypt P x r`, `r` the opening drawn by
    `PedersenOpening::new_rand` and `x` the amount converted to a scalar. -/
theorem ZkSdk.ElGamal.encrypt_eq_encrypt {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (amount : T) (P : Point) :
    encryption.elgamal.ElGamal.encrypt into P amount =
      (do let r ← encryption.pedersen.PedersenOpening.new_rand
          let x ← into.into amount
          ok (encrypt P x r).toRust) := by
  simp only [encryption.elgamal.ElGamal.encrypt, encryption.pedersen.Pedersen.new, bind_assoc]
  congr 1; funext r
  simp [pedersen_with_eq_commit,
    encryption.elgamal.ElGamalPubkey.decrypt_handle, encryption.elgamal.DecryptHandle.new,
    encryption.pedersen.PedersenOpening.get_scalar,
    Shared0RistrettoPoint.Insts.CoreOpsArithMulSharedAScalarRistrettoPoint.mul, encrypt]

/-- A1.4, refinement: `ElGamal::encrypt_with` is `encrypt P x r`, `x` the amount converted to
    a scalar. -/
theorem ZkSdk.ElGamal.encrypt_with_eq_encrypt {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (amount : T) (r : Scalar)
    (P : Point) :
    encryption.elgamal.ElGamal.encrypt_with into amount P r =
      (do let x ← into.into amount
          ok (encrypt P x r).toRust) := by
  simp [encryption.elgamal.ElGamal.encrypt_with, pedersen_with_eq_commit,
    encryption.elgamal.ElGamalPubkey.decrypt_handle, encryption.elgamal.DecryptHandle.new,
    encryption.pedersen.PedersenOpening.get_scalar,
    Shared0RistrettoPoint.Insts.CoreOpsArithMulSharedAScalarRistrettoPoint.mul, encrypt]

/-- A1.4, refinement: `ElGamal::decrypt` hands the discrete-log solver the point
    `decrypt s c`. -/
theorem ZkSdk.ElGamal.decrypt_eq_decrypt (s : Scalar)
    (c : encryption.elgamal.ElGamalCiphertext) :
    encryption.elgamal.ElGamal.decrypt s c =
      encryption.discrete_log.DiscreteLog.new_for_g (decrypt s c.toSpec) := by
  simp [encryption.elgamal.ElGamal.decrypt, encryption.pedersen.PedersenCommitment.get_point,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul,
    Shared0RistrettoPoint.Insts.CoreOpsArithSubSharedARistrettoPointRistrettoPoint.sub, decrypt]

/-- A1.4, refinement: `ElGamal::decrypt_u32` decodes, with the discrete-log solver, the point
    `decrypt s c`. -/
theorem ZkSdk.ElGamal.decrypt_u32_eq_decrypt (s : Scalar)
    (c : encryption.elgamal.ElGamalCiphertext) :
    encryption.elgamal.ElGamal.decrypt_u32 s c =
      (do let d ← encryption.discrete_log.DiscreteLog.new_for_g (decrypt s c.toSpec)
          encryption.discrete_log.DiscreteLog.decode_u32 d) := by
  simp [encryption.elgamal.ElGamal.decrypt_u32, decrypt_eq_decrypt]

/-- A1.4, refinement: `ElGamalPubkey::encrypt` is `ElGamal::encrypt`, so `encrypt P x r` on the
    opening drawn by `PedersenOpening::new_rand`. -/
theorem ZkSdk.ElGamal.pubkey_encrypt_eq_encrypt {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (amount : T) (P : Point) :
    encryption.elgamal.ElGamalPubkey.encrypt into P amount =
      (do let r ← encryption.pedersen.PedersenOpening.new_rand
          let x ← into.into amount
          ok (encrypt P x r).toRust) := by
  simp [encryption.elgamal.ElGamalPubkey.encrypt, encrypt_eq_encrypt]

/-- A1.4, refinement: `ElGamalPubkey::encrypt_with` is `ElGamal::encrypt_with`, so
    `encrypt P x r`. -/
theorem ZkSdk.ElGamal.pubkey_encrypt_with_eq_encrypt {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar) (amount : T) (r : Scalar)
    (P : Point) :
    encryption.elgamal.ElGamalPubkey.encrypt_with into P amount r =
      (do let x ← into.into amount
          ok (encrypt P x r).toRust) := by
  simp [encryption.elgamal.ElGamalPubkey.encrypt_with, encrypt_with_eq_encrypt]

/-- A1.4, refinement: `ElGamalPubkey::encrypt_u64` of `n` is `encrypt P n r`, `n` read as a
    scalar and `r` the opening drawn by `PedersenOpening::new_rand`. -/
theorem ZkSdk.ElGamal.pubkey_encrypt_u64_eq_encrypt (P : Point) (n : Std.U64) :
    encryption.elgamal.ElGamalPubkey.encrypt_u64 P n =
      (do let r ← encryption.pedersen.PedersenOpening.new_rand
          ok (encrypt P (ofNat n.val) r).toRust) := by
  simp [encryption.elgamal.ElGamalPubkey.encrypt_u64, encrypt_eq_encrypt, core.convert.IntoFrom,
    curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from]

/-- A1.4, refinement: `ElGamalPubkey::encrypt_with_u64` of `n` is `encrypt P n r`, `n` read as a
    scalar. -/
theorem ZkSdk.ElGamal.pubkey_encrypt_with_u64_eq_encrypt (P : Point) (n : Std.U64)
    (r : Scalar) :
    encryption.elgamal.ElGamalPubkey.encrypt_with_u64 P n r =
      ok (encrypt P (ofNat n.val) r).toRust := by
  simp [encryption.elgamal.ElGamalPubkey.encrypt_with_u64, encrypt_with_eq_encrypt,
    core.convert.IntoFrom, curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from]

/-- A1.4, refinement: `ElGamalSecretKey::decrypt` is `ElGamal::decrypt`. -/
theorem ZkSdk.ElGamal.secret_decrypt_eq_decrypt (s : Scalar)
    (c : encryption.elgamal.ElGamalCiphertext) :
    encryption.elgamal.ElGamalSecretKey.decrypt s c =
      encryption.discrete_log.DiscreteLog.new_for_g (decrypt s c.toSpec) := by
  simp [encryption.elgamal.ElGamalSecretKey.decrypt, decrypt_eq_decrypt]

/-- A1.4, refinement: `ElGamalSecretKey::decrypt_u32` is `ElGamal::decrypt_u32`. -/
theorem ZkSdk.ElGamal.secret_decrypt_u32_eq_decrypt (s : Scalar)
    (c : encryption.elgamal.ElGamalCiphertext) :
    encryption.elgamal.ElGamalSecretKey.decrypt_u32 s c =
      (do let d ← encryption.discrete_log.DiscreteLog.new_for_g (decrypt s c.toSpec)
          encryption.discrete_log.DiscreteLog.decode_u32 d) := by
  simp [encryption.elgamal.ElGamalSecretKey.decrypt_u32, decrypt_u32_eq_decrypt]

/-- A1.4, refinement: `add_amount` adds `(x·G, 0)`, `x` the amount converted to a scalar,
    which is `Enc_P(x, 0)`: by the spec's `encrypt_add`, a ciphertext `Enc_P(y, r)` becomes
    `Enc_P(y + x, r)`. -/
@[simp] theorem ZkSdk.ElGamal.ciphertext_add_amount {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar)
    (c : encryption.elgamal.ElGamalCiphertext) (amount : T) :
    encryption.elgamal.ElGamalCiphertext.add_amount into c amount =
      (do let x ← into.into amount
          ok (c.toSpec + (x • G, 0)).toRust) := by
  simp [encryption.elgamal.ElGamalCiphertext.add_amount, encryption.pedersen.G,
    curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulRistrettoPointRistrettoPoint.mul,
    encryption.pedersen.PedersenCommitment.new,
    Shared0PedersenCommitment.Insts.CoreOpsArithAddSharedBPedersenCommitmentPedersenCommitment.add,
    Shared0RistrettoPoint.Insts.CoreOpsArithAddSharedARistrettoPointRistrettoPoint.add]

/-- A1.4, refinement: `subtract_amount` subtracts `(x·G, 0)`, `x` the amount converted to a
    scalar, which is `Enc_P(x, 0)`: by the spec's `encrypt_sub`, a ciphertext `Enc_P(y, r)`
    becomes `Enc_P(y - x, r)`. -/
@[simp] theorem ZkSdk.ElGamal.ciphertext_subtract_amount {T : Type}
    (into : core.convert.Into T curve25519_dalek.scalar.Scalar)
    (c : encryption.elgamal.ElGamalCiphertext) (amount : T) :
    encryption.elgamal.ElGamalCiphertext.subtract_amount into c amount =
      (do let x ← into.into amount
          ok (c.toSpec - (x • G, 0)).toRust) := by
  simp [encryption.elgamal.ElGamalCiphertext.subtract_amount, encryption.pedersen.G,
    curve25519_dalek.constants.RISTRETTO_BASEPOINT_POINT,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul,
    encryption.pedersen.PedersenCommitment.new,
    Shared0PedersenCommitment.Insts.CoreOpsArithSubSharedBPedersenCommitmentPedersenCommitment.sub,
    Shared0RistrettoPoint.Insts.CoreOpsArithSubSharedARistrettoPointRistrettoPoint.sub]

/-- A1.4, refinement: `ElGamalCiphertext::decrypt` is `ElGamal::decrypt`. -/
theorem ZkSdk.ElGamal.ciphertext_decrypt_eq_decrypt (s : Scalar)
    (c : encryption.elgamal.ElGamalCiphertext) :
    encryption.elgamal.ElGamalCiphertext.decrypt c s =
      encryption.discrete_log.DiscreteLog.new_for_g (decrypt s c.toSpec) := by
  simp [encryption.elgamal.ElGamalCiphertext.decrypt, decrypt_eq_decrypt]

/-- A1.4, refinement: `ElGamalCiphertext::decrypt_u32` is `ElGamal::decrypt_u32`. -/
theorem ZkSdk.ElGamal.ciphertext_decrypt_u32_eq_decrypt (s : Scalar)
    (c : encryption.elgamal.ElGamalCiphertext) :
    encryption.elgamal.ElGamalCiphertext.decrypt_u32 c s =
      (do let d ← encryption.discrete_log.DiscreteLog.new_for_g (decrypt s c.toSpec)
          encryption.discrete_log.DiscreteLog.decode_u32 d) := by
  simp [encryption.elgamal.ElGamalCiphertext.decrypt_u32, decrypt_u32_eq_decrypt]

/-- A1.4, refinement: the ciphertext `Add` is the spec's `Ciphertext` `+`. -/
@[simp] theorem ZkSdk.ElGamal.ciphertext_add (c₁ c₂ : encryption.elgamal.ElGamalCiphertext) :
    Shared0ElGamalCiphertext.Insts.CoreOpsArithAddSharedBElGamalCiphertextElGamalCiphertext.add
      c₁ c₂ = ok (c₁.toSpec + c₂.toSpec).toRust := by
  simp [Shared0ElGamalCiphertext.Insts.CoreOpsArithAddSharedBElGamalCiphertextElGamalCiphertext.add,
    Shared0PedersenCommitment.Insts.CoreOpsArithAddSharedBPedersenCommitmentPedersenCommitment.add,
    Shared0DecryptHandle.Insts.CoreOpsArithAddSharedBDecryptHandleDecryptHandle.add,
    Shared0RistrettoPoint.Insts.CoreOpsArithAddSharedARistrettoPointRistrettoPoint.add]

/-- A1.4, refinement: the ciphertext `Sub` is the spec's `Ciphertext` `-`. -/
@[simp] theorem ZkSdk.ElGamal.ciphertext_sub (c₁ c₂ : encryption.elgamal.ElGamalCiphertext) :
    Shared0ElGamalCiphertext.Insts.CoreOpsArithSubSharedBElGamalCiphertextElGamalCiphertext.sub
      c₁ c₂ = ok (c₁.toSpec - c₂.toSpec).toRust := by
  simp [Shared0ElGamalCiphertext.Insts.CoreOpsArithSubSharedBElGamalCiphertextElGamalCiphertext.sub,
    Shared0PedersenCommitment.Insts.CoreOpsArithSubSharedBPedersenCommitmentPedersenCommitment.sub,
    Shared0DecryptHandle.Insts.CoreOpsArithSubSharedBDecryptHandleDecryptHandle.sub,
    Shared0RistrettoPoint.Insts.CoreOpsArithSubSharedARistrettoPointRistrettoPoint.sub]

/-- A1.4, refinement: the ciphertext `Mul` by a scalar `k` (`c * k`) is the spec's `k • c`. -/
@[simp] theorem ZkSdk.ElGamal.ciphertext_mul_scalar (c : encryption.elgamal.ElGamalCiphertext)
    (k : Scalar) :
    Shared0ElGamalCiphertext.Insts.CoreOpsArithMulSharedBScalarElGamalCiphertext.mul c k =
      ok (k • c.toSpec).toRust := by
  simp [Shared0ElGamalCiphertext.Insts.CoreOpsArithMulSharedBScalarElGamalCiphertext.mul,
    Shared0PedersenCommitment.Insts.CoreOpsArithMulSharedBScalarPedersenCommitment.mul,
    Shared0DecryptHandle.Insts.CoreOpsArithMulSharedBScalarDecryptHandle.mul,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul,
    Shared0RistrettoPoint.Insts.CoreOpsArithMulSharedAScalarRistrettoPoint.mul]

/-- A1.4, refinement: the scalar `Mul` of a ciphertext (`k * c`) is the spec's `k • c`. -/
@[simp] theorem ZkSdk.ElGamal.scalar_mul_ciphertext (k : Scalar)
    (c : encryption.elgamal.ElGamalCiphertext) :
    Shared0Scalar.Insts.CoreOpsArithMulSharedBElGamalCiphertextElGamalCiphertext.mul k c =
      ok (k • c.toSpec).toRust := by
  simp [Shared0Scalar.Insts.CoreOpsArithMulSharedBElGamalCiphertextElGamalCiphertext.mul,
    Shared0Scalar.Insts.CoreOpsArithMulSharedBPedersenCommitmentPedersenCommitment.mul,
    Shared0Scalar.Insts.CoreOpsArithMulSharedBDecryptHandleDecryptHandle.mul,
    Shared0Scalar.Insts.CoreOpsArithMulSharedARistrettoPointRistrettoPoint.mul]

/-- A1.4, refinement: the ciphertext `Mul` by a `u64` `n` (`c * n`) is the spec's `n • c`, `n`
    read as a scalar. -/
@[simp] theorem ZkSdk.ElGamal.ciphertext_mul_u64 (c : encryption.elgamal.ElGamalCiphertext)
    (n : Std.U64) :
    Shared0ElGamalCiphertext.Insts.CoreOpsArithMulSharedBU64ElGamalCiphertext.mul c n =
      ok (ofNat n.val • c.toSpec).toRust := by
  simp [Shared0ElGamalCiphertext.Insts.CoreOpsArithMulSharedBU64ElGamalCiphertext.mul,
    Shared0PedersenCommitment.Insts.CoreOpsArithMulSharedBU64PedersenCommitment.mul,
    Shared0DecryptHandle.Insts.CoreOpsArithMulSharedBU64DecryptHandle.mul,
    curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul,
    SharedARistrettoPoint.Insts.CoreOpsArithMulScalarRistrettoPoint.mul]

/-- A1.4, refinement: the `u64` `Mul` of a ciphertext (`n * c`) is the spec's `n • c`, `n` read
    as a scalar. -/
@[simp] theorem ZkSdk.ElGamal.u64_mul_ciphertext (n : Std.U64)
    (c : encryption.elgamal.ElGamalCiphertext) :
    Shared0U64.Insts.CoreOpsArithMulSharedBElGamalCiphertextElGamalCiphertext.mul n c =
      ok (ofNat n.val • c.toSpec).toRust := by
  simp [Shared0U64.Insts.CoreOpsArithMulSharedBElGamalCiphertextElGamalCiphertext.mul,
    Shared0U64.Insts.CoreOpsArithMulSharedBPedersenCommitmentPedersenCommitment.mul,
    Shared0U64.Insts.CoreOpsArithMulSharedBDecryptHandleDecryptHandle.mul,
    curve25519_dalek.scalar.Scalar.Insts.CoreConvertFromU64.from,
    curve25519_dalek.scalar.Scalar.Insts.CoreOpsArithMulSharedBRistrettoPointRistrettoPoint.mul]

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.ElGamal.pubkey_new_eq_keypair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.pubkey_new_eq_keypair

/--
info: 'ZkSdk.ElGamal.keypair_new_eq_keypair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.keypair_new_eq_keypair

/--
info: 'ZkSdk.ElGamal.keygen_with_scalar_eq_keypair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.keygen_with_scalar_eq_keypair

/--
info: 'ZkSdk.ElGamal.keygen_eq_keypair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.keygen_eq_keypair

/--
info: 'ZkSdk.ElGamal.keypair_new_rand_eq_keypair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.keypair_new_rand_eq_keypair

/--
info: 'ZkSdk.ElGamal.keypair_try_from_eq_keypair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 cpFromSlice,
 decompress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.keypair_try_from_eq_keypair

/--
info: 'ZkSdk.ElGamal.keypair_try_from_isKeypair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 H,
 Point,
 cpFromSlice,
 decompress,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.keypair_try_from_isKeypair

/--
info: 'ZkSdk.ElGamal.encrypt_eq_encrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.encrypt_eq_encrypt

/--
info: 'ZkSdk.ElGamal.encrypt_with_eq_encrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.encrypt_with_eq_encrypt

/--
info: 'ZkSdk.ElGamal.decrypt_eq_decrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.decrypt_eq_decrypt

/--
info: 'ZkSdk.ElGamal.decrypt_u32_eq_decrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.decrypt_u32_eq_decrypt

/--
info: 'ZkSdk.ElGamal.pubkey_encrypt_eq_encrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.pubkey_encrypt_eq_encrypt

/--
info: 'ZkSdk.ElGamal.pubkey_encrypt_with_eq_encrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.pubkey_encrypt_with_eq_encrypt

/--
info: 'ZkSdk.ElGamal.pubkey_encrypt_u64_eq_encrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.pubkey_encrypt_u64_eq_encrypt

/--
info: 'ZkSdk.ElGamal.pubkey_encrypt_with_u64_eq_encrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 H,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.pubkey_encrypt_with_u64_eq_encrypt

/--
info: 'ZkSdk.ElGamal.secret_decrypt_eq_decrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.secret_decrypt_eq_decrypt

/--
info: 'ZkSdk.ElGamal.secret_decrypt_u32_eq_decrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.secret_decrypt_u32_eq_decrypt

/--
info: 'ZkSdk.ElGamal.ciphertext_add_amount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.ciphertext_add_amount

/--
info: 'ZkSdk.ElGamal.ciphertext_subtract_amount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 G,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.ciphertext_subtract_amount

/--
info: 'ZkSdk.ElGamal.ciphertext_decrypt_eq_decrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.ciphertext_decrypt_eq_decrypt

/--
info: 'ZkSdk.ElGamal.ciphertext_decrypt_u32_eq_decrypt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.ciphertext_decrypt_u32_eq_decrypt

/--
info: 'ZkSdk.ElGamal.ciphertext_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 instAddCommGroupPoint]
-/
#guard_msgs (whitespace := lax) in #print axioms ZkSdk.ElGamal.ciphertext_add

/--
info: 'ZkSdk.ElGamal.ciphertext_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 instAddCommGroupPoint]
-/
#guard_msgs (whitespace := lax) in #print axioms ZkSdk.ElGamal.ciphertext_sub

/--
info: 'ZkSdk.ElGamal.ciphertext_mul_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.ciphertext_mul_scalar

/--
info: 'ZkSdk.ElGamal.scalar_mul_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.scalar_mul_ciphertext

/--
info: 'ZkSdk.ElGamal.ciphertext_mul_u64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.ciphertext_mul_u64

/--
info: 'ZkSdk.ElGamal.u64_mul_ciphertext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Point,
 ell_prime,
 instAddCommGroupPoint,
 instModulePoint]
-/
#guard_msgs in #print axioms ZkSdk.ElGamal.u64_mul_ciphertext
