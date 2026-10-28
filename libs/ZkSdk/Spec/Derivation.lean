/-
`Spec/Derivation.lean` - confidential key derivation (A1.5). Target: `Derivation`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/encryption/derivation.rs`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code is proven. An account's two confidential keys, an ElGamal secret and an AES key,
are derived from input key material `ikm` by HKDF-SHA512 (`Interface/Kdf.lean`): one Extract
under a salt naming the protocol and its version, then one Expand per key under its own `info`.
`Bridge/Derivation.lean` refines `deriveKeys` to the extracted code.
-/
import ZkSdk.Interface.Kdf
import ZkSdk.Interface.Curve

/- Everything downstream of the `hkdf` axiom is noncomputable. -/
noncomputable section

namespace ZkSdk.Derivation

/-- The HKDF salt of protocol version `v`: the protocol's name, then the version. -/
def saltOf (v : Bytes) : Bytes := b!"solana-conf-bal/" ++ v
/-- The HKDF salt, of version `v1`. -/
def saltV1 : Bytes := saltOf b!"v1"
/-- The HKDF `info` of the AES key. -/
def aeInfo : Bytes := b!"ae"
/-- The HKDF `info` of the ElGamal secret. -/
def elgamalInfo : Bytes := b!"elgamal"
/-- The AES key length: 16 bytes (AES-128). -/
def aeKeyLen : Nat := 16

/-! ### A1.5, key derivation -/

/-- Accepted input key material: at least 32 bytes, a secret key's length, and at most 65535. -/
abbrev IsIkm (ikm : Bytes) : Prop := 32 ≤ ikm.length ∧ ikm.length ≤ 65535

/-- The ElGamal secret of `ikm`: `wideLen` (64) HKDF bytes, reduced mod `ℓ`. -/
def elgamalSecret (ikm : Bytes) : Curve.Scalar :=
  Curve.ofBytesWide (Kdf.hkdf saltV1 ikm elgamalInfo Curve.wideLen).1

/-- The AES key of `ikm`: `aeKeyLen` (16) HKDF bytes. -/
def aeKey (ikm : Bytes) : {b : Bytes // b.length = aeKeyLen} :=
  Kdf.hkdf saltV1 ikm aeInfo aeKeyLen

/-- The confidential keys of `ikm`: its ElGamal secret and its AES key, or `none` for an `ikm`
    that is not accepted. -/
def deriveKeys (ikm : Bytes) : Option (Curve.Scalar × {b : Bytes // b.length = aeKeyLen}) :=
  if IsIkm ikm then some (elgamalSecret ikm, aeKey ikm) else none

/-! ### A1.5, version separation -/

/-- HMAC-SHA512's block length: 128 bytes.
    To compute `HMAC(key, msg)`, a `key` shorter than 128 bytes is zero-padded to 128 bytes. -/
def hmacBlockLen : Nat := 128

/-- The key HMAC uses for `HMAC(k, msg)`.
    For a `k` of at most `hmacBlockLen` bytes: `k` zero-padded to `hmacBlockLen` bytes.
    A longer `k` is hashed first; not modeled. -/
def hmacKey (k : Bytes) : Bytes := k.rightpad hmacBlockLen 0

/-- A1.5, separated versions: both salts fit in one HMAC block (`hmacBlockLen` bytes), and
    their padded keys `hmacKey (saltOf vᵢ)` differ. HKDF-Extract computes
    `HMAC(saltOf vᵢ, ikm)`, and HMAC keys on `hmacKey (saltOf vᵢ)`, so distinct padded keys
    give unrelated PRKs, by HMAC's pseudorandomness (a scope assumption). -/
abbrev VersionsSeparated (v₁ v₂ : Bytes) : Prop :=
  (saltOf v₁).length ≤ hmacBlockLen ∧ (saltOf v₂).length ≤ hmacBlockLen ∧
    hmacKey (saltOf v₁) ≠ hmacKey (saltOf v₂)

/-- A1.5, version separation: versions `v1` and a next `v2` have separated salts. -/
theorem versionsSeparated_v1_v2 : VersionsSeparated b!"v1" b!"v2" := by
  decide

/-- A1.5, version separation. The limit of version separation: HMAC zero-pads its key to a
    128-byte block, so `v1` and `v1 ‖ 0x00` give the same HMAC key, hence the same `PRK`. -/
theorem not_versionsSeparated_v1_v1_zero : ¬VersionsSeparated b!"v1" (b!"v1" ++ [0]) := by
  decide

/-! ### A1.5, usage separation -/

/-- The message HMAC hashes for HKDF-Expand's first block, `T(1) = HMAC(PRK, info ‖ 0x01)`. An
    output of at most 64 bytes, SHA-512's output length, is `T(1)` truncated, so only `T(1)`
    matters here: the AES key is 16 bytes and the ElGamal secret 64. -/
def expandMsg (info : Bytes) : Bytes := info ++ [1]

/-- A1.5, separated usages: the messages `expandMsg infoᵢ` differ. HKDF-Expand computes
    `Tᵢ(1) = HMAC(PRK, expandMsg infoᵢ)` under the same `PRK`, where HMAC does not pad the
    message. So distinct messages give unrelated `Tᵢ(1)`, by HMAC's pseudorandomness (a scope
    assumption). -/
abbrev UsagesSeparated (info₁ info₂ : Bytes) : Prop := expandMsg info₁ ≠ expandMsg info₂

/-- A1.5, usage separation: the AES key and the ElGamal secret have separated `info`s. -/
theorem usagesSeparated_ae_elgamal : UsagesSeparated aeInfo elgamalInfo := by
  decide

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/-- info: 'ZkSdk.Derivation.versionsSeparated_v1_v2' does not depend on any axioms -/
#guard_msgs in #print axioms ZkSdk.Derivation.versionsSeparated_v1_v2

/-- info: 'ZkSdk.Derivation.not_versionsSeparated_v1_v1_zero' does not depend on any axioms -/
#guard_msgs in #print axioms ZkSdk.Derivation.not_versionsSeparated_v1_v1_zero

/-- info: 'ZkSdk.Derivation.usagesSeparated_ae_elgamal' does not depend on any axioms -/
#guard_msgs in #print axioms ZkSdk.Derivation.usagesSeparated_ae_elgamal

end ZkSdk.Derivation
