/-
`Spec/Derivation.lean` - confidential key derivation (A1.5). Target: `Derivation`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/encryption/derivation.rs`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code is proven. An account's two confidential keys, an ElGamal secret and an AES key,
are derived from input key material `ikm` by HKDF-SHA512 (`Interface/Kdf.lean`): one Extract
under a salt naming the protocol and its version, then one Expand per key under its own `info`.
The separations are stated on what HMAC sees: `Kdf.hmacKey` and `Kdf.expandBlockMsg`.
`Bridge/Derivation.lean` refines `deriveKeys` to the extracted code.
-/
import ZkSdk.Interface.Kdf
import ZkSdk.Interface.Curve

/- Everything downstream of the `sha512` axiom is noncomputable. -/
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

/-- The ElGamal secret of `ikm`: `wideLen` (64) HKDF bytes, reduced mod `ℓ`.
    HKDF does not fail: 64 bytes is within Expand's 255 blocks. -/
def elgamalSecret (ikm : Bytes) : Curve.Scalar :=
  Curve.ofBytesWide ((Kdf.hkdf saltV1 ikm elgamalInfo Curve.wideLen).get
    (by simp [Kdf.hkdf, Kdf.expand, Kdf.sha512OutLen, Curve.wideLen])).1

/-- The AES key of `ikm`: `aeKeyLen` (16) HKDF bytes.
    HKDF does not fail: 16 bytes is within Expand's 255 blocks. -/
def aeKey (ikm : Bytes) : {b : Bytes // b.length = aeKeyLen} :=
  (Kdf.hkdf saltV1 ikm aeInfo aeKeyLen).get
    (by simp [Kdf.hkdf, Kdf.expand, Kdf.sha512OutLen, aeKeyLen])

/-- The confidential keys of `ikm`: its ElGamal secret and its AES key. -/
def deriveKeys (ikm : Bytes) : Curve.Scalar × {b : Bytes // b.length = aeKeyLen} :=
  (elgamalSecret ikm, aeKey ikm)

/-! ### A1.5, version separation -/

/-- A1.5, separated versions: the HMAC keys `Kdf.hmacKey (saltOf vᵢ)` of the two salts differ.
    `Kdf.hkdf` sees the salt only through them (`hkdf_eq_of_hmacKey_eq`).
    Distinct HMAC keys give unrelated derived keys, by HMAC's pseudorandomness (a scope
    assumption). -/
abbrev VersionsSeparated (v₁ v₂ : Bytes) : Prop :=
  Kdf.hmacKey (saltOf v₁) ≠ Kdf.hmacKey (saltOf v₂)

/-- A1.5, version separation: `Kdf.hkdf` sees the salt only through `Kdf.hmacKey`.
    Salts with the same HMAC key give the same output.
    So `VersionsSeparated` is necessary for distinct keys.
    It is sufficient by HMAC's pseudorandomness, a scope assumption. -/
theorem hkdf_eq_of_hmacKey_eq {s₁ s₂ : Bytes} (h : Kdf.hmacKey s₁ = Kdf.hmacKey s₂)
    (ikm info : Bytes) (len : Nat) :
    Kdf.hkdf s₁ ikm info len = Kdf.hkdf s₂ ikm info len := by
  simp [Kdf.hkdf, Kdf.extract, Kdf.hmac, h]

/-- A1.5, version separation: versions `v1` and a next `v2` have separated salts. -/
theorem versionsSeparated_v1_v2 : VersionsSeparated b!"v1" b!"v2" := by
  decide

/-- A1.5, version separation. The limit of version separation: HMAC zero-pads its key to a
    128-byte block, so `v1` and `v1 ‖ 0x00` give the same HMAC key, hence the same HKDF output
    (`hkdf_eq_of_hmacKey_eq`). -/
theorem not_versionsSeparated_v1_v1_zero : ¬VersionsSeparated b!"v1" (b!"v1" ++ [0]) := by
  decide

/-! ### A1.5, usage separation -/

/-- A1.5, usage separation: both keys are HMAC under the one PRK, on distinct messages.
    HMAC's pseudorandomness (a scope assumption) then makes them independent. -/
theorem deriveKeys_hmac (ikm : Bytes) :
    let prk := (Kdf.extract saltV1 ikm).1
    (aeKey ikm).1 = (Kdf.hmac prk (aeInfo ++ [1])).1.take aeKeyLen ∧
      elgamalSecret ikm = Curve.ofBytesWide (Kdf.hmac prk (elgamalInfo ++ [1])).1 ∧
      aeInfo ++ [1] ≠ elgamalInfo ++ [1] := by
  obtain ⟨ae, hae, hae'⟩ := Option.map_eq_some_iff.mp
    (hkdf_eq_hmac saltV1 ikm aeInfo (len := aeKeyLen) (by decide))
  obtain ⟨el, hel, hel'⟩ := Option.map_eq_some_iff.mp
    (hkdf_eq_hmac saltV1 ikm elgamalInfo (len := Curve.wideLen) (by decide))
  refine ⟨?_, ?_, by decide⟩
  · simp [aeKey, hae, hae']
  · simp only [elgamalSecret, hel, Option.get_some, hel']
    rw [List.take_of_length_le (by rw [(Kdf.hmac _ _).2]; rfl)]

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.Derivation.hkdf_eq_of_hmacKey_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Kdf.sha512]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Derivation.hkdf_eq_of_hmacKey_eq

/-- info: 'ZkSdk.Derivation.versionsSeparated_v1_v2' depends on axioms: [Kdf.sha512] -/
#guard_msgs in #print axioms ZkSdk.Derivation.versionsSeparated_v1_v2

/--
info: 'ZkSdk.Derivation.not_versionsSeparated_v1_v1_zero' depends on axioms: [Kdf.sha512]
-/
#guard_msgs in #print axioms ZkSdk.Derivation.not_versionsSeparated_v1_v1_zero

/--
info: 'ZkSdk.Derivation.hkdf_eq_of_expandBlockMsg_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Kdf.sha512]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Derivation.hkdf_eq_of_expandBlockMsg_eq

/-- info: 'ZkSdk.Derivation.usagesSeparated_ae_elgamal' does not depend on any axioms -/
#guard_msgs in #print axioms ZkSdk.Derivation.usagesSeparated_ae_elgamal

end ZkSdk.Derivation
