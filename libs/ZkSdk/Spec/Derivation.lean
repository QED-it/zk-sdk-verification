/-
`Spec/Derivation.lean` - confidential key derivation (A1.5). Target: `Derivation`
(`scopes/ZkSdk.toml`). Source: `zk-sdk/src/encryption/derivation.rs`.

The protocol-math spec, derived from the design rather than the Rust, against which the
extracted code is proven. An account's two confidential keys, an ElGamal secret and an AES key,
are derived from input key material `ikm` by HKDF-SHA512 (`Interface/Kdf.lean`): one Extract
under a salt naming the protocol and its version, then one Expand per key under its own `info`.
The separations are stated on what HMAC sees: its keys `Kdf.hmacKey` and its messages.
`Bridge/Derivation.lean` refines `deriveKeys` and `elgamalSecret` to the extracted code.
-/
import ZkSdk.Interface.Kdf
import ZkSdk.Interface.Curve
import Mathlib.Data.List.DropRight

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
    (Kdf.hkdf_isSome _ _ _ (by decide))).1

/-- The AES key of `ikm`: `aeKeyLen` (16) HKDF bytes.
    HKDF does not fail: 16 bytes is within Expand's 255 blocks. -/
def aeKey (ikm : Bytes) : {b : Bytes // b.length = aeKeyLen} :=
  (Kdf.hkdf saltV1 ikm aeInfo aeKeyLen).get
    (Kdf.hkdf_isSome _ _ _ (by decide))

/-- The confidential keys of `ikm`: its ElGamal secret and its AES key. -/
def deriveKeys (ikm : Bytes) : Curve.Scalar × {b : Bytes // b.length = aeKeyLen} :=
  (elgamalSecret ikm, aeKey ikm)

/-! ### A1.5, version separation -/

/-- A1.5, separated versions: the HMAC keys `Kdf.hmacKey (saltOf vᵢ)` of the two salts differ.
    `Kdf.hkdf` sees the salt only through them (`Kdf.hkdf_eq_of_hmacKey_eq`).
    Distinct HMAC keys give unrelated derived keys, with HMAC-SHA512 as a random oracle (a
    scope assumption). -/
abbrev VersionsSeparated (v₁ v₂ : Bytes) : Prop :=
  Kdf.hmacKey (saltOf v₁) ≠ Kdf.hmacKey (saltOf v₂)

/-- A1.5, version separation: two versions of at most 112 bytes (versions are not expected
    to exceed 112 bytes) are separated iff they differ once trailing `0x00` bytes are dropped.
    With the 16-byte prefix, their salts fit in one 128-byte block. -/
theorem versionsSeparated_iff {v₁ v₂ : Bytes} (h₁ : v₁.length ≤ 112) (h₂ : v₂.length ≤ 112) :
    VersionsSeparated v₁ v₂ ↔ v₁.rdropWhile (· == 0) ≠ v₂.rdropWhile (· == 0) := by
  have trim (v : Bytes) : (saltOf v).rdropWhile (· == 0) = saltOf (v.rdropWhile (· == 0)) := by
    simp [saltOf, List.rdropWhile, List.dropWhile_append]
  have key (v : Bytes) (h : v.length ≤ 112) :
      Kdf.hmacKey (saltOf v) = (saltOf (v.rdropWhile (· == 0))).rightpad 128 0 := by
    have hz : v.rtakeWhile (· == 0) = List.replicate (v.rtakeWhile (· == 0)).length 0 :=
      List.eq_replicate_iff.mpr ⟨rfl, fun _ hb => by simpa using List.mem_rtakeWhile_imp hb⟩
    have hv := @List.rdropWhile_append_rtakeWhile _ (· == 0) v
    rw [hz] at hv
    generalize v.rdropWhile (· == 0) = r at hv ⊢
    generalize (v.rtakeWhile (· == 0)).length = t at hv
    subst hv
    simp only [List.length_append, List.length_replicate] at h
    rw [Kdf.hmacKey, ite_eq_left (by simp [saltOf, Kdf.sha512BlockLen]; omega)]
    simp [saltOf, List.rightpad, Kdf.sha512BlockLen]
    omega
  have zeros (l : Bytes) (m : Nat) :
      (l ++ List.replicate m 0).rdropWhile (· == 0) = l.rdropWhile (· == 0) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ', ← List.append_assoc, List.rdropWhile_concat_pos _ _ _ rfl, ih]
  rw [VersionsSeparated, key _ h₁, key _ h₂, not_iff_not]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg (List.rdropWhile (· == 0)) h
  simp only [List.rightpad, zeros, trim, List.rdropWhile_idempotent] at this
  exact List.append_cancel_left this

/-- `v1` and `v2` are separated. -/
example : VersionsSeparated b!"v1" b!"v2" := by
  simp (disch := decide) only [versionsSeparated_iff]
  decide

/-- `v1` and `v1 ‖ 0x00` are not separated. -/
example : ¬VersionsSeparated b!"v1" (b!"v1" ++ [0]) := by
  simp (disch := decide) only [versionsSeparated_iff]
  decide

/-! ### A1.5, usage separation -/

/-- A1.5, keys as HMAC: both keys derive from HMAC under the one PRK, on Expand's first-block
    message `keyInfo ‖ 0x01`:
    - `aeKey` is `HMAC(PRK, aeInfo ‖ 0x01)`, truncated to `aeKeyLen` (16) bytes;
    - `elgamalSecret` is `HMAC(PRK, elgamalInfo ‖ 0x01)`, reduced mod `ℓ`. -/
theorem deriveKeys_hmac (ikm : Bytes) :
    let prk := (Kdf.extract saltV1 ikm).1
    (aeKey ikm).1 = (Kdf.hmac prk (aeInfo ++ [1])).1.take aeKeyLen ∧
      elgamalSecret ikm = Curve.ofBytesWide (Kdf.hmac prk (elgamalInfo ++ [1])).1 := by
  obtain ⟨ae, hae, hae'⟩ := Option.map_eq_some_iff.mp
    (Kdf.hkdf_eq_hmac saltV1 ikm aeInfo (len := aeKeyLen) (by decide))
  obtain ⟨el, hel, hel'⟩ := Option.map_eq_some_iff.mp
    (Kdf.hkdf_eq_hmac saltV1 ikm elgamalInfo (len := Curve.wideLen) (by decide))
  refine ⟨?_, ?_⟩
  · simp [aeKey, hae, hae']
  · simp only [elgamalSecret, hel, Option.get_some, hel']
    rw [List.take_of_length_le (by rw [(Kdf.hmac _ _).2]; rfl)]

/-- A1.5, separated usages: each key is derived from `HMAC(PRK, keyInfo ‖ 0x01)`, under one
    PRK (`deriveKeys_hmac`). Two usages are thus separated when these HMAC messages differ:
    `keyInfo₁ ‖ 0x01 ≠ keyInfo₂ ‖ 0x01`. Distinct HMAC messages give unrelated derived keys, with
    HMAC-SHA512 as a random oracle (a scope assumption). -/
abbrev UsagesSeparated (keyInfo₁ keyInfo₂ : Bytes) : Prop :=
  keyInfo₁ ++ [1] ≠ keyInfo₂ ++ [1]

/-- A1.5, usage separation: two usages are separated iff their infos differ. Unlike the salt,
    HMAC's key, the info is a message: HMAC does not pad it. -/
theorem usagesSeparated_iff {keyInfo₁ keyInfo₂ : Bytes} :
    UsagesSeparated keyInfo₁ keyInfo₂ ↔ keyInfo₁ ≠ keyInfo₂ := by
  simp

/-- `ae` and `elgamal` are separated. -/
theorem usagesSeparated_ae_elgamal : UsagesSeparated aeInfo elgamalInfo :=
  usagesSeparated_iff.mpr (by decide)

-- Axiom pin: a `sorry`, an axiom change, or a missing theorem fails `lake build`, local or CI.
/--
info: 'ZkSdk.Derivation.versionsSeparated_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Kdf.sha512]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Derivation.versionsSeparated_iff

/--
info: 'ZkSdk.Derivation.deriveKeys_hmac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Curve.ell_prime,
 Kdf.sha512]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZkSdk.Derivation.deriveKeys_hmac

/-- info: 'ZkSdk.Derivation.usagesSeparated_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZkSdk.Derivation.usagesSeparated_iff

/--
info: 'ZkSdk.Derivation.usagesSeparated_ae_elgamal' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms ZkSdk.Derivation.usagesSeparated_ae_elgamal

end ZkSdk.Derivation
