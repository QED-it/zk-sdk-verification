# Evaluation: `solana-foundation/leanprover-solanalib`

Evaluated 2026-07-28 against commit `6c115ef` (2026-06-17). Apache-2.0.

**Verdict: do not adopt as a dependency.** No overlap with Track A, marginal overlap with
Track B, and a versioning policy that conflicts with our pinning discipline. Two things are
worth taking without a dependency (see "Worth taking"). The evaluation also surfaced a
scope fact we need to state explicitly regardless (see "Byproduct").

---

## What it is

A Lean 4 library of Solana primitives, aiming to be "for Solana what Mathlib is for
mathematics." Self-described status: **"purely experimental - exploring framework shape."**

| | |
| --- | --- |
| Library Lean LOC | 2,891 (plus 1,005 test) |
| Theorems / lemmas | 68 |
| `sorry` | 0 |
| `axiom` | 0 |
| Lean toolchain | `leanprover/lean4:v4.31.0` - **same as ours** |
| Mathlib | `v4.31.0` - **same as ours** |

Toolchain compatibility is therefore not the obstacle.

## Layer inventory

| Layer | LOC | Relevance to CT |
| --- | --- | --- |
| `Primitives/` (Pubkey, Lamports, Time) | 145 | `Pubkey` is a bare `ByteArray` wrapper; the 32-byte length is not enforced in the type |
| `Numeric/Fraction` (Q68.60 fixed-point) | 226 | none - interest / scaled-UI math |
| `Account/` | 201 | **lamport** credit/debit + conservation. Not SPL token accounts, not encrypted balances |
| `Instruction/` | 83 | `Instruction`, `AccountMeta`, `signers`, `writables`. A sketch |
| `Finance/` (decay, growth, compound interest, withdrawal cap) | 781 | none - DeFi shapes |
| `SBPF/` | 1,379 | sBPF ISA semantics. Their largest asset and the one we can least use (below) |

Absent entirely: curve arithmetic, group theory, ElGamal, Pedersen, transcripts, Token-2022,
confidential transfers. **Track A (A1-A3) gets nothing from this library.**

Also absent, and all unchecked items on their roadmap: PDA derivation, CPI semantics,
`ProgramResult`, `Transaction`, sysvars. Those are exactly what B1.1 (sysvar-path
instruction introspection) and B3.6 (`cpi_guard_blocks`) would want.

## We are ahead of it on the axis that matters

Their roadmap lists "Aeneas integration (source-level path)" as an **unchecked box** - the
stated goal is to run Charon/Aeneas on one pure-math Rust function and prove one refinement
theorem. We have already done this: the Pedersen slice extracts, and
`verification/SolanaZkSdk/Bridge.lean` proves `PedersenCommitment = CT.Curve.Point` by `rfl`.

Their working verification path is **artifact-level** (sBPF bytecode), which is a different
strategy from our **source-level** plan.

## Why artifact-level does not substitute for our approach

### Track A: inapplicable, not merely harder

`vendor/zk-elgamal-proof` contains no `program/` directory - only `zk-sdk`, `zk-sdk-pod`,
`interface`, `zk-keygen`, `clients-js`. The on-chain program lives in agave, per
`vendor/zk-elgamal-proof/interface/src/lib.rs:15`:

```
//! [`program`]: https://github.com/anza-xyz/agave/blob/master/programs/zk-elgamal-proof/src/lib.rs
```

It is a **builtin compiled into the validator**, not deployed sBPF bytecode. A1-A3 - every
sigma verifier, the Bulletproofs verifier, the transcript, the extractors - has no `.text`
section to lift. There is no artifact-level route to Track A, at any cost.

### Track B: an artifact exists, but the tooling does not reach

Token-2022 *is* deployed sBPF (`vendor/token-2022/program/Cargo.toml:63`, built via
`cargo build-sbf`), so B1-B3 could in principle be attacked at artifact level. Three barriers:

1. **The abstraction boundary M0 depends on disappears.** Axiomatizing curve arithmetic
   works because `RistrettoPoint` is a *type* Aeneas hands us as an opaque external - the
   mechanism in `SolanaZkSdk/TypesExternal.lean`. Bytecode has no types, only loops over
   64-bit limbs. Axiomatizing there means proving "these ~4,000 instructions compute a
   multiscalar mul," i.e. the bytecode-level refinement proof we would be there to avoid.
   The clean cut M0 is designed around exists only at source level.
2. **No program logic.** They ship a decoder, a fuel-bounded small-step `bpfInterp`, and one
   safety theorem (`step_ne_err`, OOPSLA 2025 Lemma 6.4). No Hoare logic, no separation
   logic, no VC generator. Reasoning about a CT transfer trace means hand-rolling loop
   invariants over register-and-memory states.
3. **It sits beneath our work, not instead of it.** Merely *stating* B2.2
   `value_conservation` over bytecode requires a map from memory bytes to encrypted
   balances - a spec layer plus a refinement. Artifact-level adds a layer below the
   source-level proof; it does not replace it.

### The compiler gap, and why artifact-level does not currently close it

The genuine gap artifact-level addresses is the compiler: nothing in our source-level plan
says `rustc`'s sBPF backend preserves semantics. Two notes:

- That gap is **not explicit in our Tier 2 list** (proposal line 269) - it is implicitly
  folded into "the Solana runtime." It will never appear in `#print axioms` because it is
  not a Lean axiom. Milestone C's acceptance criterion demands the printed assumption set
  equal Tier 1 + Tier 2 exactly, so the meta-level assumptions need stating in prose.
- **The validator JIT-compiles to x86-64; it does not run an interpreter.** A proof about
  `bpfInterp` covers real execution only if the JIT correspondence holds, and their roadmap
  lists x86-64 JIT correspondence as outstanding, along with an unreconciled PQR
  high-multiply edge case against agave's `solana-sbpf`. Today this trades "trust rustc's
  backend" for "trust the JIT plus a differentially-tested interpreter model."

### The bounded artifact-level experiment that would pay

If we want evidence the compiler assumption is non-vacuous: take one B1 function with no
curve math and short straight-line control flow - `decode_proof_instruction_checked` is the
natural candidate, being byte and discriminant comparisons - lift its bytecode with
[`spinoza`](https://github.com/lgalabru/spinoza) `lift`, and prove it refines the Aeneas
model B1 already produces. Roughly a week, scoped as a compiler-trust spot check, and a
strong artifact for the M0 presentation. Scoped as a verification strategy for CT, it is a
different multi-year project.

## Worth taking (without a dependency)

1. **`skills/lean-best-practices/SKILL.md`** (403 lines) - file template, naming conventions,
   the `abbrev` / `notation` / `UInt64` trade-offs, bundled-structures-over-typeclasses, and
   numeric-bridge discipline. Relevant to keeping M0's `Spec/` skeleton consistent across
   three people. **Adopted:** `.claude/skills/lean-best-practices/SKILL.md`, derived from
   `6c115ef` with Apache-2.0 attribution and a modification notice. Condensed, with their
   DeFi/Fraction material dropped, and extended with our pinning rule, the generated/committed
   boundary, the spec-traces-to-protocol-math and `Assumption.lean` citation rules, and the M0
   CI guardrails.
2. **The dual-representation pattern** (`Lamports = UInt64` beside `LamportsUnchecked = Nat`,
   no-overflow obligations in operation signatures, `_toNat` bridge lemmas) - **evaluated and
   rejected.** Aeneas already ships the bridge (`UScalar.val : ℕ`, `UScalar.hBounds`,
   `scalar_tac`), a parallel `UInt64` layer would be a third representation, and upstream's
   precondition style makes overflow unrepresentable where Aeneas correctly models it as a
   reachable `Result` failure - so adopting it would assume B2.1 rather than prove it. Kept:
   the convention of stating conservation at `ℕ` level. Rules and file/line citations are in
   the vendored skill's §Numerics, which replaces upstream's §"Bounded types".

## Why not a dependency

- Status is "purely experimental." Their `update.yml` runs `lake update` monthly, and the
  roadmap wants `lean-toolchain` auto-bumped to follow Mathlib. Our setup story is pinned
  commits, sha256-verified downloads, and a frozen opam universe; a live dep on an
  auto-bumping experimental library undermines milestone C's reproducible-build criterion.
- It would add trust surface to the `#print axioms` whitelist for no proof benefit.
- If we ever do depend on it, vendor-pin it through `repos.lock` like everything else.

## The inverse: upstreaming

Possibly the higher-value direction. It is the Solana Foundation's own library, and we are
ahead of it on Aeneas integration and (after M0 Step 3) on axiomatized curve and hash
primitives - two of their open roadmap boxes. Offering to upstream buys alignment ahead of
the M0 sign-off presentation. Worth raising with the Solana team.

## Byproduct: a scope fact to state explicitly

Track A verifies `zk-sdk`, a crate the on-chain program **links**, not the on-chain program
itself. The program is an agave builtin. Our assumption set should say so plainly, since
"we verified the ZK ElGamal Proof program" would overstate what the pinned commit contains.
