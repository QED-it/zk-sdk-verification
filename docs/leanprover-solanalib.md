# Verification pipelines: ours vs `leanprover-solanalib`

Written 2026-07-28, updated 2026-07-30. Compares our source-level pipeline against
[`solana-foundation/leanprover-solanalib`](https://github.com/solana-foundation/leanprover-solanalib)
at commit `6c115ef` (2026-06-17, Apache-2.0), and maps what each can and cannot reach across
Solana's execution surface.

**Verdict: do not adopt solanalib as a dependency.** No overlap with Track A, marginal overlap
with Track B, and a versioning policy that conflicts with our pinning discipline. One thing is
worth taking (§Worth taking). Two scope facts surfaced by the comparison have been folded into
the proposal (§Proposal changes).

---

## The two pipelines

```
Rust source ──Charon──▶ LLBC ──Aeneas──▶ functional Lean model ──▶ Spec      ← ours
     │
   rustc/LLVM sBPF backend
     ▼
  deployed .so ──spinoza lift──▶ BpfBin ──▶ sBPF interpreter ──?──▶ Spec     ← theirs
                                                                └ refinement,
                                                                  unbuilt
```

The difference is what the theorem is *about*: a functional model of the source, versus a
machine executing bytecode. Everything else follows from that.

| | Source-level (ours) | Artifact-level (theirs) |
|---|---|---|
| Covers the compiler | no - trusts rustc's sBPF backend | yes, that is the point |
| Abstraction boundary | types survive, so `RistrettoPoint` stays opaque and curve math is axiomatizable at a clean seam | none - limbs and loops, no place to cut |
| Statement shape | group elements and scalars, so A2/A3 are directly expressible | memory bytes; needs a spec layer plus refinement merely to *state* B2.2 |
| Reasoning infrastructure | Aeneas ships `scalar_tac`, `progress`, the `Result` monad | interpreter and decoder only; loop invariants over machine states by hand |
| Coverage limits | safe-Rust subset; `unsafe`/SIMD must be hand-modeled or axiomatized | none - bytecode is bytecode, `unsafe` included |
| Proves what ships | no - the deployed `.so` need not be built from the verified commit | yes, modulo the JIT |
| Durability | tracks source commits, survives recompiles | any recompile invalidates it |
| Effort scaling | with source complexity | with instruction count |

---

## Solana's execution surface, and what each pipeline reaches

Three categories the runtime treats differently. The terminology matters: the ZK ElGamal Proof
program is a **builtin**, not a precompile.

### Precompiles - exactly three

| Program | ID | Verifies |
|---|---|---|
| Ed25519 | `Ed25519SigVerify111111111111111111111111111` | ed25519 signatures |
| Secp256k1 | `KeccakSecp256k11111111111111111111111111111` | secp256k1 pubkey recovery (ecrecover) |
| Secp256r1 | `Secp256r1SigVerify1111111111111111111111111` | secp256r1 / NIST P-256, up to 8 per instruction (SIMD-0048/0075, Agave 2.2) |

Native validator code. They bypass the sBPF VM entirely and are **not CPI-callable**.

### Builtin (native) programs

System `11111111111111111111111111111111`, Vote, Stake, Config, Compute Budget, Address Lookup
Table, the BPF loaders, and **ZK ElGamal Proof** `ZkE1Gama1Proof11111111111111111111111111111`.
In-process in the validator, CPI-callable. Config and Address Lookup Table are migrating to
Core BPF (SIMD-0088 procedure, SIMD-0128 for ALT); Stake is proposed (SIMD-0196).

### Syscalls

`sol_log_`, `sol_memcpy_`, `sol_memcmp_`, `sol_sha256`, `sol_keccak256`, `sol_poseidon`,
`sol_secp256k1_recover`, `sol_curve_*`, `sol_alt_bn128_*`, `sol_invoke_signed_*`,
`sol_get_*_sysvar`, PDA derivation. Native code reachable *from inside* sBPF. Not programs.

### Reach

| Surface | Ours (source-level) | Theirs (artifact-level) |
|---|---|---|
| Precompiles | yes in principle - ordinary Rust in agave | **never** - no ELF to lift, and they bypass the VM so they are not even instructions the interpreter could step |
| Builtins (unmigrated) | yes, given a runtime-API boundary | **no** - native code, no bytecode |
| Builtins (Core BPF migrated) | yes | yes - migration makes them liftable |
| Deployed BPF programs | yes | yes - the only place it works today |
| Syscalls | opaque externs, hand-modeled in `FunsExternal` | **unmodeled** (see §Syscalls) |

The direction of travel matters. Core BPF migration moves *simple* programs (Config, ALT,
Stake) into artifact-level reach, while cryptography goes the other way - Secp256r1 was made
native precisely because sBPF was too slow. Their pipeline gains coverage where the logic is
easy and loses it where the cryptography is.

---

## Our pipeline: where it stands

Working today: Charon and Aeneas built from pinned commits, `verification/scope.toml` selecting
what is translated, and a worked slice - the Pedersen types extract, and
`verification/SolanaZkSdk/Bridge.lean` proves `PedersenCommitment = CT.Curve.Point` by `rfl`,
so extracted code is typed against the trusted curve interface rather than fresh axioms.

### Where our scope sits in the taxonomy

**Track A - `zk-elgamal-proof`.** `vendor/zk-elgamal-proof` has no `program/` directory, only
`zk-sdk`, `zk-sdk-pod`, `interface`, `zk-keygen`, `clients-js`. The on-chain program is a
builtin, per `vendor/zk-elgamal-proof/interface/src/lib.rs:15`:

```
//! [`program`]: https://github.com/anza-xyz/agave/blob/master/programs/zk-elgamal-proof/src/lib.rs
```

We verify the `zk-sdk` library the builtin links, not the builtin. The residual wrapper -
instruction dispatch, proof-data deserialization, context-state writing - is trusted, and stays
narrow because A2 verifies the `verify` functions it dispatches to.

**Track B - `token-2022`.** Neither precompile nor builtin: an ordinary deployed BPF program,
`TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb` (`vendor/token-2022/interface/src/lib.rs:29`),
built via `cargo build-sbf` (`program/Cargo.toml:63`), under BPF Loader Upgradeable. Three
consequences:

- the **only** part of our scope with real sBPF bytecode, so the only place artifact-level
  applies at all;
- **no runtime-API problem** - written against `solana-program` with a normal entrypoint, a
  better Aeneas fit than any builtin, which is why Track B is the tractable track;
- **upgradeable**, a trust gap distinct from the compiler one. Our proof binds to a source
  commit; nothing ties that commit to the bytecode live under that address. The upgrade-authority
  arrangement is worth confirming and stating: "verified" means "verified at commit `2ef1574`".

### What could be added later

None of this is CT scope. It is what the M0 infrastructure could be pointed at afterwards.

The thing that makes ZK ElGamal Proof tractable is not that it is a builtin - it is the
**library/wrapper split**: the cryptography lives in `zk-sdk`, a standalone near-pure crate,
behind a thin program wrapper. No other builtin has that shape. The rest are written directly
against agave's runtime API (`InvokeContext`, `TransactionContext`, `BorrowedAccount`), which is
stateful and thick with `RefCell` interior mutability - precisely Aeneas's weak spot. Transfer
therefore costs a hand-modeled runtime boundary first: the same `FunsExternal` pattern we
already use, but larger and stateful.

| Target | Fit | Note |
|---|---|---|
| **Compute Budget** | best proof-of-concept | instruction-data parse to limits/prices/fees, saturating integer math. Small, pure, crisp properties (deterministic, no overflow) |
| **Address Lookup Table** | strategic | slot-based activation cooldown, bounds-checked extension. Migrating to Core BPF, so it becomes reachable at *both* levels - the natural venue for the source-to-artifact refinement theorem nobody has built |
| **System** | highest value | lamport conservation, allocate/assign rules, nonce advance. The invariant shape we already work in; blocked on the runtime boundary more than on its own logic |
| **Stake** | big both ways | stake conservation, warmup/cooldown arithmetic. Core BPF migration proposed |
| **BPF loader** | the interesting one | its ELF/sBPF *verifier* is the security-critical part, and the one place solanalib's work already lands (`step_ne_err`). A source-level proof of the loader's verifier and their ISA semantics would genuinely compose |
| **Precompiles** | partial by design | ordinary Rust, but thin wrappers over `curve25519-dalek` / `libsecp256k1` / P-256 - the `unsafe`-and-SIMD code we axiomatize anyway. What we would get is the wrapper: instruction-data layout, offset arithmetic, count and bounds checks. That is the right half - precompile bugs historically live in offset parsing, not curve math |

---

## Syscalls

Opposite situations for the two pipelines.

**Ours - a good fit, already handled by design.** Syscalls surface in Rust as `extern "C"`
declarations. Charon sees opaque externs, Aeneas emits them opaque, and we hand-model them in
`FunsExternal` - the existing M0 gap-inventory mechanism. The set is small, enumerable, stable
and documented, so each becomes a clean Tier 2 entry with a differential test.

On the CT path it is genuinely light. Grepping the confidential extension directories gives 33
`msg!` (to `sol_log_`, effect-free for integrity properties, model as a no-op) and one
`invoke(` - the CPI, which is B3.5's transfer hook and the only one carrying weight. The wider
program adds `sol_memcpy_`/`sol_memcmp_` and sysvar reads.

**Theirs - an unmodeled hole.** Zero occurrences of "syscall" anywhere in solanalib. `callImm`
(opcode `0x85`, `Solanalib/SBPF/Decoder.lean:157`) is dispatched by `evalCallImm`
(`Interpreter.lean:310`) against a function map: internal calls only. The instant lifted
bytecode hits a real syscall the model has nothing to step - covering every `msg!`, memcpy, CPI
and sysvar read, which is most of what a real program does. Their differential testing against
a reference VM passes because it exercises syscall-free instruction sequences.

The structural point underneath: a syscall model *is* a hand-written trusted model of native
validator code, the same species of artifact as our `FunsExternal`. Artifact-level never escapes
hand-modeling; it relocates it to a worse boundary, describing effects on raw memory instead of
on typed values.

---

## Why artifact-level does not substitute for our approach

**Track A: inapplicable, not merely harder.** A1-A3 - every sigma verifier, the Bulletproofs
verifier, the transcript, the extractors - has no `.text` section to lift, because the program
is a builtin. There is no artifact-level route to Track A at any cost.

**Track B: an artifact exists, but the tooling does not reach.** Three barriers:

1. **The abstraction boundary M0 depends on disappears.** Axiomatizing curve arithmetic works
   because `RistrettoPoint` is a *type* Aeneas hands us as an opaque external - the mechanism in
   `SolanaZkSdk/TypesExternal.lean`. Bytecode has no types, only loops over 64-bit limbs.
   Axiomatizing there means proving "these ~4,000 instructions compute a multiscalar mul", i.e.
   the bytecode-level refinement proof we would be there to avoid.
2. **No program logic.** They ship a decoder, a fuel-bounded small-step `bpfInterp`, and one
   safety theorem (`step_ne_err`, OOPSLA 2025 Lemma 6.4). No Hoare logic, no separation logic,
   no VC generator.
3. **It sits beneath our work, not instead of it.** Merely *stating* B2.2 `value_conservation`
   over bytecode requires a map from memory bytes to encrypted balances - a spec layer plus a
   refinement. Artifact-level adds a layer below the source-level proof; it does not replace it.

**The compiler gap, and why artifact-level does not currently close it.** The genuine gap
artifact-level addresses is the compiler: nothing in our source-level plan says rustc's sBPF
backend preserves semantics. But the validator **JIT-compiles to x86-64 and does not run an
interpreter**. A proof about `bpfInterp` covers real execution only if the JIT correspondence
holds, and their roadmap lists x86-64 JIT correspondence as outstanding, along with an
unreconciled PQR high-multiply edge case against agave's `solana-sbpf`. Today this trades "trust
rustc's backend" for "trust the JIT plus a differentially-tested interpreter model".

**The bounded experiment that would pay.** For evidence the compiler assumption is non-vacuous:
take one B1 function with no curve math and short straight-line control flow -
`decode_proof_instruction_checked` is the natural candidate, being byte and discriminant
comparisons - lift its bytecode with [`spinoza`](https://github.com/lgalabru/spinoza) `lift`,
and prove it refines the Aeneas model B1 already produces. Roughly a week as a compiler-trust
spot check, and a strong artifact for the M0 presentation. As a verification strategy for CT it
is a different multi-year project.

---

## Solanalib as a library

A Lean 4 library of Solana primitives, aiming to be "for Solana what Mathlib is for
mathematics". Self-described status: **"purely experimental - exploring framework shape."**

| | |
|---|---|
| Library Lean LOC | 2,891 (plus 1,005 test) |
| Theorems / lemmas | 68 |
| `sorry` / `axiom` | 0 / 0 |
| Lean toolchain | `leanprover/lean4:v4.31.0` - same as ours |
| Mathlib | `v4.31.0` - same as ours |

Toolchain compatibility is not the obstacle.

| Layer | LOC | Relevance to CT |
|---|---|---|
| `Primitives/` (Pubkey, Lamports, Time) | 145 | `Pubkey` is a bare `ByteArray` wrapper; the 32-byte length is not enforced in the type |
| `Numeric/Fraction` (Q68.60 fixed-point) | 226 | none - interest / scaled-UI math |
| `Account/` | 201 | **lamport** credit/debit and conservation. Not SPL token accounts, not encrypted balances |
| `Instruction/` | 83 | `Instruction`, `AccountMeta`, `signers`, `writables`. A sketch |
| `Finance/` (decay, growth, compound interest, withdrawal cap) | 781 | none - DeFi shapes |
| `SBPF/` | 1,379 | sBPF ISA semantics. Their largest asset and the one we can least use |

Absent entirely: curve arithmetic, group theory, ElGamal, Pedersen, transcripts, Token-2022,
confidential transfers. **Track A gets nothing from this library.** Also absent, and all
unchecked roadmap items: PDA derivation, CPI semantics, `ProgramResult`, `Transaction`, sysvars -
exactly what B1.1 (sysvar-path instruction introspection) and B3.6 (`cpi_guard_blocks`) want.

Their roadmap lists "Aeneas integration (source-level path)" as an **unchecked box**; the stated
goal is one pure-math Rust function through Charon/Aeneas with one refinement theorem. We have
already done that.

### Why not a dependency

- Status is "purely experimental". Their `update.yml` runs `lake update` monthly and the roadmap
  wants `lean-toolchain` auto-bumped to follow Mathlib. Our setup is pinned commits,
  sha256-verified downloads and a frozen opam universe; a live dependency on an auto-bumping
  experimental library undermines milestone C's reproducible-build criterion.
- It would add trust surface to the `#print axioms` whitelist for no proof benefit.
- If we ever do depend on it, vendor-pin it through `repos.lock` like everything else.

### Worth taking

**`skills/lean-best-practices/SKILL.md`** (403 lines) - file template, naming conventions,
bundled-structures-over-typeclasses, proof style. Relevant to keeping M0's `Spec/` skeleton
consistent across three people. **Adopted:** `.claude/skills/lean-best-practices/SKILL.md`,
derived from `6c115ef` with Apache-2.0 attribution and a modification notice. Condensed, their
DeFi/Fraction material dropped, extended with our pinning rule, the generated/committed
boundary, the spec-traces-to-protocol-math and `Assumption.lean` citation rules, and the M0 CI
guardrails.

### The inverse: upstreaming

Possibly the higher-value direction. It is the Solana Foundation's own library, and we are ahead
of it on Aeneas integration and (after M0 Step 3) on axiomatized curve and hash primitives - two
of their open roadmap boxes. Offering to upstream buys alignment ahead of the M0 sign-off
presentation. Worth raising with the Solana team.

---

## Proposal changes

Two facts this comparison surfaced, both applied to `docs/full-proposal.md` in commit `8c50d5b`:

1. **Track A verifies `zk-sdk`, a library the on-chain program links, not the program.** Stated
   explicitly, with the B1.2 consequence: we prove token-2022 *reads* a context-state account
   correctly; that its contents reflect a proof that actually verified rests on the trusted
   builtin wrapper.
2. **The compilers were missing from Tier 2**, and the acceptance criterion assumed
   `#print axioms` could see meta-level assumptions. Replaced by three checks (printed axioms,
   cited assumptions as hypotheses, meta-level register). As written it was unsatisfiable:
   `Assumption.lean` entries must be hypotheses for milestone C to substitute discharged
   theorems for them, so they never appear in `#print axioms` at all.

---

## Sources

- [Precompiled Programs](https://solana.com/docs/core/programs/precompiles),
  [Programs](https://solana.com/docs/core/programs)
- [SIMD-0075, secp256r1 precompile](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0075-precompile-for-secp256r1-sigverify.md)
- [SIMD-0128, migrate Address Lookup Table to Core BPF](https://github.com/solana-foundation/solana-improvement-documents/blob/main/proposals/0128-migrate-address-lookup-table-to-core-bpf.md)
- [SIMD-0088, enable Core BPF programs](https://simd.mixy.one/simd/0196-migrate-stake-to-core-bpf/0088-enable-core-bpf-programs.md)
- [`spinoza`](https://github.com/lgalabru/spinoza), solanalib's lift and differential-test harness
