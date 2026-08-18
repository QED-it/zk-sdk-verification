# Verification infrastructure

These diagrams show how source becomes a Lean model, how that model relates to the
hand-written specification, and what the differential harness does today. The trust boundary
is recorded in `verification/gaps.toml` and rendered in `docs/trust-boundary.md`. The detailed
work required to make each path clean and independently testable is tracked in
[`extraction-roadmap.md`](extraction-roadmap.md).

## Extraction and provenance

The pinned checkout is never patched in place. Extraction runs from a detached derived
worktree, and the run manifest records the exact source, tools, patches, arguments, outputs,
and verdicts.

```mermaid
flowchart TD
    Lock[repos.lock<br/>source and tool revisions] --> Fetch[scripts/fetch-repos.sh]
    Fetch --> Source[vendor/zk-elgamal-proof<br/>pristine pinned checkout]
    Fetch --> Tools[vendor/charon + vendor/aeneas<br/>pinned translators]

    Scope[verification scope files<br/>start points and opaque boundary] --> Extract[scripts/extract.py]
    Manifest[patches/extraction/manifest.toml<br/>reviewed transformations] --> Extract
    Source --> Extract
    Tools --> Extract

    Extract --> Derived[detached derived worktree<br/>pre-extraction patches applied]
    Derived --> Charon[Charon]
    Charon --> LLBC[LLBC]
    LLBC --> Aeneas[Aeneas]
    Aeneas --> Staged[staged Lean output<br/>post-extraction patches applied]

    Staged --> Check{usable model?}
    Check -->|yes| Generated[committed SolanaZkSdk<br/>Types.lean and Funs.lean]
    Check -->|no| Blockers[GAPS.md, logs, summary.tsv<br/>classified blockers]

    Extract --> Provenance[run-manifest.json<br/>revisions, patch and output hashes]
    Ledger[verification/gaps.toml<br/>canonical gap ledger] --> Trust[docs/trust-boundary.md]
    Blockers --> Ledger
    Generated --> Drift[local byte-for-byte<br/>re-extraction check]
    Drift --> FutureCI[future cached CI check<br/>tracked as EX-00F]
```

The committed generated model is accepted only when extraction produces a usable result. A
failed extraction cannot overwrite the last usable model. The re-extraction check is currently
run locally: building Charon's full eight-platform MIR sysroots on each hosted CI runner proved
too slow. Restoring a fast cached CI check is tracked as EX-00F.

## Lean model, specification, and trust boundary

`CtVerification` is hand-written protocol intent. `SolanaZkSdk` is the Aeneas-generated Rust
model. External files connect types and operations that cannot be translated to explicitly
trusted interfaces. The ultimate refinement theorem must connect an extracted function to its
independent specification.

```mermaid
flowchart LR
    subgraph Intent[Hand-written protocol intent]
        Curve[CT.Curve<br/>axiomatized scalar, point, G and H]
        Pedersen[CT.Pedersen<br/>commit and algebraic theorems]
        Curve --> Pedersen
    end

    subgraph Model[Extracted Rust model]
        Template[TypesExternal_Template.lean<br/>generated list of holes]
        External[TypesExternal.lean<br/>hand-written boundary mapping]
        Types[Types.lean<br/>generated Rust types]
        Funs[Funs.lean<br/>generated Rust functions]
        Template -->|filled by| External
        External --> Types
        Types --> Funs
    end

    Curve -->|RistrettoPoint = Point<br/>Scalar = Scalar| External
    Types --> Bridge[Bridge.lean<br/>definitional type checks]
    Pedersen --> Refinement[refinement theorem<br/>extracted function = specification]
    Funs --> Refinement

    Missing[Current narrow slice:<br/>Funs.lean has no Pedersen body] -->|blocks| Refinement
```

The curve and transcript interfaces, hand-written external models, semantic patch claims, and
translation toolchain are visible trust assumptions. `Bridge.lean` currently establishes type
identity; it does not establish behavior.

## Differential testing: current and intended

The controller owns the golden and generated cases and compares normalized JSON responses.
The distinction between `boundary.*` and future `model.*` cases is important.

```mermaid
flowchart TD
    Cases[boundary.jsonl<br/>golden vectors] --> Controller[differential/run.py]
    Generated[deterministic generated cases<br/>fixed seed] --> Controller

    Controller --> Pristine[pristine Rust oracle]
    Controller --> Patched[manifest-patched Rust oracle]
    Controller --> LeanExe[ct-differential<br/>Lean executable]

    Pristine --> PatchCompare[exact pristine vs patched comparison]
    Patched --> PatchCompare

    subgraph Today[Today: boundary operations]
        LeanExe --> Guard{boundary operation?}
        Guard -->|yes| BoundaryOracle[Rust boundary oracle]
        Guard -->|no| Reject[reject delegation]
        BoundaryOracle --> BoundaryResult[boundary adapter result]
    end

    Pristine --> BoundaryCompare[protocol/result comparison]
    BoundaryResult --> BoundaryCompare

    subgraph Future[Future: model operations]
        ModelHandler[Lean model handler] --> ExtractedFunction[SolanaZkSdk.Funs<br/>extracted function]
        ExtractedFunction --> ModelResult[Lean-computed result]
    end

    Controller -->|model case| ModelHandler
    Pristine -->|independent comparison| ModelCompare[Rust vs extracted Lean]
    ModelResult -.-> ModelCompare
```

Today, the strongest behavioral result is that pristine and manifest-patched Rust agree. The
Lean boundary path exercises the protocol and enforces the delegation boundary, but ultimately
uses the same Rust boundary oracle. Independent Rust-versus-extracted-Lean testing begins only
when `model.*` handlers call generated Lean functions.
