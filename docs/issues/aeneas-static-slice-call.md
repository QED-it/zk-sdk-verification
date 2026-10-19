# Aeneas issue (to file at AeneasVerif/aeneas)

**Title:** `&'static [u8]` argument mismatch drops callers of opaque functions

---

**Code snippet to reproduce the bug**:

```rust
pub fn append(t: &mut merlin::Transcript) {
    t.append_message(b"label", b"message");
}
```

with `merlin = "3"` in `Cargo.toml`.

**Versions**: Aeneas 505b6ca, Charon b104e24

**Commands**:

```text
charon cargo --preset=aeneas --start-from crate::append --opaque merlin::_ --dest-file r.llbc
aeneas -backend lean -split-files r.llbc -dest out/
```

**Aeneas output**:

```text
[Error] The input arguments don't have the proper type
Compiler source: interp/InterpStatements.ml
[Warn ] Could not translate the body of function '...::append because of previous error
```

The opaque `Transcript::append_message` expects its first slice as `&'static [u8]`, while the
literal at the call site is interpreted as `&'_ [u8]`. The same mismatch occurs when the literal
is assigned first to a function-local `const: &[u8]` or `static: &[u8]`.

**Expected behavior**: the promoted byte-string literal should satisfy the opaque function's
`&'static [u8]` parameter, so the caller translates.

**Real-world hit**: five `solana-zk-sdk` `TranscriptProtocol` methods are dropped for this
reason. They must currently be opaque and supplied as hand-written Lean models. The same issue
originally affected its nine domain-separator methods; a Rust pre-patch now hides their literal
labels behind opaque helpers.
