# Aeneas issue (to file at AeneasVerif/aeneas)

**Title:** Bug: "Unreachable" (`Interp.ml`) on a loop whose body passes a `&'static` constant
to an opaque method taking `&mut self`

---

**Code snippet to reproduce the bug**:

```rust
pub mod ext {
    pub struct T(pub u8);
    impl T {
        pub fn absorb(&mut self, _label: &'static [u8], x: u8) {
            self.0 ^= x;
        }
    }
}
pub const L: &[u8] = b"L";
pub fn f(xs: &[u8], t: &mut ext::T) {
    for x in xs.iter() {
        t.absorb(L, *x);
    }
}
```

**Versions**: Aeneas `c2d2343`, Charon 0.1.308 (`a58d159`)

**Commands**:

```
charon cargo --preset=aeneas --opaque 'crate::ext' --dest-file r.llbc
aeneas -backend lean -split-files r.llbc -dest out/
```

(Charon completes with exit code 0.)

**Aeneas output** (exit code 1):

```
[Error] Unreachable
Source: 'src/lib.rs', lines 11:4-13:5
[Warn ] Could not translate the body of function 'r::f because of previous error
Compiler source: interp/Interp.ml, line 686
```

`f` is emitted as a `sorry`.

**Expected behavior**: `f` is translated. The same call outside a loop is:

```rust
pub fn f(x: u8, t: &mut ext::T) {
    t.absorb(L, x);
}
```

translates with exit code 0.

**Notes**:

- Workaround: move the call into a function of its own, called from the loop.

**Real-world hit**: `solana-zk-sdk`'s `InnerProductProof::verification_scalars`, whose challenge
loop passes merlin labels to the transcript. `patches/pre/zk-elgamal-proof/`
`range-proof-verification-scalars.patch` moves the transcript calls into `round_challenge`.
