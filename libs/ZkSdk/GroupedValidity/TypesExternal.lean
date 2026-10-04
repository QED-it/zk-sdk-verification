import Aeneas
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false

/- You can set the `maxHeartbeats` value with the `-max-heartbeats` CLI option -/
set_option maxHeartbeats 1000000

/- You can set the `maxRecDepth` value with the `-max-recdepth` CLI option -/
set_option maxRecDepth 2048

/-- [core::array::iter::IntoIter]
    Source: '/rustc/library/core/src/array/iter.rs', lines 20:0-20:38
    Name pattern: [core::array::iter::IntoIter]
    Visibility: public -/
@[rust_type "core::array::iter::IntoIter"]
axiom core.array.iter.IntoIter (T : Type) (N : Std.Usize) : Type

/-- [core::slice::iter::Chunks]
    Source: '/rustc/library/core/src/slice/iter.rs', lines 1478:0-1478:28
    Name pattern: [core::slice::iter::Chunks]
    Visibility: public -/
@[rust_type "core::slice::iter::Chunks"]
axiom core.slice.iter.Chunks (T : Type) : Type

/-- [core::slice::iter::ChunksMut]
    Source: '/rustc/library/core/src/slice/iter.rs', lines 1654:0-1654:31
    Name pattern: [core::slice::iter::ChunksMut]
    Visibility: public -/
@[rust_type "core::slice::iter::ChunksMut" (mutRegions := #[0])]
axiom core.slice.iter.ChunksMut (T : Type) : Type

/-- [curve25519_dalek::ristretto::RistrettoPoint]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 485:0-485:25
    Name pattern: [curve25519_dalek::ristretto::RistrettoPoint]
    Visibility: public -/
@[rust_type "curve25519_dalek::ristretto::RistrettoPoint"]
axiom curve25519_dalek.ristretto.RistrettoPoint : Type

/-- [curve25519_dalek::ristretto::CompressedRistretto]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/ristretto.rs', lines 219:0-219:30
    Name pattern: [curve25519_dalek::ristretto::CompressedRistretto]
    Visibility: public -/
@[rust_type "curve25519_dalek::ristretto::CompressedRistretto"]
axiom curve25519_dalek.ristretto.CompressedRistretto : Type

/-- [subtle::Choice]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/subtle-2.6.1/src/lib.rs', lines 120:0-120:17
    Name pattern: [subtle::Choice]
    Visibility: public -/
@[rust_type "subtle::Choice"]
axiom subtle.Choice : Type

/-- [curve25519_dalek::scalar::Scalar]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/curve25519-dalek-4.2.0/src/scalar.rs', lines 195:0-195:17
    Name pattern: [curve25519_dalek::scalar::Scalar]
    Visibility: public -/
@[rust_type "curve25519_dalek::scalar::Scalar"]
axiom curve25519_dalek.scalar.Scalar : Type

/-- [subtle::CtOption]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/subtle-2.6.1/src/lib.rs', lines 647:0-647:22
    Name pattern: [subtle::CtOption]
    Visibility: public -/
@[rust_type "subtle::CtOption"]
axiom subtle.CtOption (T : Type) : Type

/-- [rand_core::error::Error]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/rand_core-0.6.4/src/error.rs', lines 21:0-21:16
    Name pattern: [rand_core::error::Error]
    Visibility: public -/
@[rust_type "rand_core::error::Error"]
axiom rand_core.error.Error : Type

/-- [merlin::transcript::Transcript]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/merlin-3.0.0/src/transcript.rs', lines 54:0-54:21
    Name pattern: [merlin::transcript::Transcript]
    Visibility: public -/
@[rust_type "merlin::transcript::Transcript"]
axiom merlin.transcript.Transcript : Type
