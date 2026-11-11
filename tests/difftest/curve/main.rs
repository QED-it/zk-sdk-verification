//! Curve differential test, Rust half: the same calls as `curve.lean`, on dalek. The point
//! axioms of `Interface/Curve.lean` are checked here, on sample points; each prints
//! `<name>: true` only if dalek satisfies it.
use {
    curve25519_dalek::{
        constants::{RISTRETTO_BASEPOINT_COMPRESSED, RISTRETTO_BASEPOINT_POINT},
        ristretto::{CompressedRistretto, RistrettoPoint},
        scalar::Scalar,
        traits::Identity,
    },
    solana_zk_sdk::encryption::pedersen::H,
    subtle::ConstantTimeEq,
    zeroize::Zeroize,
};

/// `ℓ`, as 32 little-endian bytes.
const ELL: &str = "edd3f55c1a631258d69cf7a2def9de1400000000000000000000000000000010";

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// `N` bytes from little-endian hex, zero-padded on the right.
fn bytes<const N: usize>(h: &str) -> [u8; N] {
    let mut b = [0u8; N];
    for (i, x) in b.iter_mut().take(h.len() / 2).enumerate() {
        *x = u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap();
    }
    b
}

/// `2^k`, as `N` little-endian bytes.
fn pow2<const N: usize>(k: usize) -> [u8; N] {
    let mut b = [0u8; N];
    b[k / 8] = 1 << (k % 8);
    b
}

/// `ℓ + d`, for a small `d`: the low byte of `ℓ` is `0xed`, so there is no carry.
fn ell_plus<const N: usize>(d: i16) -> [u8; N] {
    let mut b = bytes::<N>(ELL);
    b[0] = (b[0] as i16 + d) as u8;
    b
}

/// A scalar as `to_bytes` prints it.
fn pr_scalar(s: Scalar) -> String {
    hex(&s.to_bytes())
}

fn main() {
    // Scalars
    // Edge scalars: 0, 1, the top (`ℓ - 1`), and powers of 2 below `ℓ`.
    let top = Scalar::from_canonical_bytes(ell_plus(-1)).unwrap();
    let pow2_scalar = |k| Scalar::from_canonical_bytes(pow2(k)).unwrap();
    let scalars = [Scalar::ZERO, Scalar::ONE, top, pow2_scalar(128), pow2_scalar(252)];
    let pairs = [
        (top, Scalar::ONE),
        (Scalar::ZERO, Scalar::ONE),
        (top, top),
        (pow2_scalar(128), pow2_scalar(252)),
    ];

    // `ZERO`, `default`, `zeroize`
    println!("ZERO: {}", pr_scalar(Scalar::ZERO));
    println!("default: {}", pr_scalar(Scalar::default()));
    for x in scalars {
        let mut zeroize = x;
        zeroize.zeroize();
        println!("zeroize {}: {}", pr_scalar(x), pr_scalar(zeroize));
    }
    // `add`, `sub`, `mul`
    for (x, y) in pairs {
        let xy = format!("{} {}", pr_scalar(x), pr_scalar(y));
        println!("add {xy}: {}", pr_scalar(&x + &y));
        println!("sub {xy}: {}", pr_scalar(&x - &y));
        // `*` has three bindings: `x * &y`, `&x * &y` and `&x * y`.
        println!("mul_val_ref {xy}: {}", pr_scalar(x * &y));
        println!("mul_ref_ref {xy}: {}", pr_scalar(&x * &y));
        println!("mul_ref_val {xy}: {}", pr_scalar(&x * y));
    }
    // `invert`
    for x in scalars {
        println!("invert {}: {}", pr_scalar(x), pr_scalar(x.invert()));
    }
    // `eq`, `ct_eq`
    for (x, y) in pairs {
        let xy = format!("{} {}", pr_scalar(x), pr_scalar(y));
        println!("eq {xy}: {}", x == y);
        println!("ct_eq {xy}: {}", bool::from(x.ct_eq(&y)));
    }
    // `From<u64>`
    for n in [0u64, 1, u64::MAX] {
        println!("from_u64 {n}: {}", pr_scalar(Scalar::from(n)));
    }
    // `from_canonical_bytes`
    let canonical: [[u8; 32]; 7] = [
        [0; 32],
        pow2(0),
        ell_plus(-1),
        ell_plus(0),
        ell_plus(1),
        pow2(255),
        [0xff; 32],
    ];
    for b in canonical {
        let out = match Option::<Scalar>::from(Scalar::from_canonical_bytes(b)) {
            Some(s) => pr_scalar(s),
            None => "none".to_string(),
        };
        println!("from_canonical_bytes {}: {out}", hex(&b));
    }
    // `from_bytes_mod_order_wide`
    let wide: [[u8; 64]; 4] = [[0; 64], ell_plus(0), pow2(256), [0xff; 64]];
    for b in wide {
        let out = pr_scalar(Scalar::from_bytes_mod_order_wide(&b));
        println!("from_bytes_mod_order_wide {}: {out}", hex(&b));
    }

    // Points
    // Compressed points: the identity's encoding, 1, and all-ones (not a valid point).
    let compressed_points =
        [[0u8; 32], pow2(0), [0xff; 32]].map(|b| CompressedRistretto::from_slice(&b).unwrap());

    // `CompressedRistretto::identity`
    println!("compressed_identity: {}", hex(CompressedRistretto::identity().as_bytes()));
    // `CompressedRistretto::ct_eq`
    for c in compressed_points {
        for d in compressed_points {
            let eq = bool::from(c.ct_eq(&d));
            println!("compressed_ct_eq {} {}: {eq}", hex(c.as_bytes()), hex(d.as_bytes()));
        }
    }
    // `CompressedRistretto::to_bytes`, `CompressedRistretto::as_bytes`
    for c in compressed_points {
        println!("compressed_to_bytes {}: {}", hex(c.as_bytes()), hex(&c.to_bytes()));
        println!("compressed_as_bytes {}: {}", hex(c.as_bytes()), hex(c.as_bytes()));
    }

    // The point axioms
    // The sdk's `H`.
    let h = *H;
    let g = RISTRETTO_BASEPOINT_POINT;
    let zero = RistrettoPoint::identity();
    // The point axioms' sample points: the identity, `G`, `H`, `G + H` and `2G + 3H`.
    let (two, three) = (Scalar::from(2u64), Scalar::from(3u64));
    let points = vec![zero, g, h, g + h, two * g + three * h];
    let axioms: [(&str, bool); 8] = [
        ("instAddCommGroupPoint", add_comm_group(&points)),
        ("instModulePoint", module(&scalars, &points)),
        ("G_ne_zero", g != zero),
        ("H_ne_zero", h != zero),
        ("decompress_compress", points.iter().all(|p| p.compress().decompress() == Some(*p))),
        ("compress_decompress", compress_decompress(&points)),
        ("compress_zero", zero.compress().to_bytes() == [0; 32]),
        ("cpFromSlice_spec", cp_from_slice_spec()),
    ];
    for (name, ok) in axioms {
        println!("ZkSdk.Curve.{name}: {ok}");
    }
}

/// The group laws, on every triple of sample points.
fn add_comm_group(points: &[RistrettoPoint]) -> bool {
    let zero = RistrettoPoint::identity();
    points.iter().all(|&p| {
        p + zero == p
            && p + (-p) == zero
            && points.iter().all(|&q| {
                p + q == q + p
                    && p - q == p + (-q)
                    && points.iter().all(|&r| (p + q) + r == p + (q + r))
            })
    })
}

/// The module laws, on every pair of edge scalars and of sample points. `(ℓ - 1) + 1` wraps to
/// `0`, so `(a + b) • P = a • P + b • P` also checks `ℓ • P = 0`. The five `Scalar *
/// RistrettoPoint` bindings are all `•`, so they must agree.
fn module(scalars: &[Scalar], points: &[RistrettoPoint]) -> bool {
    let zero = RistrettoPoint::identity();
    points.iter().all(|&p| {
        Scalar::ONE * p == p
            && Scalar::ZERO * p == zero
            && scalars.iter().all(|&a| {
                let ap = a * p;
                ap == &a * &p
                    && ap == a * &p
                    && ap == &p * a
                    && ap == p * a
                    && points.iter().all(|&q| a * (p + q) == a * p + a * q)
                    && scalars.iter().all(|&b| {
                        (a + b) * p == a * p + b * p && (a * b) * p == a * (b * p)
                    })
            })
    })
}

/// Decompression is canonical: an encoding that decompresses compresses back to itself. The
/// sample points' encodings must round-trip. Two wrong encodings must be rejected, since
/// `compress` never outputs them: the field modulus `p = 2^255 - 19` (the identity, not
/// reduced) and `G`'s encoding with bit 255 set.
fn compress_decompress(points: &[RistrettoPoint]) -> bool {
    let round_trip = points.iter().all(|p| {
        let c = p.compress();
        c.decompress().is_some_and(|q| q.compress() == c)
    });
    let mut p = [0xff; 32];
    p[0] = 0xed;
    p[31] = 0x7f;
    let mut g_high_bit = RISTRETTO_BASEPOINT_COMPRESSED.to_bytes();
    g_high_bit[31] |= 0x80;
    let rejected = [p, g_high_bit].iter().all(|b| CompressedRistretto(*b).decompress().is_none());
    round_trip && rejected
}

/// `from_slice` succeeds exactly on 32 bytes, and keeps them.
fn cp_from_slice_spec() -> bool {
    [0, 31, 32, 33, 64].iter().all(|&n| {
        let b: Vec<u8> = (0..n as u8).collect();
        match CompressedRistretto::from_slice(&b) {
            Ok(c) => n == 32 && c.as_bytes() == b.as_slice(),
            Err(_) => n != 32,
        }
    })
}
