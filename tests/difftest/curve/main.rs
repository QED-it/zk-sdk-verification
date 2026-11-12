//! Curve differential test, Rust half: the same calls as `curve.lean`, on dalek. The point
//! bindings and axioms, which Lean cannot evaluate, are checked here on sample points; each
//! prints `<name>: true` only if dalek satisfies it.
use {
    curve25519_dalek::{
        constants::RISTRETTO_BASEPOINT_POINT,
        ristretto::{CompressedRistretto, RistrettoPoint},
        scalar::Scalar,
        traits::{Identity, MultiscalarMul},
    },
    difftest::hex,
    num_bigint::BigUint,
    solana_zk_sdk::encryption::pedersen::H,
    std::panic,
    subtle::ConstantTimeEq,
    zeroize::Zeroize,
};

/// `n`, as `N` little-endian bytes: the Lean's `leBytes n N`.
fn le_bytes<const N: usize>(n: &BigUint) -> [u8; N] {
    let mut b = n.to_bytes_le();
    b.resize(N, 0);
    b.try_into().unwrap()
}

/// A scalar as `to_bytes` prints it.
fn pr_scalar(s: Scalar) -> String {
    hex(&s.to_bytes())
}

/// `2^k`.
fn pow2(k: usize) -> BigUint {
    BigUint::from(1u8) << k
}

fn main() {
    let scalars = scalars();
    points(&scalars);
}

/// The scalar bindings, as in `curve.lean`'s Scalars section. Returns the edge scalars.
fn scalars() -> [Scalar; 5] {
    // `ℓ = 2^252 + 27742317777372353535851937790883648493`.
    let ell_low: BigUint = "27742317777372353535851937790883648493".parse().unwrap();
    let ell = pow2(252) + ell_low;
    // Edge scalars: 0, 1, `ℓ - 1`, and powers of 2 below `ℓ`.
    let ell_minus_one = Scalar::from_canonical_bytes(le_bytes(&(&ell - 1u8))).unwrap();
    let pow2_scalar = |k| Scalar::from_canonical_bytes(le_bytes(&pow2(k))).unwrap();
    let scalars = [Scalar::ZERO, Scalar::ONE, ell_minus_one, pow2_scalar(128), pow2_scalar(252)];
    let pairs = [
        (ell_minus_one, Scalar::ONE),
        (Scalar::ZERO, Scalar::ONE),
        (ell_minus_one, ell_minus_one),
        (pow2_scalar(128), pow2_scalar(252)),
    ];

    // `ZERO`, `default`, `zeroize`, `clone`
    println!("ZERO: {}", pr_scalar(Scalar::ZERO));
    println!("default: {}", pr_scalar(Scalar::default()));
    for x in scalars {
        let mut zeroize = x;
        zeroize.zeroize();
        println!("zeroize {}: {}", pr_scalar(x), pr_scalar(zeroize));
        println!("clone {}: {}", pr_scalar(x), pr_scalar(x.clone()));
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
    for n in [
        BigUint::from(0u8),
        BigUint::from(1u8),
        &ell - 1u8,
        ell.clone(),
        &ell + 1u8,
        pow2(255),
        pow2(256) - 1u8,
    ] {
        let b = le_bytes::<32>(&n);
        let out = match Option::<Scalar>::from(Scalar::from_canonical_bytes(b)) {
            Some(s) => pr_scalar(s),
            None => "none".to_string(),
        };
        println!("from_canonical_bytes {}: {out}", hex(&b));
    }
    // `from_bytes_mod_order_wide`
    for n in [BigUint::from(0u8), ell.clone(), pow2(256), pow2(512) - 1u8] {
        let b = le_bytes::<64>(&n);
        let out = pr_scalar(Scalar::from_bytes_mod_order_wide(&b));
        println!("from_bytes_mod_order_wide {}: {out}", hex(&b));
    }
    // `as_bytes` (`to_bytes` prints every scalar)
    for x in scalars {
        println!("as_bytes {}: {}", pr_scalar(x), hex(x.as_bytes()));
    }
    scalars
}

/// The `CompressedRistretto` bindings, as in `curve.lean`'s Points section, then the point
/// bindings and axioms, checked on sample points.
fn points(scalars: &[Scalar]) {
    // Compressed points: the identity's encoding, 1, and all-ones (not a valid point).
    let compressed_points = [BigUint::from(0u8), BigUint::from(1u8), pow2(256) - 1u8]
        .map(|n| CompressedRistretto(le_bytes(&n)));

    // `CompressedRistretto::identity`
    let identity = CompressedRistretto::identity();
    println!("compressed_identity: {}", hex(identity.as_bytes()));
    // `CompressedRistretto::ct_eq`
    for c in compressed_points {
        for d in compressed_points {
            let cd = format!("{} {}", hex(c.as_bytes()), hex(d.as_bytes()));
            println!("compressed_ct_eq {cd}: {}", bool::from(c.ct_eq(&d)));
        }
    }
    // `CompressedRistretto::to_bytes`, `CompressedRistretto::as_bytes`
    for c in compressed_points {
        let c_hex = hex(c.as_bytes());
        println!("compressed_to_bytes {c_hex}: {}", hex(&c.to_bytes()));
        println!("compressed_as_bytes {c_hex}: {}", hex(c.as_bytes()));
    }

    // Point bindings and axioms
    // The sdk's `H`.
    let h = *H;
    let g = RISTRETTO_BASEPOINT_POINT;
    let zero = RistrettoPoint::identity();
    // The sample points: the identity, `G`, `H`, `G + H` and `2G + 3H`.
    let (two, three) = (Scalar::from(2u64), Scalar::from(3u64));
    let points = [zero, g, h, g + h, two * g + three * h];
    let mut zeroized = points;
    zeroized.zeroize();
    let bindings: [(&str, bool); 4] = [
        ("point_default", RistrettoPoint::default() == zero),
        ("point_zeroize", zeroized.iter().all(|&p| p == zero)),
        ("point_eq", point_eq(&points)),
        ("multiscalar_mul", msm(scalars, &points)),
    ];
    for (name, ok) in bindings {
        println!("{name}: {ok}");
    }
    let counterexample = compress_decompress(&points);
    let axioms: [(&str, bool); 8] = [
        ("instAddCommGroupPoint", add_comm_group(&points)),
        ("instModulePoint", module(scalars, &points)),
        ("G_ne_zero", g != zero),
        ("H_ne_zero", h != zero),
        ("decompress_compress", points.iter().all(|p| p.compress().decompress() == Some(*p))),
        ("compress_decompress", counterexample.is_none()),
        ("compress_zero", zero.compress().to_bytes() == [0; 32]),
        ("cpFromSlice_spec", cp_from_slice_spec()),
    ];
    for (name, ok) in axioms {
        println!("ZkSdk.Curve.{name}: {ok}");
    }
    if let Some(c) = counterexample {
        println!("compress_decompress counterexample: {}", hex(&c));
    }
}

/// `==` agrees with the canonical encoding, on every pair of sample points.
fn point_eq(points: &[RistrettoPoint]) -> bool {
    points.iter().all(|p| points.iter().all(|q| (p == q) == (p.compress() == q.compress())))
}

/// `multiscalar_mul` is the sum of `a_i * P_i` on every prefix, and panics on unequal lengths.
fn msm(scalars: &[Scalar], points: &[RistrettoPoint]) -> bool {
    let sums = (0..=points.len()).all(|n| {
        let sum: RistrettoPoint = scalars.iter().zip(&points[..n]).map(|(a, p)| a * p).sum();
        RistrettoPoint::multiscalar_mul(&scalars[..n], &points[..n]) == sum
    });
    // Silence dalek's assert while it panics.
    panic::set_hook(Box::new(|_| {}));
    let mismatch = panic::catch_unwind(|| RistrettoPoint::multiscalar_mul(&scalars[..1], points));
    let _ = panic::take_hook();
    sums && mismatch.is_err()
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
/// `0`, so `add_smul` also checks `ℓ * P = 0`.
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

/// The first encoding that decompresses to a point compressing to other bytes, among the sample
/// points' encodings, their aliases (bit 255 set, `s + p`, `p - s`) and all of `[p, 2^255)`.
fn compress_decompress(points: &[RistrettoPoint]) -> Option<[u8; 32]> {
    let p = pow2(255) - 19u8;
    let mut encodings: Vec<[u8; 32]> = (0..19u8).map(|d| le_bytes(&(&p + d))).collect();
    for c in points.iter().map(|q| q.compress().to_bytes()) {
        let s = BigUint::from_bytes_le(&c);
        let mut high_bit = c;
        high_bit[31] |= 0x80;
        encodings.extend([c, high_bit, le_bytes(&(&s + &p)), le_bytes(&(&p - &s))]);
    }
    encodings.into_iter().find(|&c| {
        CompressedRistretto(c).decompress().is_some_and(|q| q.compress().to_bytes() != c)
    })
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
