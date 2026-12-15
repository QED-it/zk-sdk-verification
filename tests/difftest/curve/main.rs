//! Curve differential test, Rust half: the same calls as `curve.lean`, on dalek. The point
//! bindings and axioms, which Lean cannot evaluate, are checked here on sample points and RFC
//! 9496's vectors; each prints `<name>: true` only if dalek satisfies it.
use {
    curve25519_dalek::{
        constants::RISTRETTO_BASEPOINT_POINT,
        ristretto::{CompressedRistretto, RistrettoPoint},
        scalar::Scalar,
        traits::{Identity, IsIdentity, MultiscalarMul, VartimeMultiscalarMul},
    },
    difftest::hex,
    num_bigint::BigUint,
    solana_zk_sdk::encryption::pedersen::H,
    std::panic,
    subtle::{Choice, ConditionallySelectable, ConstantTimeEq, ConstantTimeGreater},
    zeroize::Zeroize,
};

/// `n`, as `N` little-endian bytes: the Lean's `leBytes n N`.
fn le_bytes<const N: usize>(n: &BigUint) -> [u8; N] {
    let mut b = n.to_bytes_le();
    assert!(b.len() <= N, "{n} does not fit in {N} bytes");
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
    points(&scalars());
    rfc9496();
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

    // `ZERO`, `ONE`, `default`
    println!("ZERO: {}", pr_scalar(Scalar::ZERO));
    println!("ONE: {}", pr_scalar(Scalar::ONE));
    println!("default: {}", pr_scalar(Scalar::default()));
    // `zeroize`, `clone`, `invert`, `neg`, `as_bytes` (`to_bytes` prints every scalar)
    for x in scalars {
        let mut zeroize = x;
        zeroize.zeroize();
        println!("zeroize {}: {}", pr_scalar(x), pr_scalar(zeroize));
        println!("clone {}: {}", pr_scalar(x), pr_scalar(x.clone()));
        println!("invert {}: {}", pr_scalar(x), pr_scalar(x.invert()));
        // `-` has two bindings: `-&x` and `-x`.
        println!("neg_ref {}: {}", pr_scalar(x), pr_scalar(-&x));
        println!("neg_val {}: {}", pr_scalar(x), pr_scalar(-x));
        println!("as_bytes {}: {}", pr_scalar(x), hex(x.as_bytes()));
    }
    // `add`, `sub`, `mul`, `eq`, `ct_eq`
    for (x, y) in pairs {
        let xy = format!("{} {}", pr_scalar(x), pr_scalar(y));
        // `+` has three bindings: `&x + &y`, `x + y` and `x + &y`.
        println!("add_ref_ref {xy}: {}", pr_scalar(&x + &y));
        println!("add_val_val {xy}: {}", pr_scalar(x + y));
        println!("add_val_ref {xy}: {}", pr_scalar(x + &y));
        // `-` has four bindings: `&x - &y`, `x - y`, `&x - y` and `x -= y`.
        println!("sub_ref_ref {xy}: {}", pr_scalar(&x - &y));
        println!("sub_val_val {xy}: {}", pr_scalar(x - y));
        println!("sub_ref_val {xy}: {}", pr_scalar(&x - y));
        let mut sub = x;
        sub -= y;
        println!("sub_assign {xy}: {}", pr_scalar(sub));
        // `*` has six bindings: `x * &y`, `&x * &y`, `&x * y`, `x * y`, `x *= &y` and `x *= y`.
        println!("mul_val_ref {xy}: {}", pr_scalar(x * &y));
        println!("mul_ref_ref {xy}: {}", pr_scalar(&x * &y));
        println!("mul_ref_val {xy}: {}", pr_scalar(&x * y));
        println!("mul_val_val {xy}: {}", pr_scalar(x * y));
        let mut mul = x;
        mul *= &y;
        println!("mul_assign_ref {xy}: {}", pr_scalar(mul));
        let mut mul = x;
        mul *= y;
        println!("mul_assign_val {xy}: {}", pr_scalar(mul));
        println!("eq {xy}: {}", x == y);
        println!("ct_eq {xy}: {}", bool::from(x.ct_eq(&y)));
        for c in [false, true] {
            let sel = Scalar::conditional_select(&x, &y, Choice::from(c as u8));
            println!("conditional_select {xy} {c}: {}", pr_scalar(sel));
        }
    }
    // `sum`
    println!("sum: {}", pr_scalar(scalars.iter().sum()));
    // `batch_invert`: on nonzero scalars, then with a zero among them
    for l in [&scalars[1..], &scalars[..]] {
        let mut inverses = l.to_vec();
        let product_inverse = Scalar::batch_invert(&mut inverses);
        let out: Vec<_> = [product_inverse].iter().chain(&inverses).map(|s| pr_scalar(*s)).collect();
        println!("batch_invert: {}", out.join(" "));
    }
    // `From<u64>`
    for n in [0u64, 1, u64::MAX] {
        println!("from_u64 {n}: {}", pr_scalar(Scalar::from(n)));
    }
    // `u64`'s `ct_gt`: less, greater, equal, and differing only in the low bit
    let max1 = u64::MAX - 1;
    for (x, y) in [(0u64, 1), (1, 0), (1, 1), (u64::MAX, max1), (max1, u64::MAX)] {
        println!("ct_gt {x} {y}: {}", bool::from(x.ct_gt(&y)));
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
    // `CompressedRistretto::{clone, to_bytes, as_bytes}`
    for c in compressed_points {
        let c_hex = hex(c.as_bytes());
        println!("compressed_clone {c_hex}: {}", hex(c.clone().as_bytes()));
        println!("compressed_to_bytes {c_hex}: {}", hex(&c.to_bytes()));
        println!("compressed_as_bytes {c_hex}: {}", hex(c.as_bytes()));
    }
    // `percentage_with_cap.rs`'s `conditional_select_ristretto` is private: its per-byte select.
    for c in compressed_points {
        for d in compressed_points {
            for b in [false, true] {
                let sel: [u8; 32] = std::array::from_fn(|i| {
                    u8::conditional_select(&c.0[i], &d.0[i], Choice::from(b as u8))
                });
                let cd = format!("{} {}", hex(c.as_bytes()), hex(d.as_bytes()));
                println!("conditional_select_ristretto {cd} {b}: {}", hex(&sel));
            }
        }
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
    let bindings = [
        ("point_default", RistrettoPoint::default() == zero),
        ("point_identity", points.iter().all(|&p| p + RistrettoPoint::identity() == p)),
        ("point_zeroize", zeroized.iter().all(|&p| p == zero)),
        ("point_clone", points.iter().all(|p| p.clone() == *p)),
        ("point_eq", point_eq(&points)),
        ("point_ct_eq", point_ct_eq(&points)),
        ("is_identity", points.iter().all(|p| p.is_identity() == (*p == zero))),
        ("multiscalar_mul", msm(scalars, &points, |s, p| {
            Some(RistrettoPoint::multiscalar_mul(s, p))
        })),
        ("optional_multiscalar_mul", optional_msm(scalars, &points)),
        ("vartime_multiscalar_mul", msm(scalars, &points, |s, p| {
            Some(RistrettoPoint::vartime_multiscalar_mul(s, p))
        })),
    ];
    for (name, ok) in bindings {
        println!("{name}: {ok}");
    }
    let counterexample = compress_decompress(&points);
    let axioms = [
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

/// `ct_eq` agrees with the canonical encoding, on every pair of sample points.
fn point_ct_eq(points: &[RistrettoPoint]) -> bool {
    points.iter().all(|p| {
        points.iter().all(|q| bool::from(p.ct_eq(q)) == (p.compress() == q.compress()))
    })
}

/// `f` is `Some` of the sum of `a_i * P_i` on every prefix, and panics on unequal lengths.
fn msm(
    scalars: &[Scalar],
    points: &[RistrettoPoint],
    f: fn(&[Scalar], &[RistrettoPoint]) -> Option<RistrettoPoint>,
) -> bool {
    let sums = (0..=points.len()).all(|n| {
        let sum: RistrettoPoint = scalars.iter().zip(&points[..n]).map(|(a, p)| a * p).sum();
        f(&scalars[..n], &points[..n]) == Some(sum)
    });
    // Silence dalek's assert while it panics.
    panic::set_hook(Box::new(|_| {}));
    let mismatch = panic::catch_unwind(|| f(&scalars[..1], points));
    let _ = panic::take_hook();
    sums && mismatch.is_err()
}

/// `optional_multiscalar_mul` is `msm` on all-`Some` points, and `None` on any `None`.
fn optional_msm(scalars: &[Scalar], points: &[RistrettoPoint]) -> bool {
    let some = msm(scalars, points, |s, p| {
        RistrettoPoint::optional_multiscalar_mul(s, p.iter().map(|&q| Some(q)))
    });
    let none = RistrettoPoint::optional_multiscalar_mul(&scalars[..2], [Some(points[1]), None]);
    some && none.is_none()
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
                    && ap == &p * &a
                    && points.iter().all(|&q| a * (p + q) == a * p + a * q)
                    && scalars.iter().all(|&b| {
                        (a + b) * p == a * p + b * p && (a * b) * p == a * (b * p)
                    })
            })
    })
}

/// A counterexample to `compress_decompress`, if any: an encoding that decompresses, but whose
/// point compresses to other bytes.
fn compress_decompress(points: &[RistrettoPoint]) -> Option<[u8; 32]> {
    // Take every unreduced field element below `2^255`: `p` to `p + 18`.
    let p = pow2(255) - 19u8;
    let mut encodings: Vec<[u8; 32]> = (0..19u8).map(|d| le_bytes(&(&p + d))).collect();
    // Take each sample point's encoding `s`, and three wrong encodings of the same point:
    // `s` with bit 255 set, `s + p` (unreduced), and `p - s` (`-s`, odd so "negative").
    for c in points.iter().map(|q| q.compress().to_bytes()) {
        let s = BigUint::from_bytes_le(&c);
        let mut high_bit = c;
        high_bit[31] |= 0x80;
        encodings.extend([c, high_bit, le_bytes(&(&s + &p)), le_bytes(&(&p - &s))]);
    }
    // Find an encoding that decompresses, but whose point compresses to other bytes.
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

/// RFC 9496's ristretto255 vectors, independent of dalek: `k * G` encodes as A.1 lists, and
/// `decompress` rejects A.2's encodings.
fn rfc9496() {
    let encode = |k: u64| hex((Scalar::from(k) * RISTRETTO_BASEPOINT_POINT).compress().as_bytes());
    let bytes = |h: &str| -> [u8; 32] {
        let mut b = le_bytes(&BigUint::parse_bytes(h.as_bytes(), 16).unwrap());
        // Restore the written order: `parse_bytes` reads the first byte as the most significant.
        b.reverse();
        b
    };
    let multiples = (0..).zip(MULTIPLES).all(|(k, &b)| encode(k) == b);
    let invalid = INVALID.iter().all(|&h| CompressedRistretto(bytes(h)).decompress().is_none());
    println!("rfc9496_multiples: {multiples}");
    println!("rfc9496_invalid: {invalid}");
}

/// RFC 9496 A.1: the encodings of `k * G`, for `k` from 0 to 15.
const MULTIPLES: &[&str] = &[
    "0000000000000000000000000000000000000000000000000000000000000000",
    "e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76",
    "6a493210f7499cd17fecb510ae0cea23a110e8d5b901f8acadd3095c73a3b919",
    "94741f5d5d52755ece4f23f044ee27d5d1ea1e2bd196b462166b16152a9d0259",
    "da80862773358b466ffadfe0b3293ab3d9fd53c5ea6c955358f568322daf6a57",
    "e882b131016b52c1d3337080187cf768423efccbb517bb495ab812c4160ff44e",
    "f64746d3c92b13050ed8d80236a7f0007c3b3f962f5ba793d19a601ebb1df403",
    "44f53520926ec81fbd5a387845beb7df85a96a24ece18738bdcfa6a7822a176d",
    "903293d8f2287ebe10e2374dc1a53e0bc887e592699f02d077d5263cdd55601c",
    "02622ace8f7303a31cafc63f8fc48fdc16e1c8c8d234b2f0d6685282a9076031",
    "20706fd788b2720a1ed2a5dad4952b01f413bcf0e7564de8cdc816689e2db95f",
    "bce83f8ba5dd2fa572864c24ba1810f9522bc6004afe95877ac73241cafdab42",
    "e4549ee16b9aa03099ca208c67adafcafa4c3f3e4e5303de6026e3ca8ff84460",
    "aa52e000df2e16f55fb1032fc33bc42742dad6bd5a8fc0be0167436c5948501f",
    "46376b80f409b29dc2b5f6f0c52591990896e5716f41477cd30085ab7f10301e",
    "e0c418f7c8d9c4cdd7395b93ea124f3ad99021bb681dfc3302a9d99a2e53e64e",
];

/// RFC 9496 A.2: encodings that `decompress` must reject.
const INVALID: &[&str] = &[
    // Non-canonical field encodings.
    "00ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
    "ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
    "f3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
    "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
    // Negative field elements.
    "0100000000000000000000000000000000000000000000000000000000000000",
    "01ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
    "ed57ffd8c914fb201471d1c3d245ce3c746fcbe63a3679d51b6a516ebebe0e20",
    "c34c4e1826e5d403b78e246e88aa051c36ccf0aafebffe137d148a2bf9104562",
    "c940e5a4404157cfb1628b108db051a8d439e1a421394ec4ebccb9ec92a8ac78",
    "47cfc5497c53dc8e61c91d17fd626ffb1c49e2bca94eed052281b510b1117a24",
    "f1c6165d33367351b0da8f6e4511010c68174a03b6581212c71c0e1d026c3c72",
    "87260f7a2f12495118360f02c26a470f450dadf34a413d21042b43b9d93e1309",
    // Non-square x^2.
    "26948d35ca62e643e26a83177332e6b6afeb9d08e4268b650f1f5bbd8d81d371",
    "4eac077a713c57b4f4397629a4145982c661f48044dd3f96427d40b147d9742f",
    "de6a7b00deadc788eb6b6c8d20c0ae96c2f2019078fa604fee5b87d6e989ad7b",
    "bcab477be20861e01e4a0e295284146a510150d9817763caf1a6f4b422d67042",
    "2a292df7e32cababbd9de088d1d1abec9fc0440f637ed2fba145094dc14bea08",
    "f4a9e534fc0d216c44b218fa0c42d99635a0127ee2e53c712f70609649fdff22",
    "8268436f8c4126196cf64b3c7ddbda90746a378625f9813dd9b8457077256731",
    "2810e5cbc2cc4d4eece54f61c6f69758e289aa7ab440b3cbeaa21995c2f4232b",
    // Negative x * y value.
    "3eb858e78f5a7254d8c9731174a94f76755fd3941c0ac93735c07ba14579630e",
    "a45fdc55c76448c049a1ab33f17023edfb2be3581e9c7aade8a6125215e04220",
    "d483fe813c6ba647ebbfd3ec41adca1c6130c2beeee9d9bf065c8d151c5f396e",
    "8a2e1d30050198c65a54483123960ccc38aef6848e1ec8f5f780e8523769ba32",
    "32888462f8b486c68ad7dd9610be5192bbeaf3b443951ac1a8118419d9fa097b",
    "227142501b9d4355ccba290404bde41575b037693cef1f438c47f8fbf35d1165",
    "5c37cc491da847cfeb9281d407efc41e15144c876e0170b499a96a22ed31e01e",
    "445425117cb8c90edcbc7c1cc0e74f747f2c1efa5630a967c64f287792a48a4b",
    // s = -1, which causes y = 0.
    "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
];
