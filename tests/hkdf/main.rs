//! HKDF differential test, Rust half: the sdk's HKDF-SHA512 on its derivations.
use {
    hkdf::Hkdf,
    sha2::Sha512,
    solana_zk_sdk::encryption::derivation::{AE_HKDF_INFO, ELGAMAL_HKDF_INFO, HKDF_SALT},
    solana_zk_sdk_pod::encryption::AE_KEY_LEN,
};

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

fn main() {
    // `iota n` is `0x00, 0x01, ...` (mod 256) on `n` bytes.
    let iota = |n: usize| (0..n).map(|i| i as u8).collect::<Vec<u8>>();
    // `test_derive_confidential_keys_from_ikm_known_vector`: a 64-byte signature of 0x42.
    let mut ikms = vec![("0x42*64".to_string(), vec![0x42; 64])];
    // Bounds (`MINIMUM_IKM_LEN`, `MAXIMUM_IKM_LEN`), and 64: a signature or a BIP39 seed.
    ikms.extend([32, 64, 65535].map(|n| (format!("iota {n}"), iota(n))));
    for (name, ikm) in &ikms {
        // The sdk's two derivations under `HKDF_SALT`: the AE key and the wide ElGamal secret.
        // Then Expand over 2 and 16 blocks, and past its 255-block bound (`none`).
        for (info, len) in [
            (AE_HKDF_INFO, AE_KEY_LEN),
            (ELGAMAL_HKDF_INFO, 64),
            (AE_HKDF_INFO, 65),
            (AE_HKDF_INFO, 1000),
            (AE_HKDF_INFO, 255 * 64 + 1),
        ] {
            let mut okm = vec![0; len];
            // The body of `derivation.rs`'s `hkdf_sha512`, which is crate-private.
            let out = match Hkdf::<Sha512>::new(Some(HKDF_SALT), ikm).expand(info, &mut okm) {
                Ok(()) => hex(&okm),
                Err(_) => "none".to_string(),
            };
            println!("ikm={name} info={} len={len}: {out}", hex(info));
        }
    }
}
