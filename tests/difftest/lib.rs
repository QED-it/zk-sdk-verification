//! Helpers shared by the differential tests' Rust halves.
pub mod sigma;

/// Bytes in hex, two digits each, as the Lean halves' `hex` prints them.
pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// The bytes `hex` prints, from its digits.
pub fn unhex(s: &str) -> Vec<u8> {
    (0..s.len() / 2).map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap()).collect()
}
