//! Helpers shared by the differential tests' Rust halves.

/// Bytes in hex, two digits each, as the Lean halves' `hex` prints them.
pub fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// The bytes `hex` prints, from its digits.
pub fn unhex<const N: usize>(s: &str) -> [u8; N] {
    std::array::from_fn(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).unwrap())
}
