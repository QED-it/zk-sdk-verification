//! A fixed-seed `getrandom` (`Cargo.toml`): SplitMix64 from 0, so the sdk's `OsRng` draws the same
//! bytes, and `generate` writes the same vectors, on every run.
use std::{
    fmt,
    sync::atomic::{AtomicU64, Ordering::Relaxed},
};

/// Never returned: the stream does not fail.
#[derive(Debug)]
pub enum Error {}

impl fmt::Display for Error {
    fn fmt(&self, _: &mut fmt::Formatter) -> fmt::Result {
        match *self {}
    }
}

impl std::error::Error for Error {}

const GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;
static STATE: AtomicU64 = AtomicU64::new(0);

/// Fills `dest` with SplitMix64's next outputs, little-endian.
pub fn getrandom(dest: &mut [u8]) -> Result<(), Error> {
    for chunk in dest.chunks_mut(8) {
        let mut z = STATE.fetch_add(GAMMA, Relaxed).wrapping_add(GAMMA);
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        chunk.copy_from_slice(&(z ^ (z >> 31)).to_le_bytes()[..chunk.len()]);
    }
    Ok(())
}
