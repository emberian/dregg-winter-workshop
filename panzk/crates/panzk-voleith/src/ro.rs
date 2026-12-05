//! The random oracle: TurboSHAKE256 (`Keccak-p[1600, 12]`, the sponge of `dsig-field`) with a
//! length-prefixed label for domain separation.

use dsig_field::keccak::{DOMAIN_IDEAL_ORACLE, Sponge};

/// Bytes of every digest: commitments, `h_com`, `h_V` and the challenges. 400 bits, so that
/// a quantum collision search over `t = 2^64` queries, which succeeds with probability about
/// `t^3 / 2^400`, stays far below `2^-128` (the width `dsig-whir` uses for its Merkle trees).
pub const DIGEST_BYTES: usize = 50;
pub type Digest = [u8; DIGEST_BYTES];

#[derive(Clone)]
pub struct Ro(Sponge);

impl Ro {
    pub fn new(label: &[u8]) -> Self {
        let mut s = Sponge::new(12);
        s.absorb(&(label.len() as u64).to_le_bytes()).absorb(label);
        Self(s)
    }

    pub fn absorb(&mut self, data: &[u8]) -> &mut Self {
        self.0.absorb(data);
        self
    }

    /// Absorb the words little-endian, as one byte string.
    pub fn absorb_words(&mut self, data: &[u64]) -> &mut Self {
        let mut buf = [0u8; 8 * 512];
        for chunk in data.chunks(512) {
            for (b, w) in buf.chunks_exact_mut(8).zip(chunk) {
                b.copy_from_slice(&w.to_le_bytes());
            }
            self.0.absorb(&buf[..8 * chunk.len()]);
        }
        self
    }

    pub fn squeeze(&self, out: &mut [u8]) {
        self.0.clone().finalize_into(DOMAIN_IDEAL_ORACLE, out);
    }

    pub fn digest(&self) -> Digest {
        let mut out = [0u8; DIGEST_BYTES];
        self.squeeze(&mut out);
        out
    }
}
