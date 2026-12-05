//! Type-safe binary-field Fiat–Shamir transcript backed by [`dsig_field::Transcript`].

use dsig_field::Transcript;
use dsig_field::keccak::Digest;

use crate::ext::BinExt;
use crate::gf64::GF2_64;

#[derive(Clone)]
pub struct BinTranscript(Transcript);

impl BinTranscript {
    pub fn new(protocol: &[u8]) -> Self {
        Self(Transcript::with_domain(b"dsig-v2/bin-transcript", protocol))
    }

    #[inline]
    pub fn inner(&self) -> &Transcript {
        &self.0
    }

    #[inline]
    pub fn inner_mut(&mut self) -> &mut Transcript {
        &mut self.0
    }

    #[inline]
    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        self.0.absorb(label, data);
    }

    #[inline]
    pub fn absorb_gf64(&mut self, label: &[u8], values: &[GF2_64]) {
        self.0.absorb_field(label, values);
    }

    #[inline]
    pub fn absorb_ext(&mut self, label: &[u8], values: &[BinExt]) {
        self.0.absorb_field(label, values);
    }

    #[inline]
    pub fn absorb_digest(&mut self, label: &[u8], digest: &Digest) {
        self.0.absorb_digest(label, digest);
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.0.next_u64()
    }

    /// A uniform element of `GF(2^64)` (every 64-bit string is canonical, zero rejection).
    #[inline]
    pub fn challenge_gf64(&mut self) -> GF2_64 {
        self.0.challenge()
    }

    /// A uniform element of `GF(2^320)` (every 320-bit string is canonical, zero rejection).
    #[inline]
    pub fn challenge_ext(&mut self) -> BinExt {
        self.0.challenge()
    }

    #[inline]
    pub fn challenge_exts(&mut self, count: usize) -> Vec<BinExt> {
        self.0.challenges(count)
    }

    #[inline]
    pub fn challenge_index(&mut self, bits: usize) -> usize {
        self.0.challenge_index(bits)
    }
}
