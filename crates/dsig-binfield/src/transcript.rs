//! Fiat–Shamir transcript squeezing uniform 320-bit [`BinExt`] challenges from `TurboSHAKE256`.

use dsig_field::keccak::{DOMAIN_TRANSCRIPT, Digest, Sponge};

use crate::ext::BinExt;
use crate::gf64::GF2_64;

#[derive(Clone)]
pub struct BinTranscript {
    sponge: Sponge,
    buffer: [u8; 136],
    used: usize,
}

impl BinTranscript {
    pub fn new(protocol: &[u8]) -> Self {
        let mut t = Self { sponge: Sponge::new(12), buffer: [0; 136], used: 136 };
        t.absorb(b"dsig-v2/bin-transcript", protocol);
        t
    }

    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        self.sponge.absorb(&(label.len() as u64).to_le_bytes());
        self.sponge.absorb(label);
        self.sponge.absorb(&(data.len() as u64).to_le_bytes());
        self.sponge.absorb(data);
        self.used = self.buffer.len();
    }

    pub fn absorb_gf64(&mut self, label: &[u8], values: &[GF2_64]) {
        let bytes: Vec<u8> = values.iter().flat_map(|v| v.to_bytes()).collect();
        self.absorb(label, &bytes);
    }

    pub fn absorb_ext(&mut self, label: &[u8], values: &[BinExt]) {
        let bytes: Vec<u8> = values.iter().flat_map(|v| v.to_bytes()).collect();
        self.absorb(label, &bytes);
    }

    pub fn absorb_digest(&mut self, label: &[u8], digest: &Digest) {
        self.absorb(label, digest);
    }

    fn refill(&mut self) {
        let mut block = [0u8; 136];
        self.sponge.clone().finalize_into(DOMAIN_TRANSCRIPT, &mut block);
        self.sponge.absorb(b"squeeze");
        self.sponge.absorb(&block);
        self.buffer = block;
        self.used = 0;
    }

    pub fn next_u64(&mut self) -> u64 {
        if self.used + 8 > self.buffer.len() {
            self.refill();
        }
        let v = u64::from_le_bytes(self.buffer[self.used..self.used + 8].try_into().unwrap());
        self.used += 8;
        v
    }

    /// A uniform element of `GF(2^64)` (every 64-bit string is canonical, zero rejection).
    pub fn challenge_gf64(&mut self) -> GF2_64 {
        GF2_64(self.next_u64())
    }

    /// A uniform element of `GF(2^320)` (every 320-bit string is canonical, zero rejection).
    pub fn challenge_ext(&mut self) -> BinExt {
        BinExt([(); 5].map(|_| self.challenge_gf64()))
    }

    pub fn challenge_exts(&mut self, count: usize) -> Vec<BinExt> {
        (0..count).map(|_| self.challenge_ext()).collect()
    }

    pub fn challenge_index(&mut self, bits: usize) -> usize {
        assert!(bits < 64);
        if bits == 0 {
            return 0;
        }
        (self.next_u64() & ((1u64 << bits) - 1)) as usize
    }
}
