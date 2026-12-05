//! Randomness: [`SplitMix64`] for tests and benchmarks (not cryptographic) and [`XofRng`], a
//! TurboSHAKE256 stream seeded from the operating system, for prover coins (masks, salts).

use crate::ext5::Ext5;
use crate::fp::{Fp, P};
use crate::keccak::{DOMAIN_RNG, turboshake256};

#[derive(Clone, Debug)]
pub struct SplitMix64(u64);

impl SplitMix64 {
    pub const fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn next_u128(&mut self) -> u128 {
        (self.next_u64() as u128) << 64 | self.next_u64() as u128
    }

    pub fn fp(&mut self) -> Fp {
        Fp::new(self.next_u64() % P)
    }

    pub fn ext5(&mut self) -> Ext5 {
        Ext5([(); 5].map(|_| self.fp()))
    }

    pub fn fill(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(8) {
            let v = self.next_u64().to_le_bytes();
            chunk.copy_from_slice(&v[..chunk.len()]);
        }
    }
}

/// A TurboSHAKE256 output stream: block `i` is `TurboSHAKE256(seed | i, 0x1D, 136)`.
pub struct XofRng {
    seed: [u8; 32],
    counter: u64,
    block: [u8; 136],
    used: usize,
}

impl XofRng {
    pub fn from_seed(seed: [u8; 32]) -> Self {
        Self { seed, counter: 0, block: [0; 136], used: 136 }
    }

    /// Seeded from `/dev/urandom`.
    #[cfg(feature = "std")]
    pub fn from_os() -> std::io::Result<Self> {
        use std::io::Read;
        let mut seed = [0u8; 32];
        std::fs::File::open("/dev/urandom")?.read_exact(&mut seed)?;
        Ok(Self::from_seed(seed))
    }

    pub fn fill(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.used == self.block.len() {
                let mut input = [0u8; 40];
                input[..32].copy_from_slice(&self.seed);
                input[32..].copy_from_slice(&self.counter.to_le_bytes());
                turboshake256(&input, DOMAIN_RNG, &mut self.block);
                self.counter += 1;
                self.used = 0;
            }
            let take = (self.block.len() - self.used).min(out.len());
            out[..take].copy_from_slice(&self.block[self.used..self.used + take]);
            self.used += take;
            out = &mut out[take..];
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.fill(&mut b);
        u64::from_le_bytes(b)
    }

    pub fn fp(&mut self) -> Fp {
        loop {
            let v = self.next_u64() & ((1 << 61) - 1);
            if v < P {
                return Fp::from_canonical(v).unwrap();
            }
        }
    }

    pub fn ext5(&mut self) -> Ext5 {
        Ext5([(); 5].map(|_| self.fp()))
    }
}
