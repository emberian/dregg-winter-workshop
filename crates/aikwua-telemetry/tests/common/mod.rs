//! A meter: an RFC 6979 ES256 signer from the RustCrypto `p256` crate, independent of the
//! verifier in dsig-realcrypto that the proof system checks against.

#![allow(dead_code)]

use aikwua_telemetry::batch::{Header, Sample, message};
use aikwua_telemetry::system::{SignedBatch, Statement};
use p256::ecdsa::signature::Signer;
use p256::ecdsa::{Signature, SigningKey};

pub struct Meter {
    pub id: u32,
    key: SigningKey,
}

impl Meter {
    /// A meter whose secret key is derived from `seed` (a test key, not a real one).
    pub fn new(id: u32, seed: u8) -> Self {
        let mut bytes = [0u8; 32];
        for (i, b) in bytes.iter_mut().enumerate() {
            *b = seed.wrapping_mul(31).wrapping_add(i as u8).wrapping_mul(97) ^ 0x5a;
        }
        bytes[0] = 0x11;
        Self { id, key: SigningKey::from_bytes(&bytes.into()).expect("a scalar in range") }
    }

    pub fn qx_qy(&self) -> ([u8; 32], [u8; 32]) {
        let p = self.key.verifying_key().to_encoded_point(false);
        ((*p.x().expect("affine")).into(), (*p.y().expect("affine")).into())
    }

    pub fn statement(&self, epoch: u64, samples: usize) -> Statement {
        let (qx, qy) = self.qx_qy();
        Statement { qx, qy, header: Header { meter_id: self.id, epoch }, samples }
    }

    /// Sign `header ‖ encode(samples)` with ES256.
    pub fn sign(&self, epoch: u64, samples: &[Sample]) -> SignedBatch {
        let msg = message(&Header { meter_id: self.id, epoch }, samples);
        let sig: Signature = self.key.sign(&msg);
        let (r, s) = sig.split_bytes();
        SignedBatch { samples: samples.to_vec(), r: r.into(), s: s.into() }
    }
}

/// A deterministic generator (xorshift64*), so failures reproduce.
pub struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// A batch of `n` samples inside the demonstration envelope: power at most 200, runs of at most
/// four intervals above 64.
pub fn compliant(rng: &mut Rng, n: usize) -> Vec<Sample> {
    let mut run = 0;
    (0..n)
        .map(|_| {
            let power = rng.below(201) as u8;
            let high = run < 4 && rng.below(2) == 0;
            run = if high { run + 1 } else { 0 };
            let link = if high { 65 + rng.below(191) as u8 } else { rng.below(65) as u8 };
            Sample { power, link }
        })
        .collect()
}
