//! Deterministic test helpers for enrolled anti-kleptographic PQ meters and compliant batches.

#![allow(dead_code)]

use aikwua_telemetry::batch::Sample;
use aikwua_telemetry::pq_meter::{EnrolledStaticPk, HostBoundaryDiode, fp};
use aikwua_telemetry::state_chain::MeterState;
use dsig_field::Fp;

/// A deterministic generator (xorshift64*) so tests reproduce across runs.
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

    pub fn salt(&mut self) -> [Fp; 2] {
        [fp(self.next() & ((1u64 << 56) - 1)), fp(self.next() & ((1u64 << 56) - 1))]
    }
}

/// An enrolled test meter paired with a host boundary diode.
pub struct TestFacility {
    pub key: EnrolledStaticPk,
    pub diode: HostBoundaryDiode,
}

impl TestFacility {
    pub fn new(meter_id: u32, seed_byte: u8) -> Self {
        let key = EnrolledStaticPk::enroll_from_seed(meter_id, [seed_byte; 32]);
        let diode = HostBoundaryDiode::new([seed_byte.wrapping_add(0x42); 32]);
        Self { key, diode }
    }

    pub fn genesis(&self, rng: &mut Rng) -> MeterState {
        MeterState::genesis(self.key.meter_id, self.key.pk_leaf(), rng.salt())
    }
}

/// A batch of `n` samples inside `DEMO_PARAMS`: power `<= 200`, runs of at most 4 intervals
/// with `link > 64`.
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
