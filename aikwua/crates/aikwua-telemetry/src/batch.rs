//! The telemetry batch: samples, envelope checks, and packed batch limbs.
//!
//! A meter reports one [`Sample`] per interval (`power` and `link`, one byte each, in units of
//! full scale / 255). Each epoch covers [`MAX_SAMPLES`] = 128 intervals (256 bytes, packed into
//! 64 little-endian 32-bit limbs for the 8-block Poseidon2 sponge inside the hiding state-chain
//! proof).
//!
//! [`within`] mirrors `Aikwua.Envelope.Within`, [`batch_energy`] mirrors `Aikwua.StateChain.batchEnergy`,
//! [`batch_high_links`] mirrors `Aikwua.StateChain.batchHighLinks`, and [`pack_batch_limbs`] mirrors
//! `Aikwua.StateChain.packBatchLimbs`.

/// Bytes of the legacy batch header.
pub const HEADER_LEN: usize = 16;
/// The header's first four bytes.
pub const MAGIC: [u8; 4] = *b"AKW1";
/// Samples per epoch batch: 128 samples = 256 bytes = 64 packed 32-bit limbs.
pub const MAX_SAMPLES: usize = 128;
/// Byte length of an encoded 128-sample batch.
pub const BATCH_BYTES: usize = 2 * MAX_SAMPLES;
/// Number of 32-bit packed limbs per 128-sample batch.
pub const BATCH_LIMBS: usize = BATCH_BYTES / 4;

/// One metering interval: board power and interconnect utilisation, in units of full scale / 255.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sample {
    pub power: u8,
    pub link: u8,
}

/// The public header identifying a meter and epoch.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub meter_id: u32,
    pub epoch: u64,
}

impl Header {
    pub fn bytes(&self) -> [u8; HEADER_LEN] {
        let mut out = [0u8; HEADER_LEN];
        out[..4].copy_from_slice(&MAGIC);
        out[4..8].copy_from_slice(&self.meter_id.to_le_bytes());
        out[8..].copy_from_slice(&self.epoch.to_le_bytes());
        out
    }
}

/// The envelope's parameters (`Aikwua.Envelope.Params`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Params {
    pub power_cap: u8,
    pub link_high: u8,
    pub max_run: usize,
}

/// `Aikwua.Envelope.demoParams`, the parameters compiled into the Lean-emitted automaton.
pub const DEMO_PARAMS: Params = Params { power_cap: 200, link_high: 64, max_run: 4 };

/// `Aikwua.Envelope.encode`: interleave `[power_0, link_0, power_1, link_1, ...]`.
pub fn encode(samples: &[Sample]) -> Vec<u8> {
    samples.iter().flat_map(|s| [s.power, s.link]).collect()
}

/// Encode up to 128 samples into a fixed 256-byte zero-padded buffer.
pub fn encode_padded_256(samples: &[Sample]) -> [u8; BATCH_BYTES] {
    assert!(samples.len() <= MAX_SAMPLES, "at most {MAX_SAMPLES} samples per epoch");
    let mut out = [0u8; BATCH_BYTES];
    for (i, s) in samples.iter().enumerate() {
        out[2 * i] = s.power;
        out[2 * i + 1] = s.link;
    }
    out
}

/// Pack 256 encoded sample bytes into 64 little-endian 32-bit limbs (`Aikwua.StateChain.packBatchLimbs`).
pub fn pack_batch_limbs(bytes: &[u8; BATCH_BYTES]) -> [u64; BATCH_LIMBS] {
    core::array::from_fn(|c| {
        u32::from_le_bytes([
            bytes[4 * c],
            bytes[4 * c + 1],
            bytes[4 * c + 2],
            bytes[4 * c + 3],
        ]) as u64
    })
}

/// Cumulative power sum of a batch (`Aikwua.StateChain.batchEnergy`).
pub fn batch_energy(samples: &[Sample]) -> u64 {
    samples.iter().map(|s| s.power as u64).sum()
}

/// Count of intervals with `link > DEMO_PARAMS.link_high` (`Aikwua.StateChain.batchHighLinks`).
pub fn batch_high_links(samples: &[Sample]) -> u64 {
    samples.iter().filter(|s| s.link > DEMO_PARAMS.link_high).count() as u64
}

/// `Aikwua.Envelope.Within`: every power at most the cap, and every window of `max_run + 1`
/// consecutive samples holds one whose utilisation is at most `link_high`.
pub fn within(p: &Params, samples: &[Sample]) -> bool {
    samples.iter().all(|s| s.power <= p.power_cap)
        && samples.windows(p.max_run + 1).all(|w| w.iter().any(|s| s.link <= p.link_high))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn header_layout() {
        let h = Header { meter_id: 0x0403_0201, epoch: 0x0c0b_0a09_0807_0605 };
        assert_eq!(h.bytes(), *b"AKW1\x01\x02\x03\x04\x05\x06\x07\x08\x09\x0a\x0b\x0c");
    }

    /// The same three batches the Lean file decides (`EnvelopeDescriptor.lean`).
    #[test]
    fn within_agrees_with_the_lean_examples() {
        let hi = Sample { power: 100, link: 200 };
        let lo = Sample { power: 100, link: 10 };
        assert!(within(&DEMO_PARAMS, &[hi, hi, hi, hi, lo, hi, hi, hi, hi]));
        assert!(!within(&DEMO_PARAMS, &[lo, hi, hi, hi, hi, hi, lo]));
        assert!(!within(&DEMO_PARAMS, &[lo, Sample { power: 201, link: 0 }, lo]));
    }
}
