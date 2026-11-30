//! The telemetry batch: what a meter signs, and the envelope it is checked against.
//!
//! A meter reports one [`Sample`] per interval and, once per batch, signs the message
//!
//! ```text
//! header (16 bytes) = "AKW1" ‖ meter id (u32, LE) ‖ epoch (u64, LE)
//! body (2 N bytes)  = power_0 ‖ link_0 ‖ power_1 ‖ link_1 ‖ ...
//! ```
//!
//! with ECDSA P-256 over SHA-256 (ES256). The body is `Aikwua.Envelope.encode` of the samples
//! (`lean/Aikwua/Envelope.lean`). The header is public; the body is the prover's.
//!
//! [`within`] is the envelope as `Aikwua.Envelope.Within` states it, over windows of samples. The
//! proof system does not call it: it checks the Lean-emitted automaton instead, and the tests
//! compare the two on many batches.

/// Bytes of the header.
pub const HEADER_LEN: usize = 16;
/// The header's first four bytes.
pub const MAGIC: [u8; 4] = *b"AKW1";
/// Most samples one batch can hold: the automaton reads 256 bytes.
pub const MAX_SAMPLES: usize = 128;

/// One metering interval: board power and interconnect utilisation, in units of full scale / 255.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sample {
    pub power: u8,
    pub link: u8,
}

/// The public part of a signed batch.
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

/// `Aikwua.Envelope.demoParams`, the parameters the emitted automaton is compiled for.
pub const DEMO_PARAMS: Params = Params { power_cap: 200, link_high: 64, max_run: 4 };

/// `Aikwua.Envelope.encode`.
pub fn encode(samples: &[Sample]) -> Vec<u8> {
    samples.iter().flat_map(|s| [s.power, s.link]).collect()
}

/// What the meter signs.
pub fn message(header: &Header, samples: &[Sample]) -> Vec<u8> {
    let mut m = header.bytes().to_vec();
    m.extend(encode(samples));
    m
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
