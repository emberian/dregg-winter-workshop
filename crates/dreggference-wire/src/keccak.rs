// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Re-exports `TurboSHAKE256`, `Sponge12`, `FieldStream`, `XofRng`, and `keccak_p12` from
//! `hfhss-wire` (`dsig-field` on host/WASM, straight-line `keccak_p12` on Solana SBF),
//! plus the fixed-buffer serializable `Transcript` (`338 B`) matching `dsig-field::Transcript`.

use crate::fp::{Ext5, Fp, EXT_BYTES, P};

pub use hfhss_wire::keccak::{
    keccak_p12, turboshake256, FieldStream, Sponge12, State, TurboShake256, XofRng, DOMAIN_RNG,
    DOMAIN_TRANSCRIPT, RATE, RC12,
};

/// Fiat-Shamir duplex transcript matching `dsig-field/src/transcript.rs` bit-for-bit,
/// with fixed-size `338 B` serialization for multi-transaction Solana PDA state machines.
#[derive(Clone)]
pub struct Transcript {
    sponge: Sponge12,
    buffer: [u8; RATE],
    used: usize,
}

impl core::fmt::Debug for Transcript {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Transcript")
            .field("pos", &self.sponge.pos)
            .field("used", &self.used)
            .finish()
    }
}

impl PartialEq for Transcript {
    fn eq(&self, other: &Self) -> bool {
        self.sponge.state == other.sponge.state
            && self.sponge.pos == other.sponge.pos
            && self.buffer == other.buffer
            && self.used == other.used
    }
}

impl Eq for Transcript {}

impl Transcript {
    pub const SERIALIZED_LEN: usize = 201 + RATE + 1;

    pub fn new(protocol: &[u8]) -> Self {
        Self::with_domain(b"dsig-v2/transcript", protocol)
    }

    pub fn with_domain(domain: &[u8], protocol: &[u8]) -> Self {
        let mut t = Self {
            sponge: Sponge12::new(),
            buffer: [0u8; RATE],
            used: RATE,
        };
        t.absorb(domain, protocol);
        t
    }

    pub fn outer_lab(protocol: &[u8], crs: &[u8; 32], lane: &[u8; 32], rhs: &[u8]) -> Self {
        let mut tr = Self::new(protocol);
        tr.absorb(b"olab/crs", crs);
        tr.absorb(b"olab/lane", lane);
        tr.absorb(b"olab/rhs", rhs);
        tr
    }

    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        self.sponge.absorb(&(label.len() as u64).to_le_bytes());
        self.sponge.absorb(label);
        self.sponge.absorb(&(data.len() as u64).to_le_bytes());
        self.sponge.absorb(data);
        self.used = self.buffer.len();
    }

    pub fn absorb_ext(&mut self, label: &[u8], elems: &[Ext5]) {
        self.sponge.absorb(&(label.len() as u64).to_le_bytes());
        self.sponge.absorb(label);
        self.sponge
            .absorb(&((elems.len() * EXT_BYTES) as u64).to_le_bytes());
        for &e in elems {
            self.sponge.absorb(&e.to_bytes());
        }
        self.used = self.buffer.len();
    }

    fn refill(&mut self) {
        let mut block = [0u8; RATE];
        self.sponge
            .clone()
            .finalize_into(DOMAIN_TRANSCRIPT, &mut block);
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

    pub fn challenge_fp(&mut self) -> Fp {
        loop {
            let v = self.next_u64() & ((1u64 << 61) - 1);
            if v < P {
                return Fp::from_canonical(v).unwrap();
            }
        }
    }

    pub fn challenge_ext(&mut self) -> Ext5 {
        Ext5([
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
            self.challenge_fp(),
        ])
    }

    pub fn challenge_index(&mut self, bits: usize) -> usize {
        assert!(bits < 64);
        if bits == 0 {
            return 0;
        }
        (self.next_u64() & ((1u64 << bits) - 1)) as usize
    }

    pub fn write_bytes(&self, out: &mut [u8; Self::SERIALIZED_LEN]) {
        let mut sp = [0u8; 201];
        self.sponge.write_bytes(&mut sp);
        out[..201].copy_from_slice(&sp);
        out[201..201 + RATE].copy_from_slice(&self.buffer);
        out[201 + RATE] = self.used as u8;
    }

    pub fn to_bytes(&self) -> [u8; Self::SERIALIZED_LEN] {
        let mut out = [0u8; Self::SERIALIZED_LEN];
        self.write_bytes(&mut out);
        out
    }

    pub fn from_bytes(bytes: &[u8; Self::SERIALIZED_LEN]) -> Option<Self> {
        let sponge = Sponge12::from_bytes(bytes[..201].try_into().ok()?)?;
        let mut buffer = [0u8; RATE];
        buffer.copy_from_slice(&bytes[201..201 + RATE]);
        let used = bytes[201 + RATE] as usize;
        if used > RATE {
            return None;
        }
        Some(Self {
            sponge,
            buffer,
            used,
        })
    }
}
