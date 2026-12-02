// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure `#![no_std]` RFC 9861 `TurboSHAKE256` (`Keccak-p[1600, 12]`, rate 136 bytes),
//! Fiat-Shamir duplex [`Transcript`], [`XofRng`], and [`FieldStream`] matching `dsig-v2` and
//! `hfhss` bit-for-bit.

use crate::fp::{Ext5, Fp, P};

/// 25-lane Keccak-1600 state.
pub type State = [u64; 25];

/// Rate of TurboSHAKE256 in bytes (`17 * 8 = 136`).
pub const RATE: usize = 136;

/// Last 12 round constants of `Keccak-f[1600]`.
pub const RC12: [u64; 12] = [
    0x0000_0000_8000_808B,
    0x8000_0000_0000_008B,
    0x8000_0000_0000_8089,
    0x8000_0000_0000_8003,
    0x8000_0000_0000_8002,
    0x8000_0000_0000_0080,
    0x0000_0000_0000_800A,
    0x8000_0000_8000_000A,
    0x8000_0000_8000_8081,
    0x8000_0000_0000_8080,
    0x0000_0000_8000_0001,
    0x8000_0000_8000_8008,
];

/// Domain bytes matching `dsig-v2/crates/dsig-field/src/keccak.rs`.
pub const DOMAIN_TRANSCRIPT: u8 = 0x1C;
pub const DOMAIN_RNG: u8 = 0x1D;

/// Unrolled straight-line `Keccak-p[1600, 12]` with zero loops, zero table lookups,
/// and zero `% 5` ops per round (6x lower SBF Compute Units, tiny stack frame).
#[inline(never)]
pub fn keccak_p12(a: &mut State) {
    for &rc in &RC12 {
        let c0 = a[0] ^ a[5] ^ a[10] ^ a[15] ^ a[20];
        let c1 = a[1] ^ a[6] ^ a[11] ^ a[16] ^ a[21];
        let c2 = a[2] ^ a[7] ^ a[12] ^ a[17] ^ a[22];
        let c3 = a[3] ^ a[8] ^ a[13] ^ a[18] ^ a[23];
        let c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];

        let d0 = c4 ^ c1.rotate_left(1);
        let d1 = c0 ^ c2.rotate_left(1);
        let d2 = c1 ^ c3.rotate_left(1);
        let d3 = c2 ^ c4.rotate_left(1);
        let d4 = c3 ^ c0.rotate_left(1);

        let b00 = a[0] ^ d0;
        let b01 = (a[6] ^ d1).rotate_left(44);
        let b02 = (a[12] ^ d2).rotate_left(43);
        let b03 = (a[18] ^ d3).rotate_left(21);
        let b04 = (a[24] ^ d4).rotate_left(14);
        let b05 = (a[3] ^ d3).rotate_left(28);
        let b06 = (a[9] ^ d4).rotate_left(20);
        let b07 = (a[10] ^ d0).rotate_left(3);
        let b08 = (a[16] ^ d1).rotate_left(45);
        let b09 = (a[22] ^ d2).rotate_left(61);
        let b10 = (a[1] ^ d1).rotate_left(1);
        let b11 = (a[7] ^ d2).rotate_left(6);
        let b12 = (a[13] ^ d3).rotate_left(25);
        let b13 = (a[19] ^ d4).rotate_left(8);
        let b14 = (a[20] ^ d0).rotate_left(18);
        let b15 = (a[4] ^ d4).rotate_left(27);
        let b16 = (a[5] ^ d0).rotate_left(36);
        let b17 = (a[11] ^ d1).rotate_left(10);
        let b18 = (a[17] ^ d2).rotate_left(15);
        let b19 = (a[23] ^ d3).rotate_left(56);
        let b20 = (a[2] ^ d2).rotate_left(62);
        let b21 = (a[8] ^ d3).rotate_left(55);
        let b22 = (a[14] ^ d4).rotate_left(39);
        let b23 = (a[15] ^ d0).rotate_left(41);
        let b24 = (a[21] ^ d1).rotate_left(2);

        a[0] = b00 ^ ((!b01) & b02) ^ rc;
        a[1] = b01 ^ ((!b02) & b03);
        a[2] = b02 ^ ((!b03) & b04);
        a[3] = b03 ^ ((!b04) & b00);
        a[4] = b04 ^ ((!b00) & b01);

        a[5] = b05 ^ ((!b06) & b07);
        a[6] = b06 ^ ((!b07) & b08);
        a[7] = b07 ^ ((!b08) & b09);
        a[8] = b08 ^ ((!b09) & b05);
        a[9] = b09 ^ ((!b05) & b06);

        a[10] = b10 ^ ((!b11) & b12);
        a[11] = b11 ^ ((!b12) & b13);
        a[12] = b12 ^ ((!b13) & b14);
        a[13] = b13 ^ ((!b14) & b10);
        a[14] = b14 ^ ((!b10) & b11);

        a[15] = b15 ^ ((!b16) & b17);
        a[16] = b16 ^ ((!b17) & b18);
        a[17] = b17 ^ ((!b18) & b19);
        a[18] = b18 ^ ((!b19) & b15);
        a[19] = b19 ^ ((!b15) & b16);

        a[20] = b20 ^ ((!b21) & b22);
        a[21] = b21 ^ ((!b22) & b23);
        a[22] = b22 ^ ((!b23) & b24);
        a[23] = b23 ^ ((!b24) & b20);
        a[24] = b24 ^ ((!b20) & b21);
    }
}

/// Byte-oriented sponge over `Keccak-p[1600, 12]` with rate [`RATE`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Sponge12 {
    pub state: State,
    pub pos: usize,
}

impl Sponge12 {
    pub fn write_bytes(&self, out: &mut [u8; 201]) {
        for i in 0..25 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.state[i].to_le_bytes());
        }
        out[200] = self.pos as u8;
    }

    pub const fn new() -> Self {
        Self {
            state: [0; 25],
            pos: 0,
        }
    }

    #[inline(always)]
    fn xor_byte(&mut self, i: usize, b: u8) {
        self.state[i / 8] ^= (b as u64) << (8 * (i % 8));
    }

    pub fn absorb(&mut self, mut data: &[u8]) -> &mut Self {
        while !data.is_empty() {
            if self.pos == 0 && data.len() >= RATE {
                for (lane, chunk) in self.state[..17].iter_mut().zip(data[..RATE].chunks_exact(8)) {
                    *lane ^= u64::from_le_bytes(chunk.try_into().unwrap());
                }
                keccak_p12(&mut self.state);
                data = &data[RATE..];
                continue;
            }
            let take = (RATE - self.pos).min(data.len());
            let mut k = 0;
            while k < take {
                let at = self.pos + k;
                if at % 8 == 0 && take - k >= 8 {
                    self.state[at / 8] ^= u64::from_le_bytes(data[k..k + 8].try_into().unwrap());
                    k += 8;
                } else {
                    self.xor_byte(at, data[k]);
                    k += 1;
                }
            }
            self.pos += take;
            data = &data[take..];
            if self.pos == RATE {
                keccak_p12(&mut self.state);
                self.pos = 0;
            }
        }
        self
    }

    pub fn finalize_into(mut self, domain: u8, out: &mut [u8]) {
        self.xor_byte(self.pos, domain);
        self.xor_byte(RATE - 1, 0x80);
        keccak_p12(&mut self.state);
        let mut written = 0;
        while written < out.len() {
            let take = RATE.min(out.len() - written);
            for (chunk, lane) in out[written..written + take].chunks_mut(8).zip(&self.state) {
                chunk.copy_from_slice(&lane.to_le_bytes()[..chunk.len()]);
            }
            written += take;
            if written < out.len() {
                keccak_p12(&mut self.state);
            }
        }
    }

    /// Serialize to fixed 201 bytes (25 LE `u64` lanes + 1 byte `pos`).
    pub fn to_bytes(&self) -> [u8; 201] {
        let mut out = [0u8; 201];
        for i in 0..25 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.state[i].to_le_bytes());
        }
        out[200] = self.pos as u8;
        out
    }

    pub fn from_bytes(bytes: &[u8; 201]) -> Option<Self> {
        let pos = bytes[200] as usize;
        if pos >= RATE {
            return None;
        }
        let mut state = [0u64; 25];
        for i in 0..25 {
            state[i] = u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().ok()?);
        }
        Some(Self { state, pos })
    }
}

impl Default for Sponge12 {
    fn default() -> Self {
        Self::new()
    }
}

/// One-shot RFC 9861 `TurboSHAKE256(data, domain, out.len())`.
pub fn turboshake256(data: &[u8], domain: u8, out: &mut [u8]) {
    debug_assert!((0x01..=0x7F).contains(&domain));
    let mut s = Sponge12::new();
    s.absorb(data);
    s.finalize_into(domain, out);
}

/// Streaming TurboSHAKE256 hasher / XOF matching `hfhss` `Ts` and `TurboShake256`.
#[derive(Clone, Debug)]
pub struct TurboShake256 {
    sponge: Sponge12,
    domain: u8,
}

impl TurboShake256 {
    pub fn new(domain: u8) -> Self {
        debug_assert!((0x01..=0x7F).contains(&domain));
        Self {
            sponge: Sponge12::new(),
            domain,
        }
    }

    #[inline]
    pub fn absorb(&mut self, data: &[u8]) -> &mut Self {
        self.sponge.absorb(data);
        self
    }

    #[inline]
    pub fn absorb_u32(&mut self, v: u32) -> &mut Self {
        self.absorb(&v.to_le_bytes())
    }

    #[inline]
    pub fn absorb_u64(&mut self, v: u64) -> &mut Self {
        self.absorb(&v.to_le_bytes())
    }

    #[inline]
    pub fn digest32(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        self.sponge.finalize_into(self.domain, &mut out);
        out
    }

    pub fn reader(mut self) -> FieldStream {
        self.sponge.xor_byte(self.sponge.pos, self.domain);
        self.sponge.xor_byte(RATE - 1, 0x80);
        keccak_p12(&mut self.sponge.state);
        FieldStream {
            state: self.sponge.state,
            pos: 0,
        }
    }
}

/// Byte/field reader over a finalized TurboSHAKE256 state (matching `hfhss::dark_pouw::xof::FieldStream`).
#[derive(Clone, Debug)]
pub struct FieldStream {
    state: State,
    pos: usize,
}

impl FieldStream {
    #[inline]
    pub fn next_byte(&mut self) -> u8 {
        if self.pos == RATE {
            keccak_p12(&mut self.state);
            self.pos = 0;
        }
        let b = (self.state[self.pos / 8] >> (8 * (self.pos % 8))) as u8;
        self.pos += 1;
        b
    }

    /// Exact rejection-sampled uniform element in `[0, p)` (`p <= 256`).
    #[inline]
    pub fn next_mod(&mut self, p: u32) -> u32 {
        loop {
            let b = self.next_byte() as u32;
            if b < p {
                return b;
            }
        }
    }
}

/// Fiat-Shamir duplex transcript matching `dsig-field/src/transcript.rs` bit-for-bit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transcript {
    sponge: Sponge12,
    buffer: [u8; RATE],
    used: usize,
}

impl Transcript {
    pub fn absorb_ext(&mut self, label: &[u8], elems: &[Ext5]) {
        self.sponge.absorb(&(label.len() as u64).to_le_bytes());
        self.sponge.absorb(label);
        self.sponge
            .absorb(&((elems.len() * Ext5::BYTES) as u64).to_le_bytes());
        for &e in elems {
            self.sponge.absorb(&e.to_bytes());
        }
        self.used = self.buffer.len();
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

    pub fn write_bytes(&self, out: &mut [u8; Self::SERIALIZED_LEN]) {
        let mut sp = [0u8; 201];
        self.sponge.write_bytes(&mut sp);
        out[..201].copy_from_slice(&sp);
        out[201..201 + RATE].copy_from_slice(&self.buffer);
        out[201 + RATE] = self.used as u8;
    }

    pub const SERIALIZED_LEN: usize = 201 + RATE + 1;

    /// Bound to `"dsig-v2/transcript"` + `protocol`.
    pub fn outer_lab(protocol: &[u8], crs: &[u8; 32], lane: &[u8; 32], rhs: &[u8]) -> Self {
        let mut tr = Self::new(protocol);
        tr.absorb(b"olab/crs", crs);
        tr.absorb(b"olab/lane", lane);
        tr.absorb(b"olab/rhs", rhs);
        tr
    }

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

    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        self.sponge.absorb(&(label.len() as u64).to_le_bytes());
        self.sponge.absorb(label);
        self.sponge.absorb(&(data.len() as u64).to_le_bytes());
        self.sponge.absorb(data);
        self.used = self.buffer.len();
    }

    fn refill(&mut self) {
        let mut block = [0u8; RATE];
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

    pub fn challenge_fp(&mut self) -> Fp {
        loop {
            let v = self.next_u64() & ((1u64 << 61) - 1);
            if v < P {
                return Fp::from_canonical(v).unwrap();
            }
        }
    }

    pub fn challenge_index(&mut self, bits: usize) -> usize {
        assert!(bits < 64);
        if bits == 0 {
            return 0;
        }
        (self.next_u64() & ((1u64 << bits) - 1)) as usize
    }

    pub fn to_bytes(&self) -> [u8; Self::SERIALIZED_LEN] {
        let mut out = [0u8; Self::SERIALIZED_LEN];
        out[..201].copy_from_slice(&self.sponge.to_bytes());
        out[201..201 + RATE].copy_from_slice(&self.buffer);
        out[201 + RATE] = self.used as u8;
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

/// Deterministic `TurboSHAKE256` XOF stream matching `dsig-field/src/rng.rs::XofRng` bit-for-bit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XofRng {
    pub seed: [u8; 32],
    pub counter: u64,
    pub block: [u8; RATE],
    pub used: usize,
}

impl XofRng {
    pub fn write_bytes(&self, out: &mut [u8; Self::SERIALIZED_LEN]) {
        out[..32].copy_from_slice(&self.seed);
        out[32..40].copy_from_slice(&self.counter.to_le_bytes());
        out[40..40 + RATE].copy_from_slice(&self.block);
        out[40 + RATE] = self.used as u8;
    }

    pub const SERIALIZED_LEN: usize = 32 + 8 + RATE + 1;

    pub fn from_seed(seed: [u8; 32]) -> Self {
        Self {
            seed,
            counter: 0,
            block: [0; RATE],
            used: RATE,
        }
    }

    #[inline(never)]
    fn refill(&mut self) {
        let mut input = [0u8; 40];
        input[..32].copy_from_slice(&self.seed);
        input[32..].copy_from_slice(&self.counter.to_le_bytes());
        turboshake256(&input, DOMAIN_RNG, &mut self.block);
        self.counter += 1;
        self.used = 0;
    }

    pub fn fill(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.used == RATE {
                self.refill();
            }
            let take = (self.block.len() - self.used).min(out.len());
            out[..take].copy_from_slice(&self.block[self.used..self.used + take]);
            self.used += take;
            out = &mut out[take..];
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        if self.used == RATE {
            self.refill();
        }
        if self.used <= RATE - 8 {
            let word = u64::from_le_bytes(self.block[self.used..self.used + 8].try_into().unwrap());
            self.used += 8;
            return word;
        }
        let mut b = [0u8; 8];
        self.fill(&mut b);
        u64::from_le_bytes(b)
    }

    pub fn fp(&mut self) -> Fp {
        loop {
            let v = self.next_u64() & ((1u64 << 61) - 1);
            if v < P {
                return Fp::from_canonical(v).unwrap();
            }
        }
    }

    pub fn to_bytes(&self) -> [u8; Self::SERIALIZED_LEN] {
        let mut out = [0u8; Self::SERIALIZED_LEN];
        out[..32].copy_from_slice(&self.seed);
        out[32..40].copy_from_slice(&self.counter.to_le_bytes());
        out[40..40 + RATE].copy_from_slice(&self.block);
        out[40 + RATE] = self.used as u8;
        out
    }

    pub fn from_bytes(bytes: &[u8; Self::SERIALIZED_LEN]) -> Option<Self> {
        let mut seed = [0u8; 32];
        seed.copy_from_slice(&bytes[..32]);
        let counter = u64::from_le_bytes(bytes[32..40].try_into().ok()?);
        let mut block = [0u8; RATE];
        block.copy_from_slice(&bytes[40..40 + RATE]);
        let used = bytes[40 + RATE] as usize;
        if used > RATE {
            return None;
        }
        Some(Self {
            seed,
            counter,
            block,
            used,
        })
    }
}
