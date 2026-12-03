// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-allocator `#![no_std]` RFC 9861 `TurboSHAKE256` (`Keccak-p[1600, 12]`, rate 136 bytes),
//! rejection-sampled finite-field XOF streams, binary Merkle verification, `Transcript`, and `XofRng`.

use crate::fp61::{Ext5, Fp, EXT_BYTES, P61};

pub use dsig_field::keccak::{turboshake256, State, RATE};
pub type Digest = [u8; 32];

/// Domain-separation bytes shared across `hfhss` and `dreggference` (`0x01..=0x7F`, RFC 9861).
pub mod ds {
    // Dark-PoUW (`hfhss::dark_pouw::xof::ds`)
    pub const LEAF: u8 = 0x10;
    pub const NODE: u8 = 0x11;
    pub const NOISE: u8 = 0x12;
    pub const TICKET: u8 = 0x13;
    pub const FREIVALDS: u8 = 0x14;
    pub const KEYGEN: u8 = 0x15;
    pub const SEED: u8 = 0x17;
    pub const TICKET_NH: u8 = 0x18;
    pub const RANDOMIZER: u8 = 0x19;
    // Custody & transcripts
    pub const GGM_PRG: u8 = 0x1A;
    pub const BATCH: u8 = 0x1B;
    pub const DOMAIN_TRANSCRIPT: u8 = 0x1C;
    pub const DOMAIN_RNG: u8 = 0x1D;
    pub const MAC_KEY: u8 = 0x1E;
    pub const ZERO: u8 = 0x21;
    pub const CHALLENGE: u8 = 0x22;
    pub const COMMIT: u8 = 0x23;
    pub const REFRESH: u8 = 0x24;
}

pub const DOMAIN_TRANSCRIPT: u8 = ds::DOMAIN_TRANSCRIPT;
pub const DOMAIN_RNG: u8 = ds::DOMAIN_RNG;

/// Last 12 round constants of `Keccak-f[1600]` (from `dsig_field::keccak::RC`).
pub const RC12: [u64; 12] = [
    dsig_field::keccak::RC[12],
    dsig_field::keccak::RC[13],
    dsig_field::keccak::RC[14],
    dsig_field::keccak::RC[15],
    dsig_field::keccak::RC[16],
    dsig_field::keccak::RC[17],
    dsig_field::keccak::RC[18],
    dsig_field::keccak::RC[19],
    dsig_field::keccak::RC[20],
    dsig_field::keccak::RC[21],
    dsig_field::keccak::RC[22],
    dsig_field::keccak::RC[23],
];

#[cfg(feature = "count-perms")]
static PERM_BASELINE: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

#[cfg(feature = "count-perms")]
#[inline(always)]
pub fn keccak_perm_count() -> u64 {
    let raw = dsig_field::opcount::snapshot()[dsig_field::opcount::Op::Permutation12 as usize];
    raw.saturating_sub(PERM_BASELINE.load(core::sync::atomic::Ordering::Relaxed))
}

#[cfg(feature = "count-perms")]
#[inline(always)]
pub fn reset_keccak_perm_count() {
    let raw = dsig_field::opcount::snapshot()[dsig_field::opcount::Op::Permutation12 as usize];
    PERM_BASELINE.store(raw, core::sync::atomic::Ordering::Relaxed);
}

/// 12-round `Keccak-p[1600, 12]` permutation delegated directly to `dsig-field`.
#[inline]
pub fn keccak_p12(st: &mut State) {
    dsig_field::keccak::keccak_p(st, 12);
}

/// Byte-oriented 12-round Keccak sponge with rate 136 bytes.
#[derive(Clone)]
pub struct Sponge12 {
    pub state: State,
    pub pos: usize,
}

impl Default for Sponge12 {
    fn default() -> Self {
        Self::new()
    }
}

impl Sponge12 {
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
                for (lane, chunk) in self.state.iter_mut().zip(data[..RATE].chunks_exact(8)) {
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
            for k in 0..take {
                out[written + k] = (self.state[k / 8] >> (8 * (k % 8))) as u8;
            }
            written += take;
            if written < out.len() {
                keccak_p12(&mut self.state);
            }
        }
    }

    pub fn write_bytes(&self, out: &mut [u8; 201]) {
        for (i, &lane) in self.state.iter().enumerate() {
            out[8 * i..8 * i + 8].copy_from_slice(&lane.to_le_bytes());
        }
        out[200] = self.pos as u8;
    }

    pub fn to_bytes(&self) -> [u8; 201] {
        let mut out = [0u8; 201];
        self.write_bytes(&mut out);
        out
    }

    pub fn from_bytes(b: &[u8; 201]) -> Option<Self> {
        let pos = b[200] as usize;
        if pos >= RATE {
            return None;
        }
        let mut state = [0u64; 25];
        for (i, lane) in state.iter_mut().enumerate() {
            *lane = u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap());
        }
        Some(Self { state, pos })
    }
}

/// Streaming RFC 9861 `TurboSHAKE256` sponge supporting both absorb+digest, absorb+squeeze,
/// and absorb+`FieldStream` reader.
#[derive(Clone)]
pub struct TurboShake256 {
    st: State,
    buf: [u8; RATE],
    pos: usize,
    domain: u8,
    squeezing: bool,
}

/// Short alias matching `dark_pouw::xof::Ts`.
pub type Ts = TurboShake256;

impl TurboShake256 {
    #[inline]
    pub const fn new(domain: u8) -> Self {
        assert!(domain >= 0x01 && domain <= 0x7F);
        Self {
            st: [0u64; 25],
            buf: [0u8; RATE],
            pos: 0,
            domain,
            squeezing: false,
        }
    }

    #[inline]
    pub fn absorb(&mut self, mut data: &[u8]) -> &mut Self {
        debug_assert!(!self.squeezing);
        while !data.is_empty() {
            let take = (RATE - self.pos).min(data.len());
            self.buf[self.pos..self.pos + take].copy_from_slice(&data[..take]);
            self.pos += take;
            data = &data[take..];
            if self.pos == RATE {
                self.xor_block();
                keccak_p12(&mut self.st);
                self.pos = 0;
            }
        }
        self
    }

    #[inline]
    pub fn absorb_u32(&mut self, x: u32) -> &mut Self {
        self.absorb(&x.to_le_bytes())
    }

    #[inline]
    pub fn absorb_u64(&mut self, x: u64) -> &mut Self {
        self.absorb(&x.to_le_bytes())
    }

    #[inline]
    fn xor_block(&mut self) {
        for (lane, chunk) in self.st[..RATE / 8].iter_mut().zip(self.buf.chunks_exact(8)) {
            *lane ^= u64::from_le_bytes(chunk.try_into().unwrap());
        }
    }

    #[inline]
    fn finalize_state(&mut self) {
        for b in &mut self.buf[self.pos..] {
            *b = 0;
        }
        self.buf[self.pos] ^= self.domain;
        self.buf[RATE - 1] ^= 0x80;
        self.xor_block();
        keccak_p12(&mut self.st);
        for (k, chunk) in self.buf.chunks_exact_mut(8).enumerate() {
            chunk.copy_from_slice(&self.st[k].to_le_bytes());
        }
        self.pos = 0;
        self.squeezing = true;
    }

    #[inline]
    pub fn squeeze(&mut self, mut out: &mut [u8]) {
        if !self.squeezing {
            self.finalize_state();
        }
        while !out.is_empty() {
            if self.pos == RATE {
                keccak_p12(&mut self.st);
                for (k, chunk) in self.buf.chunks_exact_mut(8).enumerate() {
                    chunk.copy_from_slice(&self.st[k].to_le_bytes());
                }
                self.pos = 0;
            }
            let take = (RATE - self.pos).min(out.len());
            out[..take].copy_from_slice(&self.buf[self.pos..self.pos + take]);
            self.pos += take;
            out = &mut out[take..];
        }
    }

    #[inline]
    pub fn squeeze_u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.squeeze(&mut b);
        u64::from_le_bytes(b)
    }

    #[inline]
    pub fn digest32(mut self) -> Digest {
        let mut out = [0u8; 32];
        self.squeeze(&mut out);
        out
    }

    /// Alias for [`Self::digest32`] matching `dark_pouw::xof::Ts::digest`.
    #[inline]
    pub fn digest(self) -> Digest {
        self.digest32()
    }

    #[inline]
    pub fn reader(mut self) -> FieldStream {
        if !self.squeezing {
            self.finalize_state();
        }
        FieldStream {
            st: self.st,
            buf: self.buf,
            pos: self.pos,
        }
    }
}

/// Streaming XOF reader for rejection-sampled finite-field elements.
#[derive(Clone)]
pub struct FieldStream {
    st: State,
    buf: [u8; RATE],
    pos: usize,
}

impl FieldStream {
    #[inline]
    pub fn next_byte(&mut self) -> u8 {
        if self.pos == RATE {
            keccak_p12(&mut self.st);
            for (k, chunk) in self.buf.chunks_exact_mut(8).enumerate() {
                chunk.copy_from_slice(&self.st[k].to_le_bytes());
            }
            self.pos = 0;
        }
        let b = self.buf[self.pos];
        self.pos += 1;
        b
    }

    /// Exact rejection-sampled uniform element in `[0, p)` (`1 <= p <= 256`).
    #[inline]
    pub fn next_mod(&mut self, p: u32) -> u32 {
        assert!((1..=256).contains(&p), "byte sampling range must be in 1..=256");
        loop {
            let b = self.next_byte() as u32;
            if b < p {
                return b;
            }
        }
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        if self.pos + 8 <= RATE {
            let v = u64::from_le_bytes(self.buf[self.pos..self.pos + 8].try_into().unwrap());
            self.pos += 8;
            return v;
        }
        let mut b = [0u8; 8];
        for x in &mut b {
            *x = self.next_byte();
        }
        u64::from_le_bytes(b)
    }

    /// Bit-tight rejection-sampled uniform element in `[0, q)` (`q > 0`).
    #[inline]
    pub fn next_below(&mut self, q: u64) -> u64 {
        assert!(q > 0, "empty sampling range");
        let mask = q.checked_next_power_of_two().unwrap_or(0).wrapping_sub(1);
        loop {
            let x = self.next_u64() & mask;
            if x < q {
                return x;
            }
        }
    }
}

#[inline]
pub fn ticket_value(d: &Digest) -> u64 {
    u64::from_le_bytes(d[..8].try_into().unwrap())
}

#[inline]
pub fn node_hash(l: &Digest, r: &Digest) -> Digest {
    let mut h = TurboShake256::new(ds::NODE);
    h.absorb(l).absorb(r);
    h.digest32()
}

/// Verify a binary Merkle path with explicit leaf-count depth binding (`hfhss` semantics).
pub fn merkle_verify_exact(
    root: &Digest,
    leaf: Digest,
    mut idx: usize,
    path: &[Digest],
    leaves: usize,
) -> bool {
    if leaves == 0
        || idx >= leaves
        || path.len() != (usize::BITS - (leaves - 1).leading_zeros()) as usize
    {
        return false;
    }
    let mut acc = leaf;
    for sib in path {
        acc = if idx & 1 == 0 {
            node_hash(&acc, sib)
        } else {
            node_hash(sib, &acc)
        };
        idx >>= 1;
    }
    idx == 0 && &acc == root
}

/// Verify a binary Merkle path without a separate `leaves` count (checks `idx == 0` after folding).
pub fn merkle_verify(root: &Digest, leaf: Digest, mut idx: usize, path: &[Digest]) -> bool {
    let mut acc = leaf;
    for sib in path {
        acc = if idx & 1 == 0 {
            node_hash(&acc, sib)
        } else {
            node_hash(sib, &acc)
        };
        idx >>= 1;
    }
    idx == 0 && &acc == root
}

/// Domain-separated Fiat-Shamir transcript over TurboSHAKE256, matching `dsig-field::Transcript`
/// and `dreggference-wire::keccak::Transcript` byte-for-byte.
#[derive(Clone)]
pub struct Transcript {
    sponge: Sponge12,
    squeeze: [u8; RATE],
    squeezed: usize,
}

impl Transcript {
    pub const SERIALIZED_LEN: usize = 201 + RATE + 1; // 338 bytes

    pub fn new(domain: &[u8]) -> Self {
        let mut t = Self {
            sponge: Sponge12::new(),
            squeeze: [0; RATE],
            squeezed: RATE,
        };
        t.absorb(b"domain", domain);
        t
    }

    pub fn with_domain(protocol: &[u8], tag: &[u8]) -> Self {
        let mut t = Self::new(protocol);
        t.absorb(b"tag", tag);
        t
    }

    pub fn outer_lab(protocol: &[u8], crs_digest: &[u8; 32], lane: u64, rhs_digest: &[u8; 32]) -> Self {
        let mut t = Self::new(protocol);
        t.absorb(b"crs", crs_digest);
        t.absorb(b"lane", &lane.to_le_bytes());
        t.absorb(b"rhs", rhs_digest);
        t
    }

    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        self.squeezed = RATE;
        self.sponge.absorb(&(label.len() as u64).to_le_bytes());
        self.sponge.absorb(label);
        self.sponge.absorb(&(data.len() as u64).to_le_bytes());
        self.sponge.absorb(data);
    }

    pub fn absorb_ext(&mut self, label: &[u8], elems: &[Ext5]) {
        self.squeezed = RATE;
        self.sponge.absorb(&(label.len() as u64).to_le_bytes());
        self.sponge.absorb(label);
        self.sponge.absorb(&((elems.len() * EXT_BYTES) as u64).to_le_bytes());
        for e in elems {
            self.sponge.absorb(&e.to_bytes());
        }
    }

    fn refill(&mut self) {
        self.sponge.absorb(&[0x01]);
        self.sponge.clone().finalize_into(DOMAIN_TRANSCRIPT, &mut self.squeeze);
        self.squeezed = 0;
    }

    pub fn next_u64(&mut self) -> u64 {
        if self.squeezed + 8 > RATE {
            self.refill();
        }
        let v = u64::from_le_bytes(
            self.squeeze[self.squeezed..self.squeezed + 8]
                .try_into()
                .unwrap(),
        );
        self.squeezed += 8;
        v
    }

    pub fn challenge_fp(&mut self) -> Fp {
        let mask = (1u64 << 61) - 1;
        loop {
            let v = self.next_u64() & mask;
            if v < P61 {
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

    pub fn challenge_index(&mut self, bits: u32) -> usize {
        if bits == 0 {
            return 0;
        }
        let mask = (1u64 << bits) - 1;
        (self.next_u64() & mask) as usize
    }

    pub fn write_bytes(&self, out: &mut [u8; Self::SERIALIZED_LEN]) {
        let sp: &mut [u8; 201] = (&mut out[..201]).try_into().unwrap();
        self.sponge.write_bytes(sp);
        out[201..201 + RATE].copy_from_slice(&self.squeeze);
        out[201 + RATE] = self.squeezed as u8;
    }

    pub fn to_bytes(&self) -> [u8; Self::SERIALIZED_LEN] {
        let mut out = [0u8; Self::SERIALIZED_LEN];
        self.write_bytes(&mut out);
        out
    }

    pub fn from_bytes(b: &[u8; Self::SERIALIZED_LEN]) -> Option<Self> {
        let sp: &[u8; 201] = b[..201].try_into().unwrap();
        let sponge = Sponge12::from_bytes(sp)?;
        let squeezed = b[201 + RATE] as usize;
        if squeezed > RATE {
            return None;
        }
        let mut squeeze = [0u8; RATE];
        squeeze.copy_from_slice(&b[201..201 + RATE]);
        Some(Self {
            sponge,
            squeeze,
            squeezed,
        })
    }
}

/// Deterministic counter-mode XOF PRNG matching `dsig-field::rng::XofRng` bit-for-bit.
#[derive(Clone)]
pub struct XofRng {
    pub seed: [u8; 32],
    pub counter: u64,
    pub block: [u8; RATE],
    pub used: usize,
}

impl XofRng {
    pub const SERIALIZED_LEN: usize = 32 + 8 + RATE + 1; // 177 bytes

    pub const fn from_seed(seed: [u8; 32]) -> Self {
        Self {
            seed,
            counter: 0,
            block: [0; RATE],
            used: RATE,
        }
    }

    fn refill(&mut self) {
        let mut input = [0u8; 40];
        input[..32].copy_from_slice(&self.seed);
        input[32..].copy_from_slice(&self.counter.to_le_bytes());
        self.counter = self.counter.wrapping_add(1);
        turboshake256(&input, DOMAIN_RNG, &mut self.block);
        self.used = 0;
    }

    pub fn fill(&mut self, mut out: &mut [u8]) {
        while !out.is_empty() {
            if self.used == RATE {
                self.refill();
            }
            let take = (RATE - self.used).min(out.len());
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
        let mask = (1u64 << 61) - 1;
        loop {
            let v = self.next_u64() & mask;
            if v < P61 {
                return Fp::from_canonical(v).unwrap();
            }
        }
    }

    pub fn write_bytes(&self, out: &mut [u8; Self::SERIALIZED_LEN]) {
        out[..32].copy_from_slice(&self.seed);
        out[32..40].copy_from_slice(&self.counter.to_le_bytes());
        out[40..40 + RATE].copy_from_slice(&self.block);
        out[40 + RATE] = self.used as u8;
    }

    pub fn to_bytes(&self) -> [u8; Self::SERIALIZED_LEN] {
        let mut out = [0u8; Self::SERIALIZED_LEN];
        self.write_bytes(&mut out);
        out
    }

    pub fn from_bytes(b: &[u8; Self::SERIALIZED_LEN]) -> Option<Self> {
        let used = b[40 + RATE] as usize;
        if used > RATE {
            return None;
        }
        let mut seed = [0u8; 32];
        seed.copy_from_slice(&b[..32]);
        let counter = u64::from_le_bytes(b[32..40].try_into().unwrap());
        let mut block = [0u8; RATE];
        block.copy_from_slice(&b[40..40 + RATE]);
        Some(Self {
            seed,
            counter,
            block,
            used,
        })
    }
}
