//! `Keccak-p[1600, n_r]`, the Keccak-256 hash (24 rounds, Ethereum padding `0x01`) and
//! RFC 9861 TurboSHAKE256 (the last 12 rounds, capacity 512 bits, rate 136 bytes).
//!
//! The commitment digest is TurboSHAKE256 truncated to [`DIGEST_BYTES`] = 50 bytes (400 bits):
//! two children are 100 bytes, under the 136-byte rate, so an internal Merkle node costs one
//! 12-round permutation.

pub mod bitsliced;
pub mod pow;
pub mod simd;

use crate::ext5::Ext5;
use crate::fp::{Fp, P};

pub use simd::{
    KeccakBackend, hash_nodes32_batch, hash_nodes_batch, hash_salted_nodes_batch, keccak_p12_batch,
};

/// Lanes of the state, `A[x + 5y]`.
pub type State = [u64; 25];

/// Round constants of `Keccak-f[1600]`, round 0 first.
pub const RC: [u64; 24] = [
    0x0000000000000001,
    0x0000000000008082,
    0x800000000000808A,
    0x8000000080008000,
    0x000000000000808B,
    0x0000000080000001,
    0x8000000080008081,
    0x8000000000008009,
    0x000000000000008A,
    0x0000000000000088,
    0x0000000080008009,
    0x000000008000000A,
    0x000000008000808B,
    0x800000000000008B,
    0x8000000000008089,
    0x8000000000008003,
    0x8000000000008002,
    0x8000000000000080,
    0x000000000000800A,
    0x800000008000000A,
    0x8000000080008081,
    0x8000000000008080,
    0x0000000080000001,
    0x8000000080008008,
];

/// Last 12 round constants of `Keccak-f[1600]` (`Keccak-p[1600, 12]`).
pub const RC12: [u64; 12] = [
    RC[12], RC[13], RC[14], RC[15], RC[16], RC[17], RC[18], RC[19], RC[20], RC[21], RC[22], RC[23],
];

/// `RHO[x + 5y]`: the rotation of lane `(x, y)`.
pub const RHO: [u32; 25] = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14];

/// `PI_SRC[i]`: after `pi`, lane `i = x + 5y` holds the (rotated) lane `PI_SRC[i]`, i.e.
/// `B[x, y] = A[(x + 3y) mod 5, x]`.
pub const PI_SRC: [usize; 25] = {
    let mut t = [0; 25];
    let mut i = 0;
    while i < 25 {
        let (x, y) = (i % 5, i / 5);
        t[i] = (x + 3 * y) % 5 + 5 * x;
        i += 1;
    }
    t
};

/// One round of `Keccak-f[1600]` with round constant `rc`, unrolled with constant lane indices
/// and immediate rotations (zero loops, lookup tables, or `% 5` on constrained targets such as
/// Solana SBF and `wasm32`, and register-resident under LLVM SROA).
#[inline(always)]
pub const fn round(a: &mut State, rc: u64) {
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

#[inline(always)]
fn count_permutations(rounds: usize, n: u64) {
    crate::opcount::count(if rounds == 12 { crate::opcount::Op::Permutation12 } else { crate::opcount::Op::Permutation24 }, n);
}

/// `Keccak-p[1600, 12]`: the last 12 rounds of `Keccak-f[1600]` (TurboSHAKE128 / TurboSHAKE256).
#[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "wasm32")), inline(never))]
#[cfg_attr(any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "wasm32"), inline)]
pub fn keccak_p12(a: &mut State) {
    count_permutations(12, 1);
    for &rc in &RC12 {
        round(a, rc);
    }
}

/// `Keccak-p[1600, rounds]`: the LAST `rounds` rounds of `Keccak-f[1600]`.
#[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "wasm32")), inline(never))]
#[cfg_attr(any(target_arch = "x86_64", target_arch = "aarch64", target_arch = "wasm32"), inline)]
pub fn keccak_p(a: &mut State, rounds: usize) {
    count_permutations(rounds, 1);
    for &rc in &RC[24 - rounds..] {
        round(a, rc);
    }
}

/// `Keccak-f[1600]`.
#[inline]
pub fn keccak_f(a: &mut State) {
    keccak_p(a, 24);
}

/// Rate of Keccak-256 and TurboSHAKE256, in bytes.
pub const RATE: usize = 136;

/// Rate of TurboSHAKE128, in bytes (`1600 - 256 = 1344` bits).
pub const RATE_128: usize = 168;

/// A byte-oriented sponge over `Keccak-p[1600, rounds]` with rate [`RATE`].
#[derive(Clone)]
pub struct Sponge {
    state: State,
    pos: usize,
    rounds: usize,
}

impl Sponge {
    pub const fn new(rounds: usize) -> Self {
        Self { state: [0; 25], pos: 0, rounds }
    }

    #[inline(always)]
    fn xor_byte(&mut self, i: usize, b: u8) {
        self.state[i / 8] ^= (b as u64) << (8 * (i % 8));
    }

    #[inline(always)]
    fn permute(&mut self) {
        if self.rounds == 12 {
            keccak_p12(&mut self.state);
        } else {
            keccak_p(&mut self.state, self.rounds);
        }
    }

    pub fn absorb(&mut self, mut data: &[u8]) -> &mut Self {
        while !data.is_empty() {
            if self.pos == 0 && data.len() >= RATE {
                for (lane, chunk) in self.state.iter_mut().zip(data[..RATE].chunks_exact(8)) {
                    *lane ^= u64::from_le_bytes(chunk.try_into().unwrap());
                }
                self.permute();
                data = &data[RATE..];
                continue;
            }
            let take = (RATE - self.pos).min(data.len());
            let mut k = 0;
            while k < take {
                let at = self.pos + k;
                if (at & 7) == 0 && take - k >= 8 {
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
                self.permute();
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

    /// Pad with `domain` and the final `0x80` in-place, returning the pre-permutation state ready
    /// for [`keccak_p12_batch`].
    #[inline]
    pub fn into_padded_state(mut self, domain: u8) -> State {
        self.xor_byte(self.pos, domain);
        self.xor_byte(RATE - 1, 0x80);
        self.state
    }

    /// Current byte offset inside the rate block (`0..RATE`).
    #[inline(always)]
    pub const fn pos(&self) -> usize {
        self.pos
    }

    /// Pad with `domain` (`0x01` for Keccak, the TurboSHAKE domain byte otherwise) and the final
    /// `0x80`, permute, and squeeze `out.len()` bytes.
    pub fn finalize_into(mut self, domain: u8, out: &mut [u8]) {
        self.xor_byte(self.pos, domain);
        self.xor_byte(RATE - 1, 0x80);
        self.permute();
        let mut written = 0;
        while written < out.len() {
            let take = RATE.min(out.len() - written);
            for k in 0..take {
                out[written + k] = (self.state[k / 8] >> (8 * (k % 8))) as u8;
            }
            written += take;
            if written < out.len() {
                self.permute();
            }
        }
    }
}

/// Streaming zero-allocator RFC 9861 `TurboSHAKE256` sponge supporting incremental absorb,
/// incremental `squeeze`, one-shot 32-byte `digest32`, and rejection-sampled [`FieldStream`] reading.
#[derive(Clone)]
pub struct TurboShake256 {
    sponge: Sponge,
    domain: u8,
    squeezing: bool,
}

impl TurboShake256 {
    #[inline]
    pub const fn new(domain: u8) -> Self {
        assert!(domain >= 0x01 && domain <= 0x7F);
        Self { sponge: Sponge::new(12), domain, squeezing: false }
    }

    #[inline]
    pub fn absorb(&mut self, data: &[u8]) -> &mut Self {
        debug_assert!(!self.squeezing);
        self.sponge.absorb(data);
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
    fn finalize_state(&mut self) {
        self.sponge.xor_byte(self.sponge.pos, self.domain);
        self.sponge.xor_byte(RATE - 1, 0x80);
        keccak_p12(&mut self.sponge.state);
        self.sponge.pos = 0;
        self.squeezing = true;
    }

    #[inline]
    pub fn squeeze(&mut self, mut out: &mut [u8]) {
        if !self.squeezing {
            self.finalize_state();
        }
        while !out.is_empty() {
            if self.sponge.pos == RATE {
                keccak_p12(&mut self.sponge.state);
                self.sponge.pos = 0;
            }
            let take = (RATE - self.sponge.pos).min(out.len());
            let mut k = 0;
            while k < take {
                let at = self.sponge.pos + k;
                if (at & 7) == 0 && take - k >= 8 {
                    out[k..k + 8].copy_from_slice(&self.sponge.state[at / 8].to_le_bytes());
                    k += 8;
                } else {
                    out[k] = (self.sponge.state[at / 8] >> (8 * (at % 8))) as u8;
                    k += 1;
                }
            }
            self.sponge.pos += take;
            out = &mut out[take..];
        }
    }

    #[inline]
    pub fn squeeze_u64(&mut self) -> u64 {
        let mut b = [0u8; 8];
        self.squeeze(&mut b);
        u64::from_le_bytes(b)
    }

    /// Rejection-sampled uniform `Fp` element from 61-bit words.
    #[inline]
    pub fn squeeze_fp(&mut self) -> Fp {
        const MASK61: u64 = (1u64 << 61) - 1;
        loop {
            let v = self.squeeze_u64() & MASK61;
            if let Some(fp) = Fp::from_canonical(v) {
                return fp;
            }
        }
    }

    /// Rejection-sampled uniform `Ext5` element (five independent `Fp` limbs).
    #[inline]
    pub fn squeeze_ext5(&mut self) -> Ext5 {
        Ext5([
            self.squeeze_fp(),
            self.squeeze_fp(),
            self.squeeze_fp(),
            self.squeeze_fp(),
            self.squeeze_fp(),
        ])
    }

    #[inline]
    pub fn digest32(mut self) -> [u8; 32] {
        let mut out = [0u8; 32];
        self.squeeze(&mut out);
        out
    }

    /// Alias for [`Self::digest32`].
    #[inline]
    pub fn digest(self) -> [u8; 32] {
        self.digest32()
    }

    #[inline]
    pub fn reader(mut self) -> FieldStream {
        if !self.squeezing {
            self.finalize_state();
        }
        FieldStream { state: self.sponge.state, pos: self.sponge.pos }
    }
}

/// Streaming zero-allocator XOF reader over `Keccak-p[1600, 12]` (rate [`RATE`]) for
/// rejection-sampled finite-field elements.
#[derive(Clone)]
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
        if self.pos == RATE {
            keccak_p12(&mut self.state);
            self.pos = 0;
        }
        if (self.pos & 7) == 0 {
            let v = self.state[self.pos / 8];
            self.pos += 8;
            return v;
        }
        if self.pos + 8 <= RATE {
            let lane = self.pos / 8;
            let sh = 8 * (self.pos & 7);
            let v = (self.state[lane] >> sh) | (self.state[lane + 1] << (64 - sh));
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

    /// Rejection-sampled uniform `Fp` element.
    #[inline]
    pub fn next_fp(&mut self) -> Fp {
        Fp::from_canonical(self.next_below(P)).unwrap()
    }

    /// Rejection-sampled uniform `Ext5` element.
    #[inline]
    pub fn next_ext5(&mut self) -> Ext5 {
        Ext5([
            self.next_fp(),
            self.next_fp(),
            self.next_fp(),
            self.next_fp(),
            self.next_fp(),
        ])
    }
}

/// An incremental Keccak-256 hasher (the pre-standard padding used by Ethereum).
#[derive(Clone)]
pub struct Keccak256(Sponge);

impl Default for Keccak256 {
    fn default() -> Self {
        Self::new()
    }
}

impl Keccak256 {
    pub const fn new() -> Self {
        Self(Sponge::new(24))
    }

    pub fn update(&mut self, data: &[u8]) -> &mut Self {
        self.0.absorb(data);
        self
    }

    pub fn finalize(&self) -> [u8; 32] {
        let mut out = [0; 32];
        self.0.clone().finalize_into(0x01, &mut out);
        out
    }
}

/// `keccak256(data)`.
pub fn keccak256(data: &[u8]) -> [u8; 32] {
    Keccak256::new().update(data).finalize()
}

/// `TurboSHAKE128(data, domain, out.len())` (RFC 9861, rate 168), `domain` in `0x01..=0x7F`.
pub fn turboshake128(data: &[u8], domain: u8, out: &mut [u8]) {
    debug_assert!((0x01..=0x7F).contains(&domain));
    let mut state = [0u64; 25];
    let mut off = 0usize;
    while off + RATE_128 <= data.len() {
        for (lane, chunk) in state[..RATE_128 / 8].iter_mut().zip(data[off..off + RATE_128].chunks_exact(8)) {
            *lane ^= u64::from_le_bytes(chunk.try_into().unwrap());
        }
        keccak_p12(&mut state);
        off += RATE_128;
    }
    let rem = &data[off..];
    let mut k = 0;
    while k + 8 <= rem.len() {
        state[k / 8] ^= u64::from_le_bytes(rem[k..k + 8].try_into().unwrap());
        k += 8;
    }
    while k < rem.len() {
        state[k / 8] ^= (rem[k] as u64) << (8 * (k % 8));
        k += 1;
    }
    state[rem.len() / 8] ^= (domain as u64) << (8 * (rem.len() % 8));
    state[(RATE_128 - 1) / 8] ^= 0x80u64 << (8 * ((RATE_128 - 1) % 8));
    keccak_p12(&mut state);
    let mut written = 0usize;
    while written < out.len() {
        let take = RATE_128.min(out.len() - written);
        for i in 0..take {
            out[written + i] = (state[i / 8] >> (8 * (i % 8))) as u8;
        }
        written += take;
        if written < out.len() {
            keccak_p12(&mut state);
        }
    }
}

/// `TurboSHAKE256(data, domain, out.len())` (RFC 9861, rate 136), `domain` in `0x01..=0x7F`.
pub fn turboshake256(data: &[u8], domain: u8, out: &mut [u8]) {
    debug_assert!((0x01..=0x7F).contains(&domain));
    let mut s = Sponge::new(12);
    s.absorb(data);
    s.finalize_into(domain, out);
}

/// Permutations a padded absorb of `len` bytes costs (rate 136, at least one padding byte).
pub const fn permutations(len: usize) -> usize {
    len / RATE + 1
}

/// The 400-bit commitment digest.
pub const DIGEST_BYTES: usize = 50;
pub type Digest = [u8; DIGEST_BYTES];

/// The 256-bit tree-salted, index-tweaked commitment digest (WHIR salted Merkle trees).
pub const DIGEST32_BYTES: usize = 32;
pub type Digest32 = [u8; DIGEST32_BYTES];

/// Every TurboSHAKE domain byte used in the workspace. Each purpose owns exactly one byte
/// (RFC 9861 allows `0x01..=0x7F`); a new purpose adds a constant here and to [`DOMAINS`].
pub const DOMAIN_LEAF: u8 = 0x1A;
pub const DOMAIN_NODE: u8 = 0x1B;
pub const DOMAIN_TRANSCRIPT: u8 = 0x1C;
/// The seeded randomness stream of [`crate::rng`].
pub const DOMAIN_RNG: u8 = 0x1D;
/// The pin of a canonical PIOP descriptor.
pub const DOMAIN_DESCRIPTOR_PIN: u8 = 0x1E;
/// The binding digest of the ideal column oracle.
pub const DOMAIN_IDEAL_ORACLE: u8 = 0x1F;
/// The pairwise correlated-randomness streams of threshold signing.
pub const DOMAIN_MPC_STREAM: u8 = 0x20;
/// The pin of a deterministic CBOR (RFC 8949 §4.2) PIOP descriptor.
pub const DOMAIN_DESCRIPTOR_DCBOR_PIN: u8 = 0x21;
/// The digest of a binary gate table that a transcript binds (`dsig-slab::circuit`).
pub const DOMAIN_GATE_TABLE: u8 = 0x22;
/// Tree-salted, index-tweaked 32-byte Merkle leaf (`TurboSHAKE256(tree_salt || leaf_idx || data)`).
pub const DOMAIN_SALTED_LEAF: u8 = 0x23;
/// Tree-salted, index-tweaked 32-byte Merkle internal node (`TurboSHAKE256(tree_salt || node_idx || L || R)`).
pub const DOMAIN_SALTED_NODE: u8 = 0x24;
/// Reserved domain of the retired compiled descriptor image format.
pub const DOMAIN_DESCRIPTOR_IR_CACHE: u8 = 0x25;
/// Digest of a committed optimistic condenser transition.
pub const DOMAIN_CONDENSER_RECEIPT: u8 = 0x26;
/// Deterministic seeded one-hot garbled-table labels and canary commitments.
pub const DOMAIN_SEEDED_GARBLE: u8 = 0x27;
/// Sorted-Gap Nullifier Tree state digest (`TurboSHAKE256("NFT_STATE_V1" || merkle_root_50 || next_free_idx_le8)`).
pub const DOMAIN_NFT_STATE: u8 = 0x28;
/// One absorb of a conservation-receipt chain: `TurboSHAKE256(root_32 || receipt_88 || net_8)`.
/// (`0x29..=0x2B` are taken by domains declared outside this registry.)
pub const DOMAIN_RECEIPT_CHAIN: u8 = 0x2C;
/// The registry, for the distinctness test.
pub const DOMAINS: [u8; 16] = [
    DOMAIN_LEAF,
    DOMAIN_NODE,
    DOMAIN_TRANSCRIPT,
    DOMAIN_RNG,
    DOMAIN_DESCRIPTOR_PIN,
    DOMAIN_IDEAL_ORACLE,
    DOMAIN_MPC_STREAM,
    DOMAIN_DESCRIPTOR_DCBOR_PIN,
    DOMAIN_GATE_TABLE,
    DOMAIN_SALTED_LEAF,
    DOMAIN_SALTED_NODE,
    DOMAIN_DESCRIPTOR_IR_CACHE,
    DOMAIN_CONDENSER_RECEIPT,
    DOMAIN_SEEDED_GARBLE,
    DOMAIN_NFT_STATE,
    DOMAIN_RECEIPT_CHAIN,
];

/// A Merkle leaf: `TurboSHAKE256(data, DOMAIN_LEAF, 50)`.
pub fn hash_leaf(data: &[u8]) -> Digest {
    let mut out = [0; DIGEST_BYTES];
    turboshake256(data, DOMAIN_LEAF, &mut out);
    out
}

/// An internal Merkle node: one 12-round permutation on `left | right` (100 of 136 bytes).
#[inline]
pub fn hash_node(left: &Digest, right: &Digest) -> Digest {
    let mut state = [0u64; 25];
    let mut block = [0u8; RATE];
    block[..DIGEST_BYTES].copy_from_slice(left);
    block[DIGEST_BYTES..2 * DIGEST_BYTES].copy_from_slice(right);
    block[2 * DIGEST_BYTES] = DOMAIN_NODE;
    block[RATE - 1] |= 0x80;
    for (lane, chunk) in state.iter_mut().zip(block.chunks_exact(8)) {
        *lane = u64::from_le_bytes(chunk.try_into().unwrap());
    }
    keccak_p(&mut state, 12);
    squeeze_digest(&state)
}

/// A tree-salted, index-tweaked 32-byte internal Merkle node:
/// `TurboSHAKE256(tree_salt || node_idx_le || left || right, DOMAIN_SALTED_NODE, 32)`.
/// Input is `32 + 8 + 32 + 32 = 104` bytes (< 136-byte rate), costing one 12-round permutation.
#[inline]
pub fn hash_salted_node(tree_salt: &[u8; 32], node_idx: u64, left: &Digest32, right: &Digest32) -> Digest32 {
    let mut s = [0u64; 25];
    for i in 0..4 {
        s[i] = u64::from_le_bytes(tree_salt[8 * i..8 * i + 8].try_into().unwrap());
    }
    s[4] = node_idx;
    for i in 0..4 {
        s[5 + i] = u64::from_le_bytes(left[8 * i..8 * i + 8].try_into().unwrap());
    }
    for i in 0..4 {
        s[9 + i] = u64::from_le_bytes(right[8 * i..8 * i + 8].try_into().unwrap());
    }
    s[13] = DOMAIN_SALTED_NODE as u64;
    s[16] = 0x8000_0000_0000_0000;
    keccak_p(&mut s, 12);
    let mut out = [0u8; DIGEST32_BYTES];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&s[i].to_le_bytes());
    }
    out
}

fn squeeze_digest(state: &State) -> Digest {
    let mut out = [0u8; DIGEST_BYTES];
    for (k, o) in out.iter_mut().enumerate() {
        *o = (state[k / 8] >> (8 * (k % 8))) as u8;
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn domain_bytes_are_distinct_and_valid() {
        for (i, a) in DOMAINS.iter().enumerate() {
            assert!((0x01..=0x7F).contains(a));
            assert!(DOMAINS[i + 1..].iter().all(|b| b != a), "domain byte {a:#04x} is reused");
        }
    }

    fn hex(s: &str) -> Vec<u8> {
        let s: String = s.chars().filter(|c| c.is_ascii_hexdigit()).collect();
        (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
    }

    fn ptn(n: usize) -> Vec<u8> {
        (0..n).map(|i| (i % 251) as u8).collect()
    }

    fn ts(m: &[u8], d: u8, len: usize) -> Vec<u8> {
        let mut out = vec![0; len];
        turboshake256(m, d, &mut out);
        out
    }

    #[test]
    fn keccak256_known_answers() {
        assert_eq!(
            keccak256(b"").to_vec(),
            hex("c5d2460186f7233c927e7db2dcc703c0e500b653ca82273b7bfad8045d85a470")
        );
        assert_eq!(
            keccak256(b"abc").to_vec(),
            hex("4e03657aea45a94fc7d47ba826c8d667c0d1e6e33a64a036ec44f58fa12d6c45")
        );
        // Multi-block absorb, incremental and one-shot agree.
        let long = ptn(1000);
        let mut h = Keccak256::new();
        for chunk in long.chunks(37) {
            h.update(chunk);
        }
        assert_eq!(h.finalize(), keccak256(&long));
    }

    #[test]
    fn turboshake256_rfc9861_vectors() {
        assert_eq!(
            ts(&[], 0x1F, 64),
            hex("367A329DAFEA871C7802EC67F905AE13C57695DC2C6663C61035F59A18F8E7DB11EDC0E12E91EA60EB6B32DF06DD7F002FBAFABB6E13EC1CC20D995547600DB0")
        );
        let long = ts(&[], 0x1F, 10032);
        assert_eq!(long[10000..].to_vec(), hex("ABEFA11630C66126924974268 5EC082F207265DCCF2F43534E9C61BA0C9D1D75"));
        assert_eq!(
            ts(&ptn(1), 0x1F, 64),
            hex("3E1712F928F8EAF1054632B2AA0A246ED8B0C378728F60BC970410155C28820E90CC90D8A3006AA2372C5C5EA176B0682BF22BAE7467AC94F74D43D39B0482E2")
        );
        assert_eq!(
            ts(&ptn(17), 0x1F, 64),
            hex("B3BAB0300E6A191FBE6137939835923578794EA54843F5011090FA2F3780A9E5CB22C59D78B40A0FBFF9E672C0FBE0970BD2C845091C6044D687054DA5D8E9C7")
        );
        assert_eq!(
            ts(&ptn(17 * 17), 0x1F, 64),
            hex("66B810DB8E90780424C0847372FDC95710882FDE31C6DF75BEB9D4CD9305CFCAE35E7B83E8B7E6EB4B78605880116316FE2C078A09B94AD7B8213C0A738B65C0")
        );
        assert_eq!(
            ts(&ptn(17 * 17 * 17), 0x1F, 64),
            hex("C74EBC919A5B3B0DD1228185BA02D29EF442D69D3D4276A93EFE0BF9A16A7DC0CD4EABADAB8CD7A5EDD96695F5D360ABE09E2C6511A3EC397DA3B76B9E1674FB")
        );
        assert_eq!(
            ts(&[0xFF; 3], 0x01, 64),
            hex("D21C6FBBF587FA2282F29AEA620175FB0257413AF78A0B1B2A87419CE031D933AE7A4D383327A8A17641A34F8A1D1003AD7DA6B72DBA84BB62FEF28F62F12424")
        );
        assert_eq!(
            ts(&[0xFF], 0x06, 64),
            hex("738D7B4E37D18B7F22AD1B5313E357E3DD7D07056A26A303C433FA3533455280F4F5A7D4F700EFB437FE6D281405E07BE32A0A972E22E63ADC1B090DAEFE004B")
        );
    }

    #[test]
    fn node_hash_is_turboshake_of_children() {
        let (l, r) = ([7u8; 50], [9u8; 50]);
        let mut cat = [0u8; 100];
        cat[..50].copy_from_slice(&l);
        cat[50..].copy_from_slice(&r);
        let mut expect = [0u8; 50];
        turboshake256(&cat, DOMAIN_NODE, &mut expect);
        assert_eq!(hash_node(&l, &r), expect);
    }
}
