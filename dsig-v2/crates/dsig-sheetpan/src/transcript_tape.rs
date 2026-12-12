//! Exact static-schedule [`BinTranscript`] permutation recorder and polynomial byte-stream
//! fingerprint verifier (`H_zeta` / `Psi_zeta`) for recursive `SpineStep` verification.
//!
//! `dsig_field::Transcript` (`BinTranscript`) is a TurboSHAKE256 duplex sponge (rate 136 bytes,
//! capacity 64 bytes, 12-round `Keccak-p[1600]`):
//! - `absorb(label, data)` appends `le64(label.len()) || label || le64(data.len()) || data` to
//!   a single continuous absorb byte stream `S`, permuting every 136 bytes (`absorb` perm `a`),
//!   and invalidates the squeeze buffer (`used = 136`).
//! - `refill()` clones the current sponge state `(S_base, pos = O_k % 136)`, pads with
//!   `DOMAIN_TRANSCRIPT = 0x1C` at `pos` and `0x80` at byte 135, permutes (`squeeze` perm `k`),
//!   and then absorbs `b"squeeze" || Output[sqz_k][0..136]` (143 bytes) into the unmodified sponge!
//!
//! Because every refill absorbs `143 > 136` bytes, no two refills ever fall in the same 136-byte
//! absorb block (`a_{k+1} >= a_k + 1`). Separating `S_KECCAK` into contiguous `T_abs` absorb perms
//! (`0 .. T_abs`) and `T_refill` squeeze perms (`T_abs .. T_abs + T_refill`), the ENTIRE duplex
//! sponge — including arbitrary unaligned byte offsets `P_k in 0..136`, capacity chaining, padding
//! bytes, and squeeze feedback — reduces with error `<= 344 / 2^320` to TWO polynomial identities
//! over `GF(2^320)` at random challenges `(zeta, eta)`:
//!
//! 1. **Global Absorb Stream (`H_zeta`)**:
//!    ```text
//!    sum_{a=0}^{T_abs-1} zeta^{136 a} H_zeta(M[a])
//!      ^ zeta^{136 T_abs} H_zeta(tail_block)
//!      ^ sum_{k=0}^{T_refill-1} zeta^{O_k + 7} H_zeta(Output[T_abs + k][0..17])
//!      ^ sum_{wit} zeta^{off} H_zeta(wit)
//!      == H_zeta(const_bytes)
//!    ```
//!    where `M[0] = Input[0][0..17]` and `M[a] = Input[a][0..17] ^ Output[a - 1][0..17]` (`a >= 1`).
//!
//! 2. **Per-Refill Squeeze-Clone & Feedback (`Psi_zeta`, batched by `eta^k`)**:
//!    ```text
//!    sum_{k=0}^{T_refill-1} eta^k * (
//!      Psi_zeta(Input[T_abs + k])
//!      ^ Psi_zeta(Input[a_k])
//!      ^ zeta^{136} H_zeta(H_k[0..144])
//!      ^ zeta^{P_k + 7} H_zeta(Output[T_abs + k][0..17])
//!    ) == sum_{k=0}^{T_refill-1} eta^k * (
//!      0x1C * zeta^{P_k} ^ 0x80 * zeta^{135} ^ zeta^{P_k} * H_zeta(b"squeeze")
//!    )
//!    ```
//!    where `Psi_zeta(S) = H_zeta(S[0..17]) ^ zeta^{280} H_zeta(S[17..25])`, whose degrees
//!    `[0..P_k)`, `[P_k..136)`, `[136..280)`, `[280..344)` are completely disjoint!

use std::collections::BTreeMap;

use dsig_binfield::poly::{eq_at_index, eq_table};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::keccak::{DOMAIN_TRANSCRIPT, RATE, State, keccak_p};
use dsig_slab::binext_mul::{SLOT_BIT_VARS, tilde_beta_frob};
use dsig_binfield::wire::{Reader, Writer};
use dsig_slab::{Layout, SegId};

use crate::structured::{
    RowBinExtRegion, expand_binext_frob_weights, expand_gf64_frob_weights, tilde_beta_gf64,
};

/// Byte length of `H_k` (`18` `u64` words = `144` bytes, covering the max `P_k + 7 <= 142` tail bytes).
pub const HK_WORDS: usize = 18;
pub const HK_BYTES: usize = HK_WORDS * 8;
/// Rate in 64-bit words (`136 / 8 = 17`).
pub const RATE_WORDS: usize = 17;
/// Capacity in 64-bit words (`64 / 8 = 8`, words `17..25`).
pub const CAP_WORDS: usize = 8;

/// Evaluate `H_zeta(bytes) = sum_{j=0}^{bytes.len()-1} GF2_64(bytes[j]) * zeta^j` in `GF(2^320)`.
pub fn hash_bytes_zeta(bytes: &[u8], zeta: BinExt) -> BinExt {
    let mut acc = BinExt::ZERO;
    for &b in bytes.iter().rev() {
        acc = (acc * zeta) ^ BinExt::from_gf64(GF2_64(b as u64));
    }
    acc
}

/// Evaluate `H_zeta` on `words` (`words.len() * 8` little-endian bytes, truncated to `byte_len`).
pub fn hash_words_zeta(words: &[u64], byte_len: usize, zeta: BinExt) -> BinExt {
    let mut bytes = Vec::with_capacity(byte_len);
    for &w in words {
        if bytes.len() >= byte_len {
            break;
        }
        let le = w.to_le_bytes();
        let take = (byte_len - bytes.len()).min(8);
        bytes.extend_from_slice(&le[..take]);
    }
    hash_bytes_zeta(&bytes, zeta)
}

/// Evaluate `Psi_zeta(state) = H_zeta(state[0..17]) ^ zeta^280 * H_zeta(state[17..25])`.
pub fn psi_state_zeta(state: &State, zeta: BinExt, zeta_280: BinExt) -> BinExt {
    let rate = hash_words_zeta(&state[..RATE_WORDS], RATE, zeta);
    let cap = hash_words_zeta(&state[RATE_WORDS..25], CAP_WORDS * 8, zeta);
    rate ^ (zeta_280 * cap)
}

/// Compute `base^exp` in `BinExt` via square-and-multiply.
pub fn pow_ext(mut base: BinExt, mut exp: u64) -> BinExt {
    let mut acc = BinExt::ONE;
    while exp > 0 {
        if (exp & 1) == 1 {
            acc *= base;
        }
        base = base.square();
        exp >>= 1;
    }
    acc
}

/// Exact division-free geometric sum `sum_{t=0..count-1} r^t` in `BinExt`.
pub fn geom_sum_ext(r: BinExt, count: usize) -> BinExt {
    match count {
        0 => BinExt::ZERO,
        1 => BinExt::ONE,
        _ if count.is_multiple_of(2) => {
            let half = count / 2;
            geom_sum_ext(r, half) * (BinExt::ONE ^ pow_ext(r, half as u64))
        }
        _ => BinExt::ONE ^ (r * geom_sum_ext(r, count - 1)),
    }
}

/// Closed-form `O(6)` bit-within-word weight for `H_zeta` on a full 8-byte `u64` word:
/// `sum_{b=0..7} sum_{j=0..7} X^j * zeta^b * eq(rho_6, 8*b + j)`.
pub fn h_zeta_full_word_bit_weight(zeta: BinExt, rho_6: &[BinExt]) -> BinExt {
    assert_eq!(rho_6.len(), 6);
    let x1 = GF2_64(2);
    let x2 = x1.square();
    let x4 = x2.square();
    let lo3 = ((BinExt::ONE ^ rho_6[0]) ^ rho_6[0].mul_gf64(x1))
        * ((BinExt::ONE ^ rho_6[1]) ^ rho_6[1].mul_gf64(x2))
        * ((BinExt::ONE ^ rho_6[2]) ^ rho_6[2].mul_gf64(x4));
    let z2 = zeta.square();
    let z4 = z2.square();
    let hi3 = ((BinExt::ONE ^ rho_6[3]) ^ (rho_6[3] * zeta))
        * ((BinExt::ONE ^ rho_6[4]) ^ (rho_6[4] * z2))
        * ((BinExt::ONE ^ rho_6[5]) ^ (rho_6[5] * z4));
    lo3 * hi3
}

/// Exact bit-within-word weight for `H_zeta` on a partial `n_bytes in 1..=8`-byte word:
/// `sum_{b=0..n_bytes-1} sum_{j=0..7} X^j * zeta^b * eq(rho_6, 8*b + j)`.
pub fn h_zeta_partial_word_bit_weight(zeta: BinExt, rho_6: &[BinExt], n_bytes: usize) -> BinExt {
    assert!((1..=8).contains(&n_bytes));
    if n_bytes == 8 {
        return h_zeta_full_word_bit_weight(zeta, rho_6);
    }
    let x1 = GF2_64(2);
    let x2 = x1.square();
    let x4 = x2.square();
    let lo3 = ((BinExt::ONE ^ rho_6[0]) ^ rho_6[0].mul_gf64(x1))
        * ((BinExt::ONE ^ rho_6[1]) ^ rho_6[1].mul_gf64(x2))
        * ((BinExt::ONE ^ rho_6[2]) ^ rho_6[2].mul_gf64(x4));
    let eq_hi3 = eq_table(&rho_6[3..6]);
    let mut hi_sum = BinExt::ZERO;
    let mut zp = BinExt::ONE;
    for b in 0..n_bytes {
        hi_sum ^= zp * eq_hi3[b];
        zp *= zeta;
    }
    lo3 * hi_sum
}

/// Expand `coeff * H_zeta` bit weights for `n_bytes` (`1..=8`) into `dst[0..64]`.
pub fn expand_h_zeta_word_weights(dst: &mut [BinExt], coeff: BinExt, zeta: BinExt, n_bytes: usize) {
    if coeff == BinExt::ZERO {
        return;
    }
    let mut zp = coeff;
    for b in 0..n_bytes {
        let base = b << 3;
        let mut x = GF2_64::ONE;
        for j in 0..8 {
            dst[base | j] ^= zp.mul_gf64(x);
            x = x * GF2_64(2);
        }
        zp *= zeta;
    }
}

/// Closed-form `O(L)` geometric-series multilinear weight:
/// `sum_{t = 0 .. count - 1} r^t * eq(rho, base + t)` for `base + count <= 2^L`.
pub fn geom_range_weight(r: BinExt, rho: &[BinExt], base: usize, count: usize) -> BinExt {
    let l = rho.len();
    if count == 0 {
        return BinExt::ZERO;
    }
    let lim = 1usize << l;
    assert!(base.checked_add(count).is_some_and(|e| e <= lim));
    if l == 0 {
        return BinExt::ONE;
    }
    // Fast path: full power-of-two cube starting at 0.
    if base == 0 && count == lim {
        let mut acc = BinExt::ONE;
        let mut rp = r;
        for &ru in rho {
            acc *= (BinExt::ONE ^ ru) ^ (ru * rp);
            rp = rp.square();
        }
        return acc;
    }
    // Decompose `[base, base + count)` into at most `2 * L` aligned dyadic intervals `[lo, lo + 2^k)`!
    let mut cur = base;
    let end = base + count;
    let mut r_pow = BinExt::ONE;
    // Precompute `r^{2^u}` for `u = 0..l` and prefix products `prod_{u < k} ((1 ^ rho[u]) ^ rho[u] * r^{2^u})`.
    let mut r2 = Vec::with_capacity(l + 1);
    let mut rp = r;
    for _ in 0..=l {
        r2.push(rp);
        rp = rp.square();
    }
    let mut prod_lo = Vec::with_capacity(l + 1);
    prod_lo.push(BinExt::ONE);
    for u in 0..l {
        let prev = prod_lo[u];
        prod_lo.push(prev * ((BinExt::ONE ^ rho[u]) ^ (rho[u] * r2[u])));
    }

    let mut acc = BinExt::ZERO;
    while cur < end {
        let rem = end - cur;
        let max_tz = if cur == 0 { l } else { cur.trailing_zeros() as usize };
        let max_rem = (usize::BITS as usize - 1) - rem.leading_zeros() as usize;
        let k = max_tz.min(max_rem);
        let hi_eq = eq_at_index(&rho[k..], cur >> k);
        acc ^= r_pow * hi_eq * prod_lo[k];
        cur += 1usize << k;
        r_pow *= r2[k];
    }
    acc
}

/// Static description of one contiguous witness slice absorbed into the transcript.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessSpan {
    /// Starting byte offset in the continuous absorb stream `S`.
    pub stream_byte_offset: usize,
    /// Segment containing the witness words.
    pub seg: SegId,
    /// Starting word index inside `seg`.
    pub base_word: usize,
    /// Word stride between consecutive lanes (`0` if `count == 1`).
    pub stride_words: usize,
    /// Number of lanes (`>= 1`).
    pub count: usize,
    /// Byte stride in the absorb stream between consecutive lanes (`0` if `count == 1`).
    pub stream_byte_stride: usize,
    /// Exact byte length absorbed per lane (if `<= 8 * words`, last word uses `byte_len % 8` bytes).
    /// For packed 512-bit `BinExt` slots (`elem_slots > 0`), each element uses its first 5 words (`40` bytes)
    /// at slot stride `8` words!
    pub elem_kind: WitnessElemKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessElemKind {
    /// Contiguous raw words covering `byte_len` little-endian bytes (`(byte_len + 7) / 8` words).
    RawBytes { byte_len: usize },
    /// `num_exts` consecutive 512-bit `BinExt` slots (each 8 words, reading words `0..5` = 40 bytes).
    BinExtSlots { num_exts: usize },
}

impl WitnessSpan {
    pub fn bytes_per_lane(&self) -> usize {
        match self.elem_kind {
            WitnessElemKind::RawBytes { byte_len } => byte_len,
            WitnessElemKind::BinExtSlots { num_exts } => num_exts * 40,
        }
    }

    /// Accumulate this span's `H_zeta` bit weights into `w_table` (`1 << layout.bit_vars()`).
    pub fn accumulate_weights(&self, layout: &Layout, scale: BinExt, zeta: BinExt, w_table: &mut [BinExt]) {
        if scale == BinExt::ZERO || self.count == 0 {
            return;
        }
        let seg_start = layout.word_range(self.seg).start;
        let z_off0 = scale * pow_ext(zeta, self.stream_byte_offset as u64);
        let z_step = if self.count > 1 { pow_ext(zeta, self.stream_byte_stride as u64) } else { BinExt::ONE };
        let z8 = pow_ext(zeta, 8);
        let mut z_lane = z_off0;
        for l in 0..self.count {
            let lane_w = seg_start + self.base_word + l * self.stride_words;
            match self.elem_kind {
                WitnessElemKind::RawBytes { byte_len } => {
                    let mut rem = byte_len;
                    let mut w_off = 0usize;
                    let mut zw = z_lane;
                    while rem > 0 {
                        let take = rem.min(8);
                        let bit_base = (lane_w + w_off) << 6;
                        expand_h_zeta_word_weights(&mut w_table[bit_base..bit_base + 64], zw, zeta, take);
                        rem -= take;
                        w_off += 1;
                        zw *= z8;
                    }
                }
                WitnessElemKind::BinExtSlots { num_exts } => {
                    let mut zw = z_lane;
                    for e in 0..num_exts {
                        for limb in 0..5 {
                            let bit_base = (lane_w + e * 8 + limb) << 6;
                            expand_h_zeta_word_weights(&mut w_table[bit_base..bit_base + 64], zw, zeta, 8);
                            zw *= z8;
                        }
                    }
                }
            }
            z_lane *= z_step;
        }
    }

    /// Analytical `O(log count + words_per_lane)` evaluation of this span's multilinear weight at `rho`.
    pub fn eval_weight(&self, layout: &Layout, scale: BinExt, zeta: BinExt, rho: &[BinExt]) -> BinExt {
        if scale == BinExt::ZERO || self.count == 0 {
            return BinExt::ZERO;
        }
        let rho_lo = &rho[..6];
        let rho_hi = &rho[6..];
        let seg_start = layout.word_range(self.seg).start;
        let z_off0 = scale * pow_ext(zeta, self.stream_byte_offset as u64);
        let z_step = if self.count > 1 { pow_ext(zeta, self.stream_byte_stride as u64) } else { BinExt::ONE };
        let z8 = pow_ext(zeta, 8);
        let full_w_bit = h_zeta_full_word_bit_weight(zeta, rho_lo);

        let lane_sum = |word_off: usize| -> BinExt {
            let base_g = seg_start + self.base_word + word_off;
            if self.count == 1 {
                eq_at_index(rho_hi, base_g)
            } else {
                debug_assert!(self.stride_words.is_power_of_two(), "witness span stride must be power of two");
                let sl = self.stride_words.trailing_zeros() as usize;
                let low_mask = (1usize << sl) - 1;
                let low_eq = eq_at_index(&rho_hi[..sl], base_g & low_mask);
                low_eq * geom_range_weight(z_step, &rho_hi[sl..], base_g >> sl, self.count)
            }
        };

        let mut acc = BinExt::ZERO;
        match self.elem_kind {
            WitnessElemKind::RawBytes { byte_len } => {
                let mut rem = byte_len;
                let mut w_off = 0usize;
                let mut zw = z_off0;
                while rem > 0 {
                    let take = rem.min(8);
                    let bw = if take == 8 { full_w_bit } else { h_zeta_partial_word_bit_weight(zeta, rho_lo, take) };
                    acc ^= (zw * bw) * lane_sum(w_off);
                    rem -= take;
                    w_off += 1;
                    zw *= z8;
                }
            }
            WitnessElemKind::BinExtSlots { num_exts } => {
                let mut zw = z_off0;
                for e in 0..num_exts {
                    for limb in 0..5 {
                        acc ^= (zw * full_w_bit) * lane_sum(e * 8 + limb);
                        zw *= z8;
                    }
                }
            }
        }
        acc
    }
}

/// Static metadata for one `Transcript::refill()` squeeze permutation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefillMeta {
    /// Byte offset `O_k` in the continuous absorb stream `S` where refill `k` fires.
    pub offset_bytes: usize,
    /// Absorb block index `a_k = O_k / 136` currently being filled when refill `k` fires.
    pub a_k: usize,
    /// Byte offset `P_k = O_k % 136` inside block `a_k` (`0..136`).
    pub p_k: usize,
}

/// Recorded permutation trace & witness values from executing a `BinTranscript`.
#[derive(Clone, Debug)]
pub struct RecordedTranscript {
    /// `T_abs` full-block absorb permutation inputs (`S_KECCAK[0..T_abs]`).
    pub absorb_inputs: Vec<State>,
    /// `T_abs` full-block absorb permutation outputs.
    pub absorb_outputs: Vec<State>,
    /// `T_refill` squeeze-clone permutation inputs (`S_KECCAK[T_abs..T_abs + T_refill]`).
    pub squeeze_inputs: Vec<State>,
    /// `T_refill` squeeze-clone permutation outputs.
    pub squeeze_outputs: Vec<State>,
    /// Exact `(O_k, a_k, P_k)` metadata for every refill `k = 0..T_refill`.
    pub refills: Vec<RefillMeta>,
    /// Exact count of 64-bit words squeezed (`1..=17`) from each refill `k = 0..T_refill`.
    pub refill_used_words: Vec<usize>,
    /// Exact `H_k` (`18` `u64` words = 144 bytes) tail feedback bytes for every refill `k = 0..T_refill`.
    pub hk_words: Vec<[u64; HK_WORDS]>,
    /// Leftover unpermuted bytes at the very end of the stream (`0..136` bytes, zero-padded to 17 words).
    pub tail_block: [u64; RATE_WORDS],
    /// Exact count of leftover tail bytes (`total_bytes - 136 * T_abs`).
    pub tail_len: usize,
    /// Total bytes appended to the unbroken absorb stream `S`.
    pub total_stream_bytes: usize,
    /// All constant byte runs `(stream_byte_offset, bytes)` (labels, lengths, fixed data, `b"squeeze"`).
    pub const_runs: Vec<(usize, Vec<u8>)>,
    /// All witness spans recorded during execution.
    pub witness_spans: Vec<WitnessSpan>,
}

/// Deterministic recorder mirroring `dsig_field::Transcript` (`BinTranscript`) byte-for-byte.
pub struct TranscriptRecorder {
    state: State,
    pos: usize,
    buffer: [u8; RATE],
    used: usize,
    total_stream_bytes: usize,
    absorb_inputs: Vec<State>,
    absorb_outputs: Vec<State>,
    squeeze_inputs: Vec<State>,
    squeeze_outputs: Vec<State>,
    refills: Vec<RefillMeta>,
    refill_used_words: Vec<usize>,
    total_squeezed_words: usize,
    hk_words: Vec<[u64; HK_WORDS]>,
    const_runs: Vec<(usize, Vec<u8>)>,
    witness_spans: Vec<WitnessSpan>,
    /// Unabsorbed bytes currently XORed into `state` since last perm (`0..pos`).
    partial_bytes: [u8; RATE],
}

/// One contiguous piece of a framed [`TranscriptRecorder::absorb_framed_parts`] call.
pub enum FramedPart<'a> {
    /// Constant public bytes (added to `const_runs`).
    Const(&'a [u8]),
    /// Raw witness words at `(seg, base_word)` covering `data.len()` bytes.
    WitRaw { seg: SegId, base_word: usize, data: &'a [u8] },
    /// Consecutive 512-bit `BinExt` witness slots at `(seg, base_word)` covering `values.len() * 40` bytes.
    WitExts { seg: SegId, base_word: usize, values: &'a [BinExt] },
}

/// Regular-stride arithmetic progression of refill byte offsets coalesced from `refills`:
/// `refills[k_start + t].offset_bytes == offset_0 + t * byte_stride` for `t in 0..count`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RefillStrideRun {
    pub k_start: usize,
    pub count: usize,
    pub offset_0: usize,
    pub byte_stride: usize,
}

impl TranscriptRecorder {
    /// Mirror `BinTranscript::new(protocol)` (`Transcript::with_domain(b"dsig-v2/bin-transcript", protocol)`).
    pub fn new(protocol: &[u8]) -> Self {
        let mut r = Self {
            state: [0u64; 25],
            pos: 0,
            buffer: [0u8; RATE],
            used: RATE,
            total_stream_bytes: 0,
            absorb_inputs: Vec::new(),
            absorb_outputs: Vec::new(),
            squeeze_inputs: Vec::new(),
            squeeze_outputs: Vec::new(),
            refills: Vec::new(),
            refill_used_words: Vec::new(),
            total_squeezed_words: 0,
            hk_words: Vec::new(),
            const_runs: Vec::new(),
            witness_spans: Vec::new(),
            partial_bytes: [0u8; RATE],
        };
        r.absorb_const(b"dsig-v2/bin-transcript", protocol);
        r
    }

    fn push_raw_bytes(&mut self, data: &[u8]) {
        for &b in data {
            self.state[self.pos / 8] ^= (b as u64) << (8 * (self.pos % 8));
            self.partial_bytes[self.pos] = b;
            self.pos += 1;
            self.total_stream_bytes += 1;
            if self.pos == RATE {
                self.absorb_inputs.push(self.state);
                keccak_p(&mut self.state, 12);
                self.absorb_outputs.push(self.state);
                self.pos = 0;
                self.partial_bytes = [0u8; RATE];
            }
        }
    }

    fn record_const(&mut self, bytes: &[u8]) {
        if bytes.is_empty() {
            return;
        }
        let off = self.total_stream_bytes;
        if let Some((last_off, last_vec)) = self.const_runs.last_mut() {
            if *last_off + last_vec.len() == off {
                last_vec.extend_from_slice(bytes);
                self.push_raw_bytes(bytes);
                return;
            }
        }
        self.const_runs.push((off, bytes.to_vec()));
        self.push_raw_bytes(bytes);
    }

    /// Record a framed constant absorb `len(label) | label | len(data) | data`.
    pub fn absorb_const(&mut self, label: &[u8], data: &[u8]) {
        self.record_const(&(label.len() as u64).to_le_bytes());
        self.record_const(label);
        self.record_const(&(data.len() as u64).to_le_bytes());
        self.record_const(data);
        self.used = RATE;
    }

    /// Record a framed absorb whose `data` comes from raw table words in `seg` at `base_word`.
    pub fn absorb_witness_raw(&mut self, label: &[u8], seg: SegId, base_word: usize, data: &[u8]) {
        self.record_const(&(label.len() as u64).to_le_bytes());
        self.record_const(label);
        self.record_const(&(data.len() as u64).to_le_bytes());
        let off = self.total_stream_bytes;
        self.witness_spans.push(WitnessSpan {
            stream_byte_offset: off,
            seg,
            base_word,
            stride_words: 0,
            count: 1,
            stream_byte_stride: 0,
            elem_kind: WitnessElemKind::RawBytes { byte_len: data.len() },
        });
        self.push_raw_bytes(data);
        self.used = RATE;
    }

    /// Record a framed absorb whose `values` live in `values.len()` consecutive 512-bit `BinExt` slots
    /// starting at `base_word` inside `seg`.
    pub fn absorb_witness_exts(&mut self, label: &[u8], seg: SegId, base_word: usize, values: &[BinExt]) {
        let byte_len = values.len() * 40;
        self.record_const(&(label.len() as u64).to_le_bytes());
        self.record_const(label);
        self.record_const(&(byte_len as u64).to_le_bytes());
        let off = self.total_stream_bytes;
        self.witness_spans.push(WitnessSpan {
            stream_byte_offset: off,
            seg,
            base_word,
            stride_words: 0,
            count: 1,
            stream_byte_stride: 0,
            elem_kind: WitnessElemKind::BinExtSlots { num_exts: values.len() },
        });
        let mut bytes = Vec::with_capacity(byte_len);
        for v in values {
            bytes.extend_from_slice(&v.to_bytes());
        }
        self.push_raw_bytes(&bytes);
        self.used = RATE;
    }

    /// Record one framed absorb `len(label) | label | len(payload) | payload` whose payload is
    /// concatenated from mixed constant and witness slices (`parts`).
    pub fn absorb_framed_parts(&mut self, label: &[u8], parts: &[FramedPart<'_>]) {
        let total_len: usize = parts
            .iter()
            .map(|p| match p {
                FramedPart::Const(b) => b.len(),
                FramedPart::WitRaw { data, .. } => data.len(),
                FramedPart::WitExts { values, .. } => values.len() * 40,
            })
            .sum();
        self.record_const(&(label.len() as u64).to_le_bytes());
        self.record_const(label);
        self.record_const(&(total_len as u64).to_le_bytes());
        for part in parts {
            match *part {
                FramedPart::Const(bytes) => {
                    self.record_const(bytes);
                }
                FramedPart::WitRaw { seg, base_word, data } => {
                    if !data.is_empty() {
                        let off = self.total_stream_bytes;
                        self.witness_spans.push(WitnessSpan {
                            stream_byte_offset: off,
                            seg,
                            base_word,
                            stride_words: 0,
                            count: 1,
                            stream_byte_stride: 0,
                            elem_kind: WitnessElemKind::RawBytes { byte_len: data.len() },
                        });
                        self.push_raw_bytes(data);
                    }
                }
                FramedPart::WitExts { seg, base_word, values } => {
                    if !values.is_empty() {
                        let off = self.total_stream_bytes;
                        self.witness_spans.push(WitnessSpan {
                            stream_byte_offset: off,
                            seg,
                            base_word,
                            stride_words: 0,
                            count: 1,
                            stream_byte_stride: 0,
                            elem_kind: WitnessElemKind::BinExtSlots { num_exts: values.len() },
                        });
                        let mut bytes = Vec::with_capacity(values.len() * 40);
                        for v in values {
                            bytes.extend_from_slice(&v.to_bytes());
                        }
                        self.push_raw_bytes(&bytes);
                    }
                }
            }
        }
        self.used = RATE;
    }

    /// Execute `Transcript::refill()`, recording the squeeze-clone perm and `H_k` tail bytes.
    fn refill(&mut self) {
        let off = self.total_stream_bytes;
        let a_k = off / RATE;
        let p_k = off % RATE;
        debug_assert_eq!(p_k, self.pos);
        debug_assert_eq!(a_k, self.absorb_inputs.len());

        // Clone current state, XOR DOMAIN_TRANSCRIPT at `pos` and 0x80 at 135, permute.
        let mut sqz_in = self.state;
        sqz_in[p_k / 8] ^= (DOMAIN_TRANSCRIPT as u64) << (8 * (p_k % 8));
        sqz_in[(RATE - 1) / 8] ^= 0x80u64 << (8 * ((RATE - 1) % 8));
        let mut sqz_out = sqz_in;
        keccak_p(&mut sqz_out, 12);

        let mut block = [0u8; RATE];
        for k in 0..RATE {
            block[k] = (sqz_out[k / 8] >> (8 * (k % 8))) as u8;
        }

        // Build `F_k = b"squeeze" || block` (143 bytes) and extract `H_k = F_k[136 - p_k .. 143]`.
        let mut fk = [0u8; 7 + RATE];
        fk[..7].copy_from_slice(b"squeeze");
        fk[7..].copy_from_slice(&block);
        let split = RATE - p_k;
        let mut hk_bytes = [0u8; HK_BYTES];
        let tail_slice = &fk[split..];
        hk_bytes[..tail_slice.len()].copy_from_slice(tail_slice);
        let hk: [u64; HK_WORDS] = core::array::from_fn(|w| {
            u64::from_le_bytes(hk_bytes[8 * w..8 * w + 8].try_into().unwrap())
        });

        self.squeeze_inputs.push(sqz_in);
        self.squeeze_outputs.push(sqz_out);
        self.refills.push(RefillMeta { offset_bytes: off, a_k, p_k });
        self.refill_used_words.push(0);
        self.hk_words.push(hk);

        // Absorb `b"squeeze"` (accounted for per-refill at `rf.offset_bytes` in `eval_public_target`)
        // and `block` (squeeze output).
        self.push_raw_bytes(b"squeeze");
        self.push_raw_bytes(&block);
        self.buffer = block;
        self.used = 0;
    }

    /// Total 64-bit words squeezed so far across all refills (current global squeeze word index).
    #[inline]
    pub fn squeezed_words(&self) -> usize {
        self.total_squeezed_words
    }

    /// Squeeze next 64-bit word, returning `(value, refill_idx, word_in_block)`.
    pub fn next_u64(&mut self) -> (u64, usize, usize) {
        if self.used + 8 > RATE {
            self.refill();
        }
        let w_idx = self.used / 8;
        let val = u64::from_le_bytes(self.buffer[self.used..self.used + 8].try_into().unwrap());
        self.used += 8;
        let r_idx = self.refills.len() - 1;
        debug_assert_eq!(self.refill_used_words[r_idx], w_idx);
        self.refill_used_words[r_idx] += 1;
        self.total_squeezed_words += 1;
        (val, r_idx, w_idx)
    }

    /// Squeeze one `BinExt` challenge, returning `(val, [(refill_idx, word_off); 5])`.
    pub fn challenge_ext(&mut self) -> (BinExt, [(usize, usize); 5]) {
        let mut limbs = [GF2_64::ZERO; 5];
        let mut locs = [(0usize, 0usize); 5];
        for k in 0..5 {
            let (v, r, w) = self.next_u64();
            limbs[k] = GF2_64(v);
            locs[k] = (r, w);
        }
        (BinExt(limbs), locs)
    }

    pub fn challenge_exts(&mut self, count: usize) -> Vec<(BinExt, [(usize, usize); 5])> {
        (0..count).map(|_| self.challenge_ext()).collect()
    }

    pub fn challenge_index(&mut self, bits: usize) -> (usize, usize, usize) {
        let (v, r, w) = self.next_u64();
        let idx = if bits == 0 { 0 } else { (v & ((1u64 << bits) - 1)) as usize };
        (idx, r, w)
    }

    /// Finalize recording and return the complete trace.
    pub fn finish(self) -> RecordedTranscript {
        let mut tail_block = [0u64; RATE_WORDS];
        for b in 0..self.pos {
            tail_block[b / 8] |= (self.partial_bytes[b] as u64) << (8 * (b % 8));
        }
        RecordedTranscript {
            absorb_inputs: self.absorb_inputs,
            absorb_outputs: self.absorb_outputs,
            squeeze_inputs: self.squeeze_inputs,
            squeeze_outputs: self.squeeze_outputs,
            refills: self.refills,
            refill_used_words: self.refill_used_words,
            hk_words: self.hk_words,
            tail_block,
            tail_len: self.pos,
            total_stream_bytes: self.total_stream_bytes,
            const_runs: self.const_runs,
            witness_spans: self.witness_spans,
        }
    }
}

/// One distinct constant byte slice packed into a committed `P_PROG`-pinned table segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstBytesEntry {
    /// Word offset relative to [`ConstBytesTable::base_word`] (8 LE bytes/word).
    pub word_offset: usize,
    /// Exact byte length of this constant slice.
    pub byte_len: usize,
    /// Coalesced `(stream_byte_offset, byte_stride, count)` occurrences in the absorb stream.
    pub occurrences: Vec<(usize, usize, usize)>,
}

/// Committed table region holding all distinct constant byte slices of a transcript (hash-pinned
/// into `step_vk_digest` by `P_PROG`), moving constant-byte polynomial evaluation from the public
/// RHS into the committed inner sumcheck LHS (zero `hash_bytes_zeta` in the recursive verifier!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstBytesTable {
    pub seg: SegId,
    /// Must be `2^block_bits`-aligned inside `seg`.
    pub base_word: usize,
    pub block_bits: usize,
    pub total_words: usize,
    pub entries: Vec<ConstBytesEntry>,
}

impl ConstBytesTable {
    /// Deduplicate `const_runs` into a compact `16`-word-padded word array (`<= 2^block_bits` words)
    /// and its static [`ConstBytesTable`] descriptor.
    pub fn from_const_runs(
        seg: SegId,
        base_word: usize,
        block_bits: usize,
        const_runs: &[(usize, Vec<u8>)],
    ) -> (Self, Vec<u64>) {
        assert!(base_word.is_multiple_of(1usize << block_bits), "ConstBytesTable base_word must be 2^block_bits aligned");
        let spans = TranscriptCheckSpec::coalesce_const_runs(const_runs);
        let mut by_bytes: BTreeMap<&[u8], Vec<(usize, usize, usize)>> = BTreeMap::new();
        for sp in &spans {
            by_bytes.entry(sp.bytes.as_slice()).or_default().push((sp.offset, sp.byte_stride, sp.count));
        }
        let mut words: Vec<u64> = Vec::new();
        let mut entries: Vec<ConstBytesEntry> = Vec::with_capacity(by_bytes.len());
        for (bytes, occurrences) in by_bytes {
            let word_offset = words.len();
            let n_words = bytes.len().div_ceil(8);
            for w in 0..n_words {
                let mut val = 0u64;
                for b in 0..8usize {
                    let idx = 8 * w + b;
                    if idx < bytes.len() {
                        val |= (bytes[idx] as u64) << (8 * b);
                    }
                }
                words.push(val);
            }
            entries.push(ConstBytesEntry { word_offset, byte_len: bytes.len(), occurrences });
        }
        let padded_len = words.len().next_multiple_of(16);
        words.resize(padded_len, 0);
        assert!(
            words.len() <= (1usize << block_bits),
            "ConstBytesTable overflow: {} > {}",
            words.len(),
            1usize << block_bits
        );
        let table = Self { seg, base_word, block_bits, total_words: words.len(), entries };
        (table, words)
    }

    pub fn validate(&self, layout: &Layout) -> bool {
        let Some(sr) = layout.segments().get(self.seg.0).map(|_| layout.word_range(self.seg)) else {
            return false;
        };
        let block = 1usize << self.block_bits;
        if self.block_bits > 16
            || !self.base_word.is_multiple_of(block)
            || self.total_words > block
            || sr.start + self.base_word + self.total_words > sr.end
        {
            return false;
        }
        for e in &self.entries {
            if e.word_offset + e.byte_len.div_ceil(8) > self.total_words {
                return false;
            }
        }
        true
    }

    pub fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(b"dsig-recursion/const-bytes-table/v1");
        for x in [self.seg.0, self.base_word, self.block_bits, self.total_words, self.entries.len()] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        for e in &self.entries {
            for x in [e.word_offset, e.byte_len, e.occurrences.len()] {
                out.extend_from_slice(&(x as u64).to_le_bytes());
            }
            for &(off, st, cnt) in &e.occurrences {
                out.extend_from_slice(&(off as u64).to_le_bytes());
                out.extend_from_slice(&(st as u64).to_le_bytes());
                out.extend_from_slice(&(cnt as u64).to_le_bytes());
            }
        }
    }
}

/// Static specification of a `BinTranscript` check inside `UnifiedStepCo`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TranscriptCheckSpec {
    pub keccak_seg: SegId,
    /// Segment storing `H_k` (`18` words) at lane `k` (`0..t_refill`, stride `hk_stride_words`).
    pub hk_seg: SegId,
    pub hk_base_word: usize,
    pub hk_stride_words: usize,
    /// Segment & base word storing the `17`-word `tail_block` (leftover `< 136` bytes at stream end).
    pub tail_seg: SegId,
    pub tail_base_word: usize,
    pub t_abs: usize,
    pub t_refill: usize,
    pub tail_len: usize,
    pub refills: Vec<RefillMeta>,
    pub const_runs: Vec<(usize, Vec<u8>)>,
    /// Optional `P_PROG`-pinned constant-byte table in a committed segment (when `Some`, `const_runs` must be empty).
    pub const_bytes_table: Option<ConstBytesTable>,
    pub witness_spans: Vec<WitnessSpan>,
}

/// Regular-stride constant byte run coalesced from `const_runs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstSpan {
    pub offset: usize,
    pub byte_stride: usize,
    pub count: usize,
    pub bytes: Vec<u8>,
}

impl TranscriptCheckSpec {
    /// Merge consecutive constant runs with identical `bytes` and constant byte stride.
    pub fn coalesce_const_runs(runs: &[(usize, Vec<u8>)]) -> Vec<ConstSpan> {
        let mut out: Vec<ConstSpan> = Vec::new();
        for (off, bytes) in runs {
            if let Some(last) = out.last_mut() {
                if last.bytes == *bytes {
                    if last.count == 1 && *off > last.offset {
                        last.byte_stride = *off - last.offset;
                        last.count = 2;
                        continue;
                    } else if last.count > 1 && *off == last.offset + last.count * last.byte_stride {
                        last.count += 1;
                        continue;
                    }
                }
            }
            out.push(ConstSpan { offset: *off, byte_stride: 0, count: 1, bytes: bytes.clone() });
        }
        out
    }

    /// Coalesce `refills` into maximal arithmetic progressions of `offset_bytes` so `c_sqz` and
    /// `w_out_stream` evaluate in `O(num_runs)` geometric sums.
    pub fn coalesce_refill_runs(refills: &[RefillMeta]) -> Vec<RefillStrideRun> {
        let mut out: Vec<RefillStrideRun> = Vec::new();
        for (k, rf) in refills.iter().enumerate() {
            if let Some(last) = out.last_mut() {
                if last.k_start + last.count == k {
                    if last.count == 1 && rf.offset_bytes > last.offset_0 {
                        last.byte_stride = rf.offset_bytes - last.offset_0;
                        last.count = 2;
                        continue;
                    } else if last.count > 1 && rf.offset_bytes == last.offset_0 + last.count * last.byte_stride {
                        last.count += 1;
                        continue;
                    }
                }
            }
            out.push(RefillStrideRun { k_start: k, count: 1, offset_0: rf.offset_bytes, byte_stride: 0 });
        }
        out
    }

    /// Merge adjacent (or interleaved within a small window) regular `WitnessSpan`s with identical
    /// `(seg, elem_kind, stride_words, stream_byte_stride)` into single geometric-series spans.
    pub fn coalesce_spans(spans: &[WitnessSpan]) -> Vec<WitnessSpan> {
        let mut out: Vec<WitnessSpan> = Vec::new();
        for sp in spans {
            let mut merged = false;
            if sp.count == 1 {
                let start = out.len().saturating_sub(4);
                for cand in out[start..].iter_mut().rev() {
                    if cand.seg == sp.seg && cand.elem_kind == sp.elem_kind {
                        if cand.count == 1 {
                            if sp.base_word > cand.base_word && sp.stream_byte_offset > cand.stream_byte_offset {
                                let ws = sp.base_word - cand.base_word;
                                if ws.is_power_of_two() {
                                    cand.stride_words = ws;
                                    cand.stream_byte_stride = sp.stream_byte_offset - cand.stream_byte_offset;
                                    cand.count = 2;
                                    merged = true;
                                    break;
                                }
                            }
                        } else if sp.base_word == cand.base_word + cand.count * cand.stride_words
                            && sp.stream_byte_offset == cand.stream_byte_offset + cand.count * cand.stream_byte_stride
                        {
                            cand.count += 1;
                            merged = true;
                            break;
                        }
                    }
                }
            }
            if !merged {
                out.push(sp.clone());
            }
        }
        out
    }

    /// Evaluate the exact public constant stream target `H_zeta(const_runs)` plus `b"squeeze"`
    /// at each refill offset and `refill_scale * C_pad`.
    pub fn eval_public_target(&self, zeta: BinExt, eta: BinExt, refill_scale: BinExt) -> BinExt {
        let mut c_stream = BinExt::ZERO;
        if self.const_bytes_table.is_none() {
            for (off, bytes) in &self.const_runs {
                c_stream ^= pow_ext(zeta, *off as u64) * hash_bytes_zeta(bytes, zeta);
            }
        } else {
            debug_assert!(self.const_runs.is_empty(), "const_runs must be empty when const_bytes_table is used");
        }
        let z135 = pow_ext(zeta, 135);
        let h_sqz = hash_bytes_zeta(b"squeeze", zeta);
        let c_1c = BinExt::from_gf64(GF2_64(DOMAIN_TRANSCRIPT as u64));
        let c_80 = BinExt::from_gf64(GF2_64(0x80)) * z135;
        let mut c_pad = BinExt::ZERO;
        let mut c_sqz = BinExt::ZERO;
        let mut eta_p = BinExt::ONE;
        for rf in &self.refills {
            let zp = pow_ext(zeta, rf.p_k as u64);
            c_pad ^= eta_p * ((zp * (c_1c ^ h_sqz)) ^ c_80);
            c_sqz ^= pow_ext(zeta, rf.offset_bytes as u64);
            eta_p *= eta;
        }
        c_stream ^= c_sqz * h_sqz;
        c_stream ^ (refill_scale * c_pad)
    }

    /// Accumulate BOTH the Global Absorb Stream (`scale = 1`) and Per-Refill Squeeze (`scale = refill_scale`)
    /// bit weights into `w_table` (`1 << layout.bit_vars()`).
    pub fn accumulate_weights(
        &self,
        layout: &Layout,
        scale: BinExt,
        zeta: BinExt,
        eta: BinExt,
        refill_scale: BinExt,
        w_table: &mut [BinExt],
    ) {
        if scale == BinExt::ZERO {
            return;
        }
        let k_start = layout.word_range(self.keccak_seg).start;
        let k_vars = layout.segment(self.keccak_seg).vars;
        let half_words = 1usize << (k_vars - 6 - 1); // `8192 * 32` words
        let z8 = pow_ext(zeta, 8);
        let z7 = pow_ext(zeta, 7);
        let z136 = pow_ext(zeta, RATE as u64);
        let z280 = pow_ext(zeta, 280);
        let r_scale = scale * refill_scale;

        // 1a. Absorb stream `sum_{a=0}^{T_abs-1} zeta^{136 a} H_zeta(M[a])`:
        //     `M[0] = Input[0][0..17]`, `M[a] = Input[a][0..17] ^ Output[a-1][0..17]` (`a >= 1`).
        let mut za = scale;
        for a in 0..self.t_abs {
            let in_base = k_start + a * 32;
            let mut zw = za;
            for w in 0..RATE_WORDS {
                let bit_base = (in_base + w) << 6;
                expand_h_zeta_word_weights(&mut w_table[bit_base..bit_base + 64], zw, zeta, 8);
                zw *= z8;
            }
            if a + 1 < self.t_abs {
                let out_base = k_start + half_words + a * 32;
                let mut zw_next = za * z136;
                for w in 0..RATE_WORDS {
                    let bit_base = (out_base + w) << 6;
                    expand_h_zeta_word_weights(&mut w_table[bit_base..bit_base + 64], zw_next, zeta, 8);
                    zw_next *= z8;
                }
            }
            za *= z136;
        }

        // 1b. Tail block `zeta^{136 * T_abs} * H_zeta(tail_block[0..tail_len])`.
        if self.tail_len > 0 {
            let t_start = layout.word_range(self.tail_seg).start + self.tail_base_word;
            let mut rem = self.tail_len;
            let mut w_off = 0usize;
            let mut zw = za; // `scale * zeta^{136 * T_abs}`
            while rem > 0 {
                let take = rem.min(8);
                let bit_base = (t_start + w_off) << 6;
                expand_h_zeta_word_weights(&mut w_table[bit_base..bit_base + 64], zw, zeta, take);
                rem -= take;
                w_off += 1;
                zw *= z8;
            }
        }

        // 1c. Witness spans.
        for sp in &self.witness_spans {
            sp.accumulate_weights(layout, scale, zeta, w_table);
        }

        // 1c'. Optional `P_PROG`-pinned `const_bytes_table` (moves constant bytes from RHS to committed LHS!).
        if let Some(ct) = &self.const_bytes_table {
            let c_start = layout.word_range(ct.seg).start + ct.base_word;
            for e in &ct.entries {
                let mut z_occ = BinExt::ZERO;
                for &(off, st, cnt) in &e.occurrences {
                    let z_off = pow_ext(zeta, off as u64);
                    z_occ ^= if cnt == 1 {
                        z_off
                    } else {
                        z_off * geom_sum_ext(pow_ext(zeta, st as u64), cnt)
                    };
                }
                let mut zw = scale * z_occ;
                let mut rem = e.byte_len;
                let mut w_off = 0usize;
                while rem > 0 {
                    let take = rem.min(8);
                    let bit_base = (c_start + e.word_offset + w_off) << 6;
                    expand_h_zeta_word_weights(&mut w_table[bit_base..bit_base + 64], zw, zeta, take);
                    rem -= take;
                    w_off += 1;
                    zw *= z8;
                }
            }
        }

        // 1d + 2. Refill outputs in stream (`zeta^{O_k + 7}`), PLUS Per-Refill Squeeze equation (`r_scale * eta^k`).
        let hk_seg_start = layout.word_range(self.hk_seg).start + self.hk_base_word;
        let mut eta_p = BinExt::ONE;
        for (k, rf) in self.refills.iter().enumerate() {
            let sqz_lane = self.t_abs + k;
            let z_ok = pow_ext(zeta, rf.offset_bytes as u64);
            let z_pk = pow_ext(zeta, rf.p_k as u64);
            let rk_s = r_scale * eta_p;

            // Output[sqz_lane][0..17]: stream coeff `scale * z_ok * z7` + refill coeff `rk_s * z_pk * z7`.
            let out_coeff = ((scale * z_ok) ^ (rk_s * z_pk)) * z7;
            let out_base = k_start + half_words + sqz_lane * 32;
            let mut zw = out_coeff;
            for w in 0..RATE_WORDS {
                let bit_base = (out_base + w) << 6;
                expand_h_zeta_word_weights(&mut w_table[bit_base..bit_base + 64], zw, zeta, 8);
                zw *= z8;
            }

            // Input[sqz_lane] and Input[a_k]: both get `rk_s * Psi_zeta`.
            for &lane in &[sqz_lane, rf.a_k] {
                let in_base = k_start + lane * 32;
                let mut zw_r = rk_s;
                for w in 0..RATE_WORDS {
                    let bit_base = (in_base + w) << 6;
                    expand_h_zeta_word_weights(&mut w_table[bit_base..bit_base + 64], zw_r, zeta, 8);
                    zw_r *= z8;
                }
                let mut zw_c = rk_s * z280;
                for w in 0..CAP_WORDS {
                    let bit_base = (in_base + RATE_WORDS + w) << 6;
                    expand_h_zeta_word_weights(&mut w_table[bit_base..bit_base + 64], zw_c, zeta, 8);
                    zw_c *= z8;
                }
            }

            // H_k[0..18]: gets `rk_s * z136 * H_zeta`.
            let hk_base = hk_seg_start + k * self.hk_stride_words;
            let mut zw_h = rk_s * z136;
            for w in 0..HK_WORDS {
                let bit_base = (hk_base + w) << 6;
                expand_h_zeta_word_weights(&mut w_table[bit_base..bit_base + 64], zw_h, zeta, 8);
                zw_h *= z8;
            }

            eta_p *= eta;
        }
    }

    /// Analytical verifier evaluation of the combined `TranscriptCheckSpec` weight at `rho`.
    pub fn eval_weight(
        &self,
        layout: &Layout,
        scale: BinExt,
        zeta: BinExt,
        eta: BinExt,
        refill_scale: BinExt,
        rho: &[BinExt],
    ) -> BinExt {
        if scale == BinExt::ZERO {
            return BinExt::ZERO;
        }
        let rho_lo = &rho[..6];
        let rho_hi = &rho[6..];
        let full_w_bit = h_zeta_full_word_bit_weight(zeta, rho_lo);

        let k_seg = layout.segment(self.keccak_seg);
        let k_vars = k_seg.vars;
        let k_word_vars = k_vars - 6;
        let log_k = k_word_vars - 6; // 5 (word in state) + 1 (half)
        let k_sel = k_seg.offset >> k_vars;
        let k_sel_eq = eq_at_index(&rho[k_vars..], k_sel);
        let rho_kw = &rho[6..11]; // word in state (0..32)
        let rho_kl = &rho[11..11 + log_k]; // perm index (0..2^log_k)
        let rho_kh = rho[11 + log_k]; // 0 = Input, 1 = Output

        let eq_kw = eq_table(rho_kw);
        let z8 = pow_ext(zeta, 8);
        let z7 = pow_ext(zeta, 7);
        let z136 = pow_ext(zeta, RATE as u64);
        let z280 = pow_ext(zeta, 280);

        // Rate word-sum `sum_{w=0..16} z8^w * eq(rho_kw, w)` and Cap word-sum `sum_{w=0..7} z8^w * eq(rho_kw, 17+w)`.
        let mut rate_w_sum = BinExt::ZERO;
        let mut zp = BinExt::ONE;
        for w in 0..RATE_WORDS {
            rate_w_sum ^= zp * eq_kw[w];
            zp *= z8;
        }
        let mut cap_w_sum = BinExt::ZERO;
        zp = BinExt::ONE;
        for w in 0..CAP_WORDS {
            cap_w_sum ^= zp * eq_kw[RATE_WORDS + w];
            zp *= z8;
        }
        let rate_factor = full_w_bit * rate_w_sum;
        let psi_factor = full_w_bit * (rate_w_sum ^ (z280 * cap_w_sum));

        let in_sel = k_sel_eq * (BinExt::ONE ^ rho_kh);
        let out_sel = k_sel_eq * rho_kh;

        // 1a. Absorb stream `M[a]` (`Input[a]` for `0..T_abs`, `Output[a]` for `0..T_abs-1` scaled by `z136`).
        let g_in = geom_range_weight(z136, rho_kl, 0, self.t_abs);
        let g_out = if self.t_abs > 1 { z136 * geom_range_weight(z136, rho_kl, 0, self.t_abs - 1) } else { BinExt::ZERO };
        let mut acc = scale * rate_factor * ((in_sel * g_in) ^ (out_sel * g_out));

        // 1b. Tail block.
        if self.tail_len > 0 {
            let t_start = layout.word_range(self.tail_seg).start + self.tail_base_word;
            let mut rem = self.tail_len;
            let mut w_off = 0usize;
            let mut zw = scale * pow_ext(zeta, (self.t_abs * RATE) as u64);
            while rem > 0 {
                let take = rem.min(8);
                let bw = if take == 8 { full_w_bit } else { h_zeta_partial_word_bit_weight(zeta, rho_lo, take) };
                acc ^= (zw * bw) * eq_at_index(rho_hi, t_start + w_off);
                rem -= take;
                w_off += 1;
                zw *= z8;
            }
        }

        // 1c. Witness spans.
        for sp in &self.witness_spans {
            acc ^= sp.eval_weight(layout, scale, zeta, rho);
        }

        // 1c'. Optional `P_PROG`-pinned `const_bytes_table`.
        if let Some(ct) = &self.const_bytes_table {
            let c_start = layout.word_range(ct.seg).start + ct.base_word;
            let bb = ct.block_bits;
            let hi_blk = eq_at_index(&rho_hi[bb..], c_start >> bb);
            let mut ct_acc = BinExt::ZERO;
            for e in &ct.entries {
                let mut z_occ = BinExt::ZERO;
                for &(off, st, cnt) in &e.occurrences {
                    let z_off = pow_ext(zeta, off as u64);
                    z_occ ^= if cnt == 1 {
                        z_off
                    } else {
                        z_off * geom_sum_ext(pow_ext(zeta, st as u64), cnt)
                    };
                }
                let n_full = e.byte_len / 8;
                let rem = e.byte_len % 8;
                let mut entry_w = BinExt::ZERO;
                if n_full > 0 {
                    entry_w ^= full_w_bit * geom_range_weight(z8, &rho_hi[..bb], e.word_offset, n_full);
                }
                if rem > 0 {
                    let bw = h_zeta_partial_word_bit_weight(zeta, rho_lo, rem);
                    let zn = pow_ext(z8, n_full as u64);
                    entry_w ^= (zn * bw) * eq_at_index(&rho_hi[..bb], e.word_offset + n_full);
                }
                ct_acc ^= z_occ * entry_w;
            }
            acc ^= (scale * hi_blk) * ct_acc;
        }

        // 1d + 2. Refill terms.
        let r_scale = scale * refill_scale;
        let g_sqz_in = geom_range_weight(eta, rho_kl, self.t_abs, self.t_refill);
        let mut w_a_sum = BinExt::ZERO;
        let mut w_out_refill = BinExt::ZERO;
        let mut w_out_stream = BinExt::ZERO;
        let mut eta_p = BinExt::ONE;
        for (k, rf) in self.refills.iter().enumerate() {
            let eq_a = eq_at_index(rho_kl, rf.a_k);
            let eq_sqz = eq_at_index(rho_kl, self.t_abs + k);
            let z_pk = pow_ext(zeta, rf.p_k as u64);
            let z_ok = pow_ext(zeta, rf.offset_bytes as u64);
            w_a_sum ^= eta_p * eq_a;
            w_out_refill ^= (eta_p * z_pk) * eq_sqz;
            w_out_stream ^= z_ok * eq_sqz;
            eta_p *= eta;
        }
        acc ^= in_sel * psi_factor * (r_scale * (g_sqz_in ^ w_a_sum));
        acc ^= out_sel * (rate_factor * z7) * ((scale * w_out_stream) ^ (r_scale * w_out_refill));

        // H_k words.
        let hk_start = layout.word_range(self.hk_seg).start + self.hk_base_word;
        debug_assert!(self.hk_stride_words.is_power_of_two());
        let sl = self.hk_stride_words.trailing_zeros() as usize;
        let low_mask = (1usize << sl) - 1;
        let mut hk_w_sum = BinExt::ZERO;
        let mut zw = r_scale * z136;
        for w in 0..HK_WORDS {
            let base_g = hk_start + w;
            let low_eq = eq_at_index(&rho_hi[..sl], base_g & low_mask);
            let g_hk = geom_range_weight(eta, &rho_hi[sl..], base_g >> sl, self.t_refill);
            hk_w_sum ^= zw * low_eq * g_hk;
            zw *= z8;
        }
        acc ^= full_w_bit * hk_w_sum;
        acc
    }
}

// ------------------------------------------------------------------------------------------------
// Compact linear-fold Refill Evaluator (`RefillEvalSpec`): 256 lanes, 0 sumcheck rounds!
// ------------------------------------------------------------------------------------------------

pub const LABEL_REFILL_EVAL: &[u8] = b"dsig-recursion/refill-eval/v1";

/// Evaluate `sum_{k = 0 .. count - 1} eta^k * eq(r_lo, k) * eq(rho_hi, base_rho + k)` in `O(L)` ops
/// with zero inversions, where `r_lo.len() <= rho_hi.len()` and `count <= 1 << r_lo.len()`.
pub fn weighted_eq_shifted_range(
    eta: BinExt,
    r_lo: &[BinExt],
    rho_hi: &[BinExt],
    base_rho: usize,
    count: usize,
) -> BinExt {
    let l = rho_hi.len();
    let lr = r_lo.len();
    assert!(lr <= l);
    if count == 0 {
        return BinExt::ZERO;
    }
    let lim = 1usize << l;
    assert!(count <= (1usize << lr) && base_rho + count <= lim);
    let end_r = count;
    let end_is_full = end_r == lim;
    let delta = base_rho & (lim - 1);

    let mut dp = [BinExt::ZERO; 8];
    dp[(0 << 2) | (1 << 1) | usize::from(end_is_full)] = BinExt::ONE;
    let mut eta_2u = eta;
    for u in 0..l {
        let r_pair = if u < lr {
            let ru = r_lo[u];
            [BinExt::ONE ^ ru, eta_2u * ru]
        } else {
            [BinExt::ONE, BinExt::ZERO]
        };
        if u < lr {
            eta_2u = eta_2u.square();
        }
        let rhou = rho_hi[u];
        let rho_pair = [BinExt::ONE ^ rhou, rhou];
        let prod = [
            [r_pair[0] * rho_pair[0], r_pair[0] * rho_pair[1]],
            [r_pair[1] * rho_pair[0], r_pair[1] * rho_pair[1]],
        ];
        let d_bit = (delta >> u) & 1;
        let hi_bit = if end_is_full { 1 } else { (end_r >> u) & 1 };
        let mut next = [BinExt::ZERO; 8];
        for state in 0..8usize {
            let val = dp[state];
            if val == BinExt::ZERO {
                continue;
            }
            let carry = (state >> 2) & 1;
            let ge_lo = (state >> 1) & 1;
            let lt_hi = state & 1;
            let max_xb = if u < lr { 2 } else { 1 };
            for xb in 0..max_xb {
                let s = xb + d_bit + carry;
                let yb = s & 1;
                let n_carry = s >> 1;
                let n_ge_lo = if xb > 0 { 1 } else { ge_lo };
                let n_lt_hi = if end_is_full { 1 } else if xb < hi_bit { 1 } else if xb > hi_bit { 0 } else { lt_hi };
                next[(n_carry << 2) | (n_ge_lo << 1) | n_lt_hi] ^= val * prod[xb][yb];
            }
        }
        dp = next;
    }
    dp[(0 << 2) | (1 << 1) | 1] ^ dp[(1 << 2) | (1 << 1) | 1]
}

/// Compact linear-fold specification verifying the three parent-transcript per-refill sums
/// (`c_pad_sum`, `w_out_refill`, `w_a_sum`) from committed `Z_PK[0..1024]` (`128` lanes) and
/// `EQ_A_LO[0..1024]` (`128` lanes) directly inside `UnifiedStepCo`'s single inner sumcheck!
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefillEvalSpec {
    pub data_seg: SegId,
    pub data_lane_vars: usize,
    /// `128`-aligned starting lane of `Z_PK[0..1024]` (`128` lanes = `1,024` slots).
    pub zpk_lane_start: usize,
    /// `128`-aligned starting lane of `EQ_A_LO[0..1024]` (`128` lanes = `1,024` slots).
    pub eq_a_lo_lane_start: usize,
    /// Segment holding pinned scalar inputs (`eta`, `rho_kl[0..k_log]`) and outputs
    /// (`c_pad_sum`, `w_out_refill`, `w_a_sum`).
    pub scalar_seg: SegId,
    pub scalar_lane_vars: usize,
    pub eta_loc: (usize, usize),
    pub rho_kl_locs: Vec<(usize, usize)>,
    pub c_pad_sum_loc: (usize, usize),
    pub w_out_refill_loc: (usize, usize),
    pub w_a_sum_loc: (usize, usize),
    /// Static parent transcript parameters (`t_refill <= 1024`).
    pub t_abs: usize,
    pub t_refill: usize,
    /// Monotonic `(a_hi, k_start, k_count)` runs partitioning `0..t_refill` where `a_k >> 6 == a_hi`.
    pub a_hi_runs: Vec<(usize, usize, usize)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefillEvalProof {
    pub eta: BinExt,
    pub rho_kl: Vec<BinExt>,
    pub c_pad_sum: BinExt,
    pub w_out_refill: BinExt,
    pub w_a_sum: BinExt,
}

impl RefillEvalProof {
    pub fn byte_len(&self) -> usize {
        BIN_EXT_BYTES * (4 + self.rho_kl.len())
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.ext(self.eta);
        w.count(self.rho_kl.len());
        w.exts(&self.rho_kl);
        w.exts(&[self.c_pad_sum, self.w_out_refill, self.w_a_sum]);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let eta = r.ext()?;
        let n = r.count()?;
        if n > 32 {
            return None;
        }
        let rho_kl = r.exts(n)?;
        let c_pad_sum = r.ext()?;
        let w_out_refill = r.ext()?;
        let w_a_sum = r.ext()?;
        r.finish()?;
        Some(Self { eta, rho_kl, c_pad_sum, w_out_refill, w_a_sum })
    }
}

#[derive(Clone, Debug)]
pub struct RefillEvalObligation {
    pub eta: BinExt,
    pub rho_kl: Vec<BinExt>,
    pub beta_re: BinExt,
    pub linear_target: BinExt,
}

impl RefillEvalSpec {
    /// Compute monotonic `(a_hi, k_start, k_count)` runs from `refills`.
    pub fn runs_from_refills(refills: &[RefillMeta]) -> Vec<(usize, usize, usize)> {
        let mut runs: Vec<(usize, usize, usize)> = Vec::new();
        for (k, rf) in refills.iter().enumerate() {
            let a_hi = rf.a_k >> 6;
            if let Some(last) = runs.last_mut() {
                if last.0 == a_hi && last.1 + last.2 == k {
                    last.2 += 1;
                    continue;
                }
            }
            runs.push((a_hi, k, 1));
        }
        runs
    }

    pub fn validate(&self, layout: &Layout) -> bool {
        self.t_refill <= 1024
            && self.zpk_lane_start.is_multiple_of(128)
            && self.eq_a_lo_lane_start.is_multiple_of(128)
            && self.data_lane_vars >= 8
            && self.zpk_lane_start + 128 <= (1usize << self.data_lane_vars)
            && self.eq_a_lo_lane_start + 128 <= (1usize << self.data_lane_vars)
            && self.rho_kl_locs.len() >= 10
            && layout
                .segments()
                .get(self.data_seg.0)
                .is_some_and(|s| s.vars == SLOT_BIT_VARS + 3 + self.data_lane_vars)
            && layout
                .segments()
                .get(self.scalar_seg.0)
                .is_some_and(|s| s.vars == SLOT_BIT_VARS + 3 + self.scalar_lane_vars)
    }

    pub fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(b"dsig-recursion/refill-eval-spec/v1");
        for x in [
            self.data_seg.0,
            self.data_lane_vars,
            self.zpk_lane_start,
            self.eq_a_lo_lane_start,
            self.scalar_seg.0,
            self.scalar_lane_vars,
            self.eta_loc.0,
            self.eta_loc.1,
            self.c_pad_sum_loc.0,
            self.c_pad_sum_loc.1,
            self.w_out_refill_loc.0,
            self.w_out_refill_loc.1,
            self.w_a_sum_loc.0,
            self.w_a_sum_loc.1,
            self.t_abs,
            self.t_refill,
            self.rho_kl_locs.len(),
            self.a_hi_runs.len(),
        ] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        for &(l, s) in &self.rho_kl_locs {
            out.extend_from_slice(&(l as u64).to_le_bytes());
            out.extend_from_slice(&(s as u64).to_le_bytes());
        }
        for &(a_hi, ks, kc) in &self.a_hi_runs {
            out.extend_from_slice(&(a_hi as u64).to_le_bytes());
            out.extend_from_slice(&(ks as u64).to_le_bytes());
            out.extend_from_slice(&(kc as u64).to_le_bytes());
        }
    }

    pub fn prove(&self, layout: &Layout, words: &[u64], t: &mut BinTranscript) -> (RefillEvalProof, RefillEvalObligation) {
        let sw = &words[layout.word_range(self.scalar_seg)];
        let eta = RowBinExtRegion::read_slot(sw, 3, self.eta_loc.0, self.eta_loc.1);
        let rho_kl: Vec<BinExt> = self
            .rho_kl_locs
            .iter()
            .map(|&(l, s)| RowBinExtRegion::read_slot(sw, 3, l, s))
            .collect();
        let c_pad_sum = RowBinExtRegion::read_slot(sw, 3, self.c_pad_sum_loc.0, self.c_pad_sum_loc.1);
        let w_out_refill = RowBinExtRegion::read_slot(sw, 3, self.w_out_refill_loc.0, self.w_out_refill_loc.1);
        let w_a_sum = RowBinExtRegion::read_slot(sw, 3, self.w_a_sum_loc.0, self.w_a_sum_loc.1);
        let proof = RefillEvalProof { eta, rho_kl, c_pad_sum, w_out_refill, w_a_sum };
        let ob = self.verify(&proof, t).expect("valid shape");
        (proof, ob)
    }

    pub fn verify(&self, proof: &RefillEvalProof, t: &mut BinTranscript) -> Option<RefillEvalObligation> {
        if proof.rho_kl.len() != self.rho_kl_locs.len() {
            return None;
        }
        let mut msg = Vec::with_capacity(4 + proof.rho_kl.len());
        msg.push(proof.eta);
        msg.extend_from_slice(&proof.rho_kl);
        msg.push(proof.c_pad_sum);
        msg.push(proof.w_out_refill);
        msg.push(proof.w_a_sum);
        t.absorb_ext(LABEL_REFILL_EVAL, &msg);
        let beta_re = t.challenge_ext();

        // Linear obligations batched by powers of `beta_re`:
        // 0..n_scalars: scalar pins (`eta`, `rho_kl[..]`, `c_pad_sum`, `w_out_refill`, `w_a_sum`)
        // n_scalars + 0: `c_pad_sum == sum_k eta^k * Z_PK[k]`
        // n_scalars + 1: `w_out_refill == sum_k eta^k * eq(rho_kl, t_abs + k) * Z_PK[k]`
        // n_scalars + 2: `w_a_sum == sum_run eq(rho_kl[6..], a_hi) * sum_k eta^k * EQ_A_LO[k]`
        let mut target = BinExt::ZERO;
        let mut bp = BinExt::ONE;
        for &v in &msg {
            target ^= bp * v;
            bp *= beta_re;
        }
        target ^= bp * proof.c_pad_sum;
        bp *= beta_re;
        target ^= bp * proof.w_out_refill;
        bp *= beta_re;
        target ^= bp * proof.w_a_sum;

        Some(RefillEvalObligation {
            eta: proof.eta,
            rho_kl: proof.rho_kl.clone(),
            beta_re,
            linear_target: target,
        })
    }

    pub fn accumulate_weights(
        &self,
        layout: &Layout,
        ob: &RefillEvalObligation,
        scale: BinExt,
        w_table: &mut [BinExt],
    ) {
        if scale == BinExt::ZERO {
            return;
        }
        let sc_start = layout.segment(self.scalar_seg).offset;
        let data_start = layout.segment(self.data_seg).offset;
        let add_slot = |w_table: &mut [BinExt], seg_off: usize, lane: usize, slot: usize, coeff: BinExt| {
            let off = seg_off + (((lane << 3) | slot) << SLOT_BIT_VARS);
            expand_binext_frob_weights(&mut w_table[off..off + 320], 0, coeff);
        };

        let mut bp = scale;
        add_slot(w_table, sc_start, self.eta_loc.0, self.eta_loc.1, bp);
        bp *= ob.beta_re;
        for &(l, s) in &self.rho_kl_locs {
            add_slot(w_table, sc_start, l, s, bp);
            bp *= ob.beta_re;
        }
        for &(l, s) in &[self.c_pad_sum_loc, self.w_out_refill_loc, self.w_a_sum_loc] {
            add_slot(w_table, sc_start, l, s, bp);
            bp *= ob.beta_re;
        }

        let sc_pad = bp;
        bp *= ob.beta_re;
        let sc_out = bp;
        bp *= ob.beta_re;
        let sc_a = bp;

        let mut eta_p = BinExt::ONE;
        for k in 0..self.t_refill {
            let eq_sqz = eq_at_index(&ob.rho_kl, self.t_abs + k);
            let coeff = eta_p * (sc_pad ^ (sc_out * eq_sqz));
            let lane = self.zpk_lane_start + (k >> 3);
            add_slot(w_table, data_start, lane, k & 7, coeff);
            eta_p *= ob.eta;
        }

        for &(a_hi, ks, kc) in &self.a_hi_runs {
            let eq_hi = eq_at_index(&ob.rho_kl[6..], a_hi);
            let mut ep = pow_ext(ob.eta, ks as u64);
            for t in 0..kc {
                let k = ks + t;
                let lane = self.eq_a_lo_lane_start + (k >> 3);
                add_slot(w_table, data_start, lane, k & 7, sc_a * eq_hi * ep);
                ep *= ob.eta;
            }
        }
    }

    pub fn eval_weight(
        &self,
        layout: &Layout,
        ob: &RefillEvalObligation,
        scale: BinExt,
        rho: &[BinExt],
    ) -> BinExt {
        if scale == BinExt::ZERO {
            return BinExt::ZERO;
        }
        let beta_0 = tilde_beta_frob(0, &rho[..SLOT_BIT_VARS]);

        let sc_seg = layout.segment(self.scalar_seg);
        let sc_sel = eq_at_index(&rho[sc_seg.vars..], sc_seg.offset >> sc_seg.vars);
        let sc_rho_slot = &rho[SLOT_BIT_VARS..SLOT_BIT_VARS + 3];
        let sc_rho_lane = &rho[SLOT_BIT_VARS + 3..sc_seg.vars];
        let eq_sc_slot = eq_table(sc_rho_slot);

        let mut sc_acc = BinExt::ZERO;
        let mut bp = BinExt::ONE;
        let mut add_pin = |loc: (usize, usize), bp: &mut BinExt| {
            sc_acc ^= *bp * eq_sc_slot[loc.1] * eq_at_index(sc_rho_lane, loc.0);
            *bp *= ob.beta_re;
        };
        add_pin(self.eta_loc, &mut bp);
        for &loc in &self.rho_kl_locs {
            add_pin(loc, &mut bp);
        }
        for &loc in &[self.c_pad_sum_loc, self.w_out_refill_loc, self.w_a_sum_loc] {
            add_pin(loc, &mut bp);
        }

        let sc_pad = bp;
        bp *= ob.beta_re;
        let sc_out = bp;
        bp *= ob.beta_re;
        let sc_a = bp;

        let d_seg = layout.segment(self.data_seg);
        let d_sel = eq_at_index(&rho[d_seg.vars..], d_seg.offset >> d_seg.vars);
        let rho_k_10 = &rho[SLOT_BIT_VARS..SLOT_BIT_VARS + 10]; // 3 slot bits + 7 low lane bits!
        let d_rho_hi = &rho[SLOT_BIT_VARS + 10..d_seg.vars];

        let zpk_hi = eq_at_index(d_rho_hi, self.zpk_lane_start >> 7);
        let eqa_hi = eq_at_index(d_rho_hi, self.eq_a_lo_lane_start >> 7);

        let w_pad = geom_range_weight(ob.eta, rho_k_10, 0, self.t_refill);
        let w_out = weighted_eq_shifted_range(ob.eta, rho_k_10, &ob.rho_kl, self.t_abs, self.t_refill);
        let mut w_a = BinExt::ZERO;
        for &(a_hi, ks, kc) in &self.a_hi_runs {
            let eq_hi = eq_at_index(&ob.rho_kl[6..], a_hi);
            let ep = pow_ext(ob.eta, ks as u64);
            let g = geom_range_weight(ob.eta, rho_k_10, ks, kc);
            w_a ^= eq_hi * ep * g;
        }
        let data_acc = (zpk_hi * ((sc_pad * w_pad) ^ (sc_out * w_out))) ^ (eqa_hi * sc_a * w_a);

        scale * beta_0 * ((sc_sel * sc_acc) ^ (d_sel * data_acc))
    }
}

// ------------------------------------------------------------------------------------------------
// Polynomial Squeeze-Stream Binding (`SqueezeCheckSpec`): binds ALL squeezed challenges + queries
// from `S_KECCAK` outputs to destination slots in ONE random-evaluation identity (0 extra rounds!)
// ------------------------------------------------------------------------------------------------

/// Run of consecutive transcript refills `k_start .. k_start + count` each consuming `used_words`
/// (`1..=17`) 64-bit words sequentially from `Output[t_abs + k][0..used_words]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SqueezeRefillRun {
    pub k_start: usize,
    pub count: usize,
    pub used_words: usize,
    pub sqz_word_offset: usize,
}

/// One strided destination span receiving squeezed words from the continuous squeeze word stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SqueezeDstSpan {
    pub sqz_word_offset: usize,
    pub sqz_word_stride: usize,
    pub seg: SegId,
    pub base_word: usize,
    /// `0` if `count == 1`; must be a power of two if `count > 1`.
    pub stride_words: usize,
    pub count: usize,
    /// `1` (raw `u64` word) or `5` (5-limb `BinExt` slot).
    pub elem_words: usize,
}

/// Single-polynomial `GF(2^320)[zeta_sqz]` identity binding every squeezed transcript word in
/// `S_KECCAK Output[t_abs + k][0..used_k]` directly to its destination witness word/slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqueezeCheckSpec {
    pub keccak_seg: SegId,
    pub t_abs: usize,
    pub refill_runs: Vec<SqueezeRefillRun>,
    pub dst_spans: Vec<SqueezeDstSpan>,
}

impl SqueezeCheckSpec {
    /// Coalesce per-refill `used_words` counts (`1..=17`) into maximal constant-`used_words` runs.
    pub fn coalesce_refill_used(used_words: &[usize]) -> Vec<SqueezeRefillRun> {
        let mut out: Vec<SqueezeRefillRun> = Vec::new();
        let mut cur_off = 0usize;
        for (k, &uw) in used_words.iter().enumerate() {
            debug_assert!((1..=RATE_WORDS).contains(&uw));
            if let Some(last) = out.last_mut() {
                if last.used_words == uw && last.k_start + last.count == k {
                    last.count += 1;
                    cur_off += uw;
                    continue;
                }
            }
            out.push(SqueezeRefillRun { k_start: k, count: 1, used_words: uw, sqz_word_offset: cur_off });
            cur_off += uw;
        }
        out
    }

    /// Coalesce sequential single-element destination spans with identical `(seg, elem_words)` and
    /// power-of-two `stride_words` into compact geometric-series spans.
    pub fn coalesce_dst_spans(spans: &[SqueezeDstSpan]) -> Vec<SqueezeDstSpan> {
        let mut out: Vec<SqueezeDstSpan> = Vec::new();
        for &sp in spans {
            if sp.count == 0 {
                continue;
            }
            let mut merged = false;
            if sp.count == 1 {
                let start = out.len().saturating_sub(4);
                for cand in out[start..].iter_mut().rev() {
                    if cand.seg == sp.seg && cand.elem_words == sp.elem_words {
                        if cand.count == 1 {
                            if sp.base_word > cand.base_word && sp.sqz_word_offset > cand.sqz_word_offset {
                                let ws = sp.base_word - cand.base_word;
                                if ws.is_power_of_two() {
                                    cand.stride_words = ws;
                                    cand.sqz_word_stride = sp.sqz_word_offset - cand.sqz_word_offset;
                                    cand.count = 2;
                                    merged = true;
                                    break;
                                }
                            }
                        } else if sp.base_word == cand.base_word + cand.count * cand.stride_words
                            && sp.sqz_word_offset == cand.sqz_word_offset + cand.count * cand.sqz_word_stride
                        {
                            cand.count += 1;
                            merged = true;
                            break;
                        }
                    }
                }
            }
            if !merged {
                out.push(sp);
            }
        }
        out
    }

    pub fn total_refill_words(&self) -> usize {
        self.refill_runs.iter().map(|r| r.count * r.used_words).sum()
    }

    pub fn validate(&self, layout: &Layout) -> bool {
        let Some(k_seg) = layout.segments().get(self.keccak_seg.0) else {
            return false;
        };
        if k_seg.vars < 13 {
            return false;
        }
        let max_k = 1usize << (k_seg.vars - 12);
        for r in &self.refill_runs {
            if r.used_words == 0 || r.used_words > RATE_WORDS || self.t_abs + r.k_start + r.count > max_k {
                return false;
            }
        }
        for sp in &self.dst_spans {
            let Some(dr) = layout.segments().get(sp.seg.0).map(|_| layout.word_range(sp.seg)) else {
                return false;
            };
            if sp.elem_words == 0 || (sp.count > 1 && !sp.stride_words.is_power_of_two()) {
                return false;
            }
            if sp.count > 0 {
                let last = dr.start + sp.base_word + (sp.count - 1) * sp.stride_words + sp.elem_words;
                if last > dr.end {
                    return false;
                }
            }
        }
        true
    }

    pub fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(b"dsig-recursion/squeeze-check/v1");
        for x in [self.keccak_seg.0, self.t_abs, self.refill_runs.len(), self.dst_spans.len()] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        for r in &self.refill_runs {
            for x in [r.k_start, r.count, r.used_words, r.sqz_word_offset] {
                out.extend_from_slice(&(x as u64).to_le_bytes());
            }
        }
        for sp in &self.dst_spans {
            for x in [
                sp.sqz_word_offset,
                sp.sqz_word_stride,
                sp.seg.0,
                sp.base_word,
                sp.stride_words,
                sp.count,
                sp.elem_words,
            ] {
                out.extend_from_slice(&(x as u64).to_le_bytes());
            }
        }
    }

    /// Exact witness check verifying every squeezed word matches its destination word!
    pub fn check_witness(&self, layout: &Layout, words: &[u64]) -> Result<(), String> {
        let k_start = layout.word_range(self.keccak_seg).start;
        let k_vars = layout.segment(self.keccak_seg).vars;
        let half_words = 1usize << (k_vars - 6 - 1);
        let total = self.total_refill_words();
        let mut lhs = vec![0u64; total];
        let mut lhs_seen = vec![false; total];
        for r in &self.refill_runs {
            for t in 0..r.count {
                let out_base = k_start + half_words + (self.t_abs + r.k_start + t) * 32;
                for w in 0..r.used_words {
                    let idx = r.sqz_word_offset + t * r.used_words + w;
                    if idx >= total || lhs_seen[idx] {
                        return Err(format!("squeeze LHS overlap/oob at word {idx}"));
                    }
                    lhs[idx] = words[out_base + w];
                    lhs_seen[idx] = true;
                }
            }
        }
        let mut rhs = vec![0u64; total];
        let mut rhs_seen = vec![false; total];
        for (si, sp) in self.dst_spans.iter().enumerate() {
            let d_start = layout.word_range(sp.seg).start + sp.base_word;
            for t in 0..sp.count {
                let w_base = d_start + t * sp.stride_words;
                for limb in 0..sp.elem_words {
                    let idx = sp.sqz_word_offset + t * sp.sqz_word_stride + limb;
                    if idx >= total || rhs_seen[idx] {
                        return Err(format!("squeeze RHS span[{si}] overlap/oob at word {idx}"));
                    }
                    rhs[idx] = words[w_base + limb];
                    rhs_seen[idx] = true;
                }
            }
        }
        for i in 0..total {
            if !lhs_seen[i] || !rhs_seen[i] || lhs[i] != rhs[i] {
                return Err(format!(
                    "squeeze mismatch at word {i}: lhs={:#x} (seen={}) vs rhs={:#x} (seen={})",
                    lhs[i], lhs_seen[i], rhs[i], rhs_seen[i]
                ));
            }
        }
        Ok(())
    }

    pub fn accumulate_weights(&self, layout: &Layout, scale: BinExt, zeta_sqz: BinExt, w_table: &mut [BinExt]) {
        if scale == BinExt::ZERO {
            return;
        }
        let k_start = layout.word_range(self.keccak_seg).start;
        let k_vars = layout.segment(self.keccak_seg).vars;
        let half_words = 1usize << (k_vars - 6 - 1);

        // LHS: `S_KECCAK` squeeze outputs.
        for r in &self.refill_runs {
            let mut z_cur = scale * pow_ext(zeta_sqz, r.sqz_word_offset as u64);
            for t in 0..r.count {
                let out_base = k_start + half_words + (self.t_abs + r.k_start + t) * 32;
                for w in 0..r.used_words {
                    let bit_base = (out_base + w) << 6;
                    expand_gf64_frob_weights(&mut w_table[bit_base..bit_base + 64], 0, z_cur);
                    z_cur *= zeta_sqz;
                }
            }
        }

        // RHS: destination spans.
        for sp in &self.dst_spans {
            if sp.count == 0 {
                continue;
            }
            let d_start = layout.word_range(sp.seg).start + sp.base_word;
            let z_step = if sp.count > 1 { pow_ext(zeta_sqz, sp.sqz_word_stride as u64) } else { BinExt::ONE };
            let mut z_lane = scale * pow_ext(zeta_sqz, sp.sqz_word_offset as u64);
            for t in 0..sp.count {
                let w_base = d_start + t * sp.stride_words;
                let mut zw = z_lane;
                for limb in 0..sp.elem_words {
                    let bit_base = (w_base + limb) << 6;
                    expand_gf64_frob_weights(&mut w_table[bit_base..bit_base + 64], 0, zw);
                    zw *= zeta_sqz;
                }
                z_lane *= z_step;
            }
        }
    }

    pub fn eval_weight(&self, layout: &Layout, scale: BinExt, zeta_sqz: BinExt, rho: &[BinExt]) -> BinExt {
        if scale == BinExt::ZERO {
            return BinExt::ZERO;
        }
        let rho_lo = &rho[..6];
        let rho_hi = &rho[6..];
        let beta_gf64 = tilde_beta_gf64(0, rho_lo);

        let k_seg = layout.segment(self.keccak_seg);
        let k_vars = k_seg.vars;
        let log_k = (k_vars - 6) - 6;
        let out_sel = eq_at_index(&rho[k_vars..], k_seg.offset >> k_vars) * rho[11 + log_k];
        let eq_kw = eq_table(&rho[6..11]);
        let rho_kl = &rho[11..11 + log_k];

        // Prefix sums `prefix_kw[u] = sum_{w=0..u-1} zeta_sqz^w * eq_kw[w]`.
        let mut prefix_kw = [BinExt::ZERO; RATE_WORDS + 1];
        let mut zp = BinExt::ONE;
        for w in 0..RATE_WORDS {
            prefix_kw[w + 1] = prefix_kw[w] ^ (zp * eq_kw[w]);
            zp *= zeta_sqz;
        }

        let mut lhs = BinExt::ZERO;
        for r in &self.refill_runs {
            let z_off = pow_ext(zeta_sqz, r.sqz_word_offset as u64);
            let g = if r.count == 1 {
                eq_at_index(rho_kl, self.t_abs + r.k_start)
            } else {
                geom_range_weight(pow_ext(zeta_sqz, r.used_words as u64), rho_kl, self.t_abs + r.k_start, r.count)
            };
            lhs ^= prefix_kw[r.used_words] * z_off * g;
        }

        let eq_limb3 = eq_table(&rho_hi[..3]);
        let mut limb5_factor = BinExt::ZERO;
        let mut zl = BinExt::ONE;
        for limb in 0..5usize {
            limb5_factor ^= zl * eq_limb3[limb];
            zl *= zeta_sqz;
        }

        let mut rhs = BinExt::ZERO;
        for sp in &self.dst_spans {
            if sp.count == 0 {
                continue;
            }
            let d_start = layout.word_range(sp.seg).start + sp.base_word;
            let z_off = pow_ext(zeta_sqz, sp.sqz_word_offset as u64);
            let z_step = if sp.count > 1 { pow_ext(zeta_sqz, sp.sqz_word_stride as u64) } else { BinExt::ONE };
            let sl = if sp.count > 1 { sp.stride_words.trailing_zeros() as usize } else { 0 };
            if sp.elem_words == 5 && (d_start & 7) == 0 && (sp.count == 1 || sl >= 3) {
                let w_g = if sp.count == 1 {
                    eq_at_index(&rho_hi[3..], d_start >> 3)
                } else {
                    let sl_s = sl - 3;
                    let low_s = eq_at_index(&rho_hi[3..3 + sl_s], (d_start >> 3) & ((1usize << sl_s) - 1));
                    low_s * geom_range_weight(z_step, &rho_hi[sl..], d_start >> sl, sp.count)
                };
                rhs ^= z_off * limb5_factor * w_g;
            } else {
                let low_mask = (1usize << sl) - 1;
                let mut zw = z_off;
                for limb in 0..sp.elem_words {
                    let bg = d_start + limb;
                    let w_g = if sp.count == 1 {
                        eq_at_index(rho_hi, bg)
                    } else {
                        eq_at_index(&rho_hi[..sl], bg & low_mask)
                            * geom_range_weight(z_step, &rho_hi[sl..], bg >> sl, sp.count)
                    };
                    rhs ^= zw * w_g;
                    zw *= zeta_sqz;
                }
            }
        }

        scale * beta_gf64 * ((out_sel * lhs) ^ rhs)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTranscript;
    use dsig_binfield::poly::mle_eval_bits;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn transcript_recorder_matches_bin_transcript_and_polynom_identities_hold() {
        let mut rng = SplitMix64::new(0xBEEF_CAFE);
        let mut rand_ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        // Layout with keccak (128 perms -> vars = 11+7+1 = 19), hk (64 lanes x 32 words -> vars = 17),
        // wit (64 lanes x 8 slots -> vars = 18), tail (32 words -> vars = 11).
        let layout = Layout::new(&[("keccak", 19), ("hk", 17), ("wit", 18), ("tail", 11)]).unwrap();
        let k_seg = layout.id("keccak").unwrap();
        let hk_seg = layout.id("hk").unwrap();
        let wit_seg = layout.id("wit").unwrap();
        let tail_seg = layout.id("tail").unwrap();

        let mut real_t = BinTranscript::new(b"test-proto");
        let mut rec = TranscriptRecorder::new(b"test-proto");

        let mut words = vec![0u64; layout.words()];
        let wit_start = layout.word_range(wit_seg).start;

        // Absorb a 130-byte statement (non-8-byte-aligned!), a 50-byte root, then 12 sumcheck rounds + PoW + 10 queries.
        let stmt: Vec<u8> = (0..130).map(|i| (i * 37 + 11) as u8).collect();
        for (i, &b) in stmt.iter().enumerate() {
            words[wit_start + i / 8] |= (b as u64) << (8 * (i % 8));
        }
        real_t.absorb_header(b"stmt", &stmt);
        rec.absorb_witness_raw(b"stmt", wit_seg, 0, &stmt);

        let root: dsig_binfield::BinDigest = core::array::from_fn(|i| (i * 13 + 7) as u8);
        for (i, &b) in root.iter().enumerate() {
            words[wit_start + 32 + i / 8] |= (b as u64) << (8 * (i % 8));
        }
        real_t.absorb_digest(b"root", &root);
        rec.absorb_witness_raw(b"root", wit_seg, 32, &root);

        real_t.absorb_header(b"const", b"hello-constant");
        rec.absorb_const(b"const", b"hello-constant");

        // Squeeze 3 challenges immediately (crosses refill!)
        for _ in 0..3 {
            let c_real = real_t.challenge_ext();
            let (c_rec, _) = rec.challenge_ext();
            assert_eq!(c_real, c_rec);
        }

        // 12 sumcheck rounds of `[c0, c2]` stored in contiguous 8-slot lanes `1..13` of `wit`.
        for r in 0..12usize {
            let msg = [rand_ext(), rand_ext()];
            let lane_w = (1 + r) * 64; // 8 slots * 8 words = 64 words/lane
            for (ei, v) in msg.iter().enumerate() {
                for limb in 0..5 {
                    words[wit_start + lane_w + ei * 8 + limb] = v.0[limb].0;
                }
            }
            real_t.absorb_ext(b"sc/round", &msg);
            rec.absorb_witness_exts(b"sc/round", wit_seg, lane_w, &msg);
            let ch_real = real_t.challenge_ext();
            let (ch_rec, _) = rec.challenge_ext();
            assert_eq!(ch_real, ch_rec);
        }

        // 25 query indices (triggers multiple consecutive refills!)
        for _ in 0..25 {
            let q_real = real_t.challenge_index(17);
            let (q_rec, _, _) = rec.challenge_index(17);
            assert_eq!(q_real, q_rec);
        }

        let trace = rec.finish();
        assert!(trace.absorb_inputs.len() + trace.squeeze_inputs.len() <= 128);

        // Fill `S_KECCAK`, `S_HK`, and `tail_block` into `words`.
        let mut k_in = vec![[0u64; 25]; 128];
        let mut k_out = vec![[0u64; 25]; 128];
        let t_abs = trace.absorb_inputs.len();
        let t_refill = trace.squeeze_inputs.len();
        for a in 0..t_abs {
            k_in[a] = trace.absorb_inputs[a];
            k_out[a] = trace.absorb_outputs[a];
        }
        for k in 0..t_refill {
            k_in[t_abs + k] = trace.squeeze_inputs[k];
            k_out[t_abs + k] = trace.squeeze_outputs[k];
        }
        words[layout.word_range(k_seg)].copy_from_slice(&dsig_keccak_gkr::stacked_boundary_words(&k_in, &k_out));

        let hk_start = layout.word_range(hk_seg).start;
        for (k, hk) in trace.hk_words.iter().enumerate() {
            words[hk_start + k * 32..hk_start + k * 32 + HK_WORDS].copy_from_slice(hk);
        }
        let tail_start = layout.word_range(tail_seg).start;
        words[tail_start..tail_start + RATE_WORDS].copy_from_slice(&trace.tail_block);

        // Build TranscriptCheckSpec with coalesced witness spans!
        let coalesced = TranscriptCheckSpec::coalesce_spans(&trace.witness_spans);
        assert!(coalesced.len() < trace.witness_spans.len(), "sumcheck loop should coalesce!");
        let spec = TranscriptCheckSpec {
            keccak_seg: k_seg,
            hk_seg,
            hk_base_word: 0,
            hk_stride_words: 32,
            tail_seg,
            tail_base_word: 0,
            t_abs,
            t_refill,
            tail_len: trace.tail_len,
            refills: trace.refills.clone(),
            const_runs: trace.const_runs.clone(),
            const_bytes_table: None,
            witness_spans: coalesced,
        };

        // Test exact agreement of dense `accumulate_weights` and analytical `eval_weight`,
        // PLUS `<w_table, table_bits> == public_target`!
        let zeta = rand_ext();
        let eta = rand_ext();
        let scale = rand_ext();
        let refill_scale = rand_ext();

        let mut w_table = vec![BinExt::ZERO; 1usize << layout.bit_vars()];
        spec.accumulate_weights(&layout, scale, zeta, eta, refill_scale, &mut w_table);

        // Dot product `<w_table, table_bits>` must equal `scale * eval_public_target`!
        let mut got_dot = BinExt::ZERO;
        for (wi, &word) in words.iter().enumerate() {
            let mut x = word;
            let base = wi << 6;
            while x != 0 {
                let b = x.trailing_zeros() as usize;
                got_dot ^= w_table[base | b];
                x &= x - 1;
            }
        }
        let want_dot = scale * spec.eval_public_target(zeta, eta, refill_scale);
        assert_eq!(got_dot, want_dot, "global stream + refill identity must hold identically");

        // Analytical `eval_weight(rho)` must equal `mle_eval(w_table, rho)`!
        let rho: Vec<BinExt> = (0..layout.bit_vars()).map(|_| rand_ext()).collect();
        let dense_w = dsig_binfield::poly::mle_eval(&w_table, &rho);
        let analytic_w = spec.eval_weight(&layout, scale, zeta, eta, refill_scale, &rho);
        assert_eq!(analytic_w, dense_w, "analytical transcript weight must match dense MLE");

        // Verify tamper detection: flipping ANY 1 bit in squeeze input, capacity, witness, or H_k breaks `<w_table, bits> == want_dot`!
        for &flip_word in &[
            layout.word_range(k_seg).start + t_abs * 32 + 2,       // squeeze Input rate bit
            layout.word_range(k_seg).start + t_abs * 32 + 20,      // squeeze Input capacity bit
            layout.word_range(k_seg).start + 32 * 1 + 5,           // absorb Input rate bit
            layout.word_range(hk_seg).start + 3,                   // H_k bit
            wit_start + 32 + 1,                                    // root witness bit
        ] {
            let mut bad = words.clone();
            bad[flip_word] ^= 1u64 << 13;
            let mut bad_dot = BinExt::ZERO;
            for (wi, &word) in bad.iter().enumerate() {
                let mut x = word;
                let base = wi << 6;
                while x != 0 {
                    let b = x.trailing_zeros() as usize;
                    bad_dot ^= w_table[base | b];
                    x &= x - 1;
                }
            }
            assert_ne!(bad_dot, want_dot, "tamper at word {flip_word} must be detected!");
        }
        let _ = mle_eval_bits;
    }

    #[test]
    fn refill_eval_spec_and_weighted_eq_match_brute_force_and_prove_in_unified() {
        use crate::unified::{UnifiedStepCo, UnifiedStepSpec};
        use dsig_binfield::BinTarget;
        use dsig_field::rng::XofRng;
        use dsig_slab::{SlabProver, SlabVerifier};

        let mut rng = SplitMix64::new(0xBEEF_9988);
        let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        // 1. Test `weighted_eq_shifted_range` directly against brute force!
        let eta = ext();
        let r_lo: Vec<BinExt> = (0..10).map(|_| ext()).collect();
        let rho_hi: Vec<BinExt> = (0..13).map(|_| ext()).collect();
        let t_abs = 137usize;
        let t_refill = 45usize;
        let got = weighted_eq_shifted_range(eta, &r_lo, &rho_hi, t_abs, t_refill);
        let mut exp = BinExt::ZERO;
        let mut ep = BinExt::ONE;
        for k in 0..t_refill {
            exp ^= ep * eq_at_index(&r_lo, k) * eq_at_index(&rho_hi, t_abs + k);
            ep *= eta;
        }
        assert_eq!(got, exp);

        // 2. Full `RefillEvalSpec` inside `UnifiedStepCo`!
        let layout = Layout::new(&[("data", 20), ("sc", 18)]).unwrap(); // data: 256 lanes, sc: 64 lanes
        let data_seg = layout.id("data").unwrap();
        let sc_seg = layout.id("sc").unwrap();

        let refills: Vec<RefillMeta> = (0..t_refill)
            .map(|k| RefillMeta {
                offset_bytes: (100 + k * 211),
                a_k: (100 + k * 211) / 136,
                p_k: (100 + k * 211) % 136,
            })
            .collect();
        let a_hi_runs = RefillEvalSpec::runs_from_refills(&refills);
        let spec_re = RefillEvalSpec {
            data_seg,
            data_lane_vars: 8,
            zpk_lane_start: 0,
            eq_a_lo_lane_start: 128,
            scalar_seg: sc_seg,
            scalar_lane_vars: 6,
            eta_loc: (0, 0),
            rho_kl_locs: (0..13).map(|i| (1 + (i / 8), i % 8)).collect(),
            c_pad_sum_loc: (3, 0),
            w_out_refill_loc: (3, 1),
            w_a_sum_loc: (3, 2),
            t_abs,
            t_refill,
            a_hi_runs,
        };
        assert!(spec_re.validate(&layout));

        let zeta = ext();
        let mut words = vec![0u64; layout.words()];
        let mut c_pad_sum = BinExt::ZERO;
        let mut w_out_refill = BinExt::ZERO;
        let mut w_a_sum = BinExt::ZERO;
        let mut eta_p = BinExt::ONE;
        {
            let dw = &mut words[layout.word_range(data_seg)];
            for (k, rf) in refills.iter().enumerate() {
                let zpk = pow_ext(zeta, rf.p_k as u64);
                let eq_a_lo = eq_at_index(&rho_hi[..6], rf.a_k & 63);
                let eq_a_hi = eq_at_index(&rho_hi[6..], rf.a_k >> 6);
                let eq_sqz = eq_at_index(&rho_hi, t_abs + k);
                RowBinExtRegion::write_slot(dw, 3, k >> 3, k & 7, zpk);
                RowBinExtRegion::write_slot(dw, 3, 128 + (k >> 3), k & 7, eq_a_lo);
                c_pad_sum ^= eta_p * zpk;
                w_out_refill ^= eta_p * eq_sqz * zpk;
                w_a_sum ^= eta_p * eq_a_hi * eq_a_lo;
                eta_p *= eta;
            }
        }
        {
            let sw = &mut words[layout.word_range(sc_seg)];
            RowBinExtRegion::write_slot(sw, 3, 0, 0, eta);
            for (i, &r) in rho_hi.iter().enumerate() {
                RowBinExtRegion::write_slot(sw, 3, 1 + (i / 8), i % 8, r);
            }
            RowBinExtRegion::write_slot(sw, 3, 3, 0, c_pad_sum);
            RowBinExtRegion::write_slot(sw, 3, 3, 1, w_out_refill);
            RowBinExtRegion::write_slot(sw, 3, 3, 2, w_a_sum);
        }

        let uni_spec = UnifiedStepSpec {
            word_regions: vec![],
            binext_regions: vec![],
            link_ranges: vec![],
            link_triples: vec![],
            dynamic_positions: vec![],
            min_link_dims: [0; 3],
            bshout: None,
            ring_frob: None,
            fft_gkr: None,
            refill_eval: Some(spec_re),
            transcript: None,
            squeeze: None,
        };
        let mut xrng = XofRng::from_seed([42; 32]);
        let mut tp = BinTranscript::new(b"re-uni");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Classical128, b"re", &mut tp).unwrap();
        let uni = UnifiedStepCo { spec: &uni_spec, vk_digest: [0x22; 50], dynamic_values: &[], prior_claims: &[] };
        let uproof = sp.run(&uni, &mut xrng, &mut tp).unwrap();
        let op = sp.open(&mut tp).unwrap();

        let mut tv = BinTranscript::new(b"re-uni");
        let mut sv = SlabVerifier::new(layout, &op.commitment, BinTarget::Classical128, b"re", &mut tv).unwrap();
        sv.run(&uni, &uproof, &mut tv).unwrap();
        sv.finish(&op, &mut tv).unwrap();
    }

    #[test]
    fn const_bytes_table_and_squeeze_check_prove_and_reject_tamper_in_unified() {
        use crate::unified::{UnifiedStepCo, UnifiedStepSpec};
        use dsig_binfield::BinTarget;
        use dsig_field::rng::XofRng;
        use dsig_slab::{SlabProver, SlabVerifier};

        let mut rng = SplitMix64::new(0xA11C_E001);
        let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        // Layout: keccak(19: 128 perms), hk(17: 64x32w), wit(18: 64 lanes x 8 slots), cbytes(15: 512w), tail(11: 32w).
        let layout = Layout::new(&[("keccak", 19), ("hk", 17), ("wit", 18), ("cbytes", 15), ("tail", 11)]).unwrap();
        let k_seg = layout.id("keccak").unwrap();
        let hk_seg = layout.id("hk").unwrap();
        let wit_seg = layout.id("wit").unwrap();
        let cb_seg = layout.id("cbytes").unwrap();
        let tail_seg = layout.id("tail").unwrap();

        let mut words = vec![0u64; layout.words()];
        let wit_start = layout.word_range(wit_seg).start;

        let mut rec = TranscriptRecorder::new(b"cb-sqz-test");
        let mut raw_dst_spans = Vec::new();

        rec.absorb_const(b"hdr", b"fixed-header-bytes-123456789");
        // Squeeze 5 consecutive BinExts (crosses refill boundary!) into lanes 0..5 slot 0 of `wit`.
        for i in 0..5usize {
            let sqz_off = rec.squeezed_words();
            let (val, _) = rec.challenge_ext();
            RowBinExtRegion::write_slot(&mut words[layout.word_range(wit_seg)], 3, i, 0, val);
            raw_dst_spans.push(SqueezeDstSpan {
                sqz_word_offset: sqz_off,
                sqz_word_stride: 0,
                seg: wit_seg,
                base_word: i * 64,
                stride_words: 0,
                count: 1,
                elem_words: 5,
            });
        }
        // 8 sumcheck rounds absorbing `wit` lane `10 + r` slots `1, 2`, squeezing challenge into slot `3`.
        for r in 0..8usize {
            let msg = [ext(), ext()];
            RowBinExtRegion::write_slot(&mut words[layout.word_range(wit_seg)], 3, 10 + r, 1, msg[0]);
            RowBinExtRegion::write_slot(&mut words[layout.word_range(wit_seg)], 3, 10 + r, 2, msg[1]);
            rec.absorb_witness_exts(b"sc/r", wit_seg, (10 + r) * 64 + 8, &msg);
            let sqz_off = rec.squeezed_words();
            let (ch, _) = rec.challenge_ext();
            RowBinExtRegion::write_slot(&mut words[layout.word_range(wit_seg)], 3, 10 + r, 3, ch);
            raw_dst_spans.push(SqueezeDstSpan {
                sqz_word_offset: sqz_off,
                sqz_word_stride: 0,
                seg: wit_seg,
                base_word: (10 + r) * 64 + 24,
                stride_words: 0,
                count: 1,
                elem_words: 5,
            });
        }
        // 22 raw u64 queries (crosses refill!) into `wit` lanes `30..52`, word `0`.
        for q in 0..22usize {
            let sqz_off = rec.squeezed_words();
            let (v, _, _) = rec.next_u64();
            words[wit_start + (30 + q) * 64] = v;
            raw_dst_spans.push(SqueezeDstSpan {
                sqz_word_offset: sqz_off,
                sqz_word_stride: 0,
                seg: wit_seg,
                base_word: (30 + q) * 64,
                stride_words: 0,
                count: 1,
                elem_words: 1,
            });
        }

        let trace = rec.finish();
        let t_abs = trace.absorb_inputs.len();
        let t_refill = trace.squeeze_inputs.len();

        let mut k_in = vec![[0u64; 25]; 128];
        let mut k_out = vec![[0u64; 25]; 128];
        for a in 0..t_abs {
            k_in[a] = trace.absorb_inputs[a];
            k_out[a] = trace.absorb_outputs[a];
        }
        for k in 0..t_refill {
            k_in[t_abs + k] = trace.squeeze_inputs[k];
            k_out[t_abs + k] = trace.squeeze_outputs[k];
        }
        words[layout.word_range(k_seg)].copy_from_slice(&dsig_keccak_gkr::stacked_boundary_words(&k_in, &k_out));
        let hk_start = layout.word_range(hk_seg).start;
        for (k, hk) in trace.hk_words.iter().enumerate() {
            words[hk_start + k * 32..hk_start + k * 32 + HK_WORDS].copy_from_slice(hk);
        }
        words[layout.word_range(tail_seg).start..layout.word_range(tail_seg).start + RATE_WORDS]
            .copy_from_slice(&trace.tail_block);

        let (cb_table, cb_words) = ConstBytesTable::from_const_runs(cb_seg, 0, 9, &trace.const_runs);
        let cb_start = layout.word_range(cb_seg).start;
        words[cb_start..cb_start + cb_words.len()].copy_from_slice(&cb_words);

        let ts_spec = TranscriptCheckSpec {
            keccak_seg: k_seg,
            hk_seg,
            hk_base_word: 0,
            hk_stride_words: 32,
            tail_seg,
            tail_base_word: 0,
            t_abs,
            t_refill,
            tail_len: trace.tail_len,
            refills: trace.refills.clone(),
            const_runs: Vec::new(),
            const_bytes_table: Some(cb_table),
            witness_spans: TranscriptCheckSpec::coalesce_spans(&trace.witness_spans),
        };
        let sqz_spec = SqueezeCheckSpec {
            keccak_seg: k_seg,
            t_abs,
            refill_runs: SqueezeCheckSpec::coalesce_refill_used(&trace.refill_used_words),
            dst_spans: SqueezeCheckSpec::coalesce_dst_spans(&raw_dst_spans),
        };
        assert_eq!(sqz_spec.dst_spans.len(), 3, "expected 3 coalesced dst spans (5 exts + 8 sc + 22 q)");
        sqz_spec.check_witness(&layout, &words).unwrap();

        let uni_spec = UnifiedStepSpec {
            word_regions: vec![],
            binext_regions: vec![],
            link_ranges: vec![],
            link_triples: vec![],
            dynamic_positions: vec![],
            min_link_dims: [0; 3],
            bshout: None,
            ring_frob: None,
            fft_gkr: None,
            refill_eval: None,
            transcript: Some(ts_spec),
            squeeze: Some(sqz_spec),
        };
        uni_spec.check_witness(&dsig_slab::Bits { layout: &layout, words: &words }, &[]).unwrap();

        let mut xrng = XofRng::from_seed([77; 32]);
        let mut tp = BinTranscript::new(b"cb-sqz");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"cs", &mut tp).unwrap();
        let uni = UnifiedStepCo { spec: &uni_spec, vk_digest: [0x44; 50], dynamic_values: &[], prior_claims: &[] };
        let pr = sp.run(&uni, &mut xrng, &mut tp).unwrap();
        let op = sp.open(&mut tp).unwrap();

        let mut tv = BinTranscript::new(b"cb-sqz");
        let mut sv = SlabVerifier::new(layout.clone(), &op.commitment, BinTarget::Classical128, b"cs", &mut tv).unwrap();
        sv.run(&uni, &pr, &mut tv).unwrap();
        sv.finish(&op, &mut tv).unwrap();

        // Tampering 1 bit of a squeezed challenge must fail BOTH `check_witness` AND `UnifiedStepCo::verify`!
        let mut bad_words = words.clone();
        bad_words[wit_start + 12 * 64 + 24] ^= 1u64 << 7;
        assert!(uni_spec.check_witness(&dsig_slab::Bits { layout: &layout, words: &bad_words }, &[]).is_err());
        let mut tp_b = BinTranscript::new(b"cb-sqz");
        let mut sp_b = SlabProver::commit(layout.clone(), bad_words, BinTarget::Classical128, b"cs", &mut tp_b).unwrap();
        let pr_b = sp_b.run(&uni, &mut xrng, &mut tp_b).unwrap();
        let op_b = sp_b.open(&mut tp_b).unwrap();
        let mut tv_b = BinTranscript::new(b"cb-sqz");
        let mut sv_b = SlabVerifier::new(layout, &op_b.commitment, BinTarget::Classical128, b"cs", &mut tv_b).unwrap();
        assert!(sv_b.run(&uni, &pr_b, &mut tv_b).is_err());
    }
}
