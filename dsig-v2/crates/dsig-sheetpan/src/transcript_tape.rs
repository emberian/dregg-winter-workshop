//! Exact static-schedule [`BinTranscript`] word-duplex permutation recorder and polynomial
//! stream fingerprint verifier for recursive `SpineStep` verification.
//!
//! `dsig_field::Duplex` (`BinTranscript`) is an unframed word duplex over 12-round `Keccak-p[1600]`
//! (`DUPLEX_BLOCK = 16` data words, `DUPLEX_RATE = 17` rate words, 8 capacity words `17..25`):
//! - Each permutation call `p in 0..T_calls` absorbs `k_p in 0..=16` message words `sigma_p` into
//!   state words `0..k_p`, XORs `DOMAIN_DUPLEX = 0x30` into word `k_p` and `0x80 << 56` into word
//!   `16`, permutes, and exposes up to `17` squeezed words `Output[p][0..used_p]` (`used_p in 0..=17`,
//!   with `used_p = 0` for intermediate full-block absorbs and `align()` calls).
//! - Consecutive calls chain capacity words `Input[0][17..25] == 0` and
//!   `Input[p][17..25] == Output[p - 1][17..25]` (enforced by two `LinkRangeRule`s).
//!
//! Defining `M[p][w] = Input[p][w] ^ (if p > 0 { Output[p - 1][w] } else { 0 })` for `w in 0..17`,
//! the entire duplex absorb schedule (data words, zero-padding gaps, `DOMAIN_DUPLEX = 0x30`, and
//! `0x80 << 56` top-byte padding) reduces with error `<= 16 * T_calls / 2^320` to ONE bivariate
//! polynomial identity over `(zeta, eta) in GF(2^320)^2`:
//!
//! ```text
//! sum_{p=0}^{T_calls-1} z16^p * (sum_{w=0}^{15} zeta^w * M[p][w] ^ eta * M[p][16])
//!   ^ sum_{wit_span} ... ^ sum_{const_words_table} ...
//!   == C_const(zeta)
//!      ^ GF2_64(0x80 << 56) * eta * sum_{p=0}^{T_calls-1} z16^p
//!      ^ GF2_64(0x30) * (sum_{p: k_p < 16} zeta^{16*p + k_p} ^ eta * sum_{p: k_p == 16} z16^p)
//! ```
//!
//! where `z16 = zeta^16` and every 64-bit word embeds linearly into `GF(2^64) ⊂ GF(2^320)`. Because
//! data words occupy contiguous offsets `16*p + w` (`w in 0..16`), every multi-block witness or
//! constant absorb remains strictly contiguous in stream word offsets!


use crate::weight_sink::WeightSink;
use std::collections::BTreeMap;

use dsig_binfield::poly::{eq_at_index, eq_table};
use dsig_binfield::transcript::FORMAT_WORD;
use dsig_binfield::{BinExt, GF2_64};
use dsig_field::duplex::{DUPLEX_BLOCK, DUPLEX_RATE};
use dsig_field::keccak::{DOMAIN_DUPLEX, State, keccak_p12};
use dsig_slab::{Layout, SegId};

use crate::structured::tilde_beta_gf64;

/// Message words per duplex call (`16`).
pub const BLOCK_WORDS: usize = DUPLEX_BLOCK;
/// Rate in 64-bit words (`17`, 136 bytes).
pub const RATE_WORDS: usize = DUPLEX_RATE;
/// Capacity in 64-bit words (`8`, words `17..25`).
pub const CAP_WORDS: usize = 8;
/// Top padding word XORed into word 16 of every duplex call (`0x80 << 56`).
pub const PAD_TOP_WORD: u64 = 0x80u64 << 56;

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
    if base == 0 && count == lim {
        let mut acc = BinExt::ONE;
        let mut rp = r;
        for &ru in rho {
            acc *= (BinExt::ONE ^ ru) ^ (ru * rp);
            rp = rp.square();
        }
        return acc;
    }
    let mut cur = base;
    let end = base + count;
    let mut r_pow = BinExt::ONE;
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

/// Pack `bytes` into zero-padded little-endian `u64` words (no length prefix).
fn pack_le_words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks(8)
        .map(|chunk| {
            let mut buf = [0u8; 8];
            buf[..chunk.len()].copy_from_slice(chunk);
            u64::from_le_bytes(buf)
        })
        .collect()
}

/// Static description of one strided witness slice absorbed into the word duplex.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WitnessSpan {
    /// Starting word offset `16 * p + w` in the continuous duplex data-word stream.
    pub stream_word_offset: usize,
    /// Segment containing the witness words.
    pub seg: SegId,
    /// Starting word index inside `seg`.
    pub base_word: usize,
    /// Word stride between consecutive lanes (`0` if `count == 1`; power of two if `count > 1`).
    pub stride_words: usize,
    /// Number of lanes (`>= 1`).
    pub count: usize,
    /// Stream word stride between consecutive lanes (`0` if `count == 1`).
    pub stream_word_stride: usize,
    /// Layout of words absorbed per lane.
    pub elem_kind: WitnessElemKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessElemKind {
    /// `num_words` contiguous `u64` words.
    RawWords { num_words: usize },
    /// `num_exts` consecutive 512-bit `BinExt` slots (each 8 words, reading limbs `0..5`).
    BinExtSlots { num_exts: usize },
}

impl WitnessSpan {
    #[inline]
    pub fn words_per_lane(&self) -> usize {
        match self.elem_kind {
            WitnessElemKind::RawWords { num_words } => num_words,
            WitnessElemKind::BinExtSlots { num_exts } => num_exts * 5,
        }
    }

    pub fn validate(&self, layout: &Layout) -> bool {
        let Some(sr) = layout.segments().get(self.seg.0).map(|_| layout.word_range(self.seg)) else {
            return false;
        };
        if self.count == 0 || (self.count > 1 && !self.stride_words.is_power_of_two()) {
            return false;
        }
        let span_words = match self.elem_kind {
            WitnessElemKind::RawWords { num_words } => {
                if num_words == 0 {
                    return false;
                }
                num_words
            }
            WitnessElemKind::BinExtSlots { num_exts } => {
                if num_exts == 0 {
                    return false;
                }
                let Some(w) = (num_exts - 1).checked_mul(8).and_then(|v| v.checked_add(5)) else {
                    return false;
                };
                w
            }
        };
        if (self.count - 1)
            .checked_mul(self.stream_word_stride)
            .and_then(|d| self.stream_word_offset.checked_add(d))
            .and_then(|v| v.checked_add(self.words_per_lane()))
            .is_none()
        {
            return false;
        }
        let Some(last) = sr
            .start
            .checked_add(self.base_word)
            .and_then(|v| v.checked_add((self.count - 1).checked_mul(self.stride_words)?))
            .and_then(|v| v.checked_add(span_words))
        else {
            return false;
        };
        last <= sr.end
    }

    /// Accumulate this span's `GF2_64` bit weights into `w_table` (`1 << layout.bit_vars()`).
    pub fn accumulate_weights(&self, layout: &Layout, scale: BinExt, zeta: BinExt, w_table: &mut (impl WeightSink + ?Sized)) {
        if scale == BinExt::ZERO || self.count == 0 {
            return;
        }
        w_table.add_gf64_product(|add| self.emit_words(layout, scale, zeta, add));
    }

    fn emit_words(&self, layout: &Layout, scale: BinExt, zeta: BinExt, add: &mut dyn FnMut(&[usize], BinExt)) {
        let seg_start = layout.word_range(self.seg).start;
        let z_off0 = scale * pow_ext(zeta, self.stream_word_offset as u64);
        let z_step = if self.count > 1 { pow_ext(zeta, self.stream_word_stride as u64) } else { BinExt::ONE };
        let mut z_lane = z_off0;
        for l in 0..self.count {
            let lane_w = seg_start + self.base_word + l * self.stride_words;
            match self.elem_kind {
                WitnessElemKind::RawWords { num_words } => {
                    let mut zw = z_lane;
                    for w_off in 0..num_words {
                        add(&[lane_w + w_off], zw);
                        zw *= zeta;
                    }
                }
                WitnessElemKind::BinExtSlots { num_exts } => {
                    let mut zw = z_lane;
                    for e in 0..num_exts {
                        for limb in 0..5 {
                            add(&[lane_w + e * 8 + limb], zw);
                            zw *= zeta;
                        }
                    }
                }
            }
            z_lane *= z_step;
        }
    }

    /// Analytical word-level multilinear weight at `rho_hi = &rho[6..]` (caller multiplies by `scale * tilde_beta_gf64(0, &rho[..6])`).
    pub fn eval_word_weight(
        &self,
        layout: &Layout,
        zeta: BinExt,
        z5: BinExt,
        limb5_factor: BinExt,
        rho_hi: &[BinExt],
    ) -> BinExt {
        if self.count == 0 {
            return BinExt::ZERO;
        }
        let seg_start = layout.word_range(self.seg).start;
        let base_g0 = seg_start + self.base_word;
        let z_off0 = pow_ext(zeta, self.stream_word_offset as u64);
        let z_step = if self.count > 1 { pow_ext(zeta, self.stream_word_stride as u64) } else { BinExt::ONE };
        let sl = if self.count > 1 {
            debug_assert!(self.stride_words.is_power_of_two(), "witness span stride must be power of two");
            self.stride_words.trailing_zeros() as usize
        } else {
            0
        };

        match self.elem_kind {
            WitnessElemKind::RawWords { num_words } => {
                if self.count == 1 {
                    return z_off0 * geom_range_weight(zeta, rho_hi, base_g0, num_words);
                }
                let low_mask = (1usize << sl) - 1;
                let mut acc = BinExt::ZERO;
                let mut zw = z_off0;
                for w_off in 0..num_words {
                    let bg = base_g0 + w_off;
                    let w_g = eq_at_index(&rho_hi[..sl], bg & low_mask)
                        * geom_range_weight(z_step, &rho_hi[sl..], bg >> sl, self.count);
                    acc ^= zw * w_g;
                    zw *= zeta;
                }
                acc
            }
            WitnessElemKind::BinExtSlots { num_exts } => {
                if (base_g0 & 7) == 0 && (self.count == 1 || sl >= 3) {
                    if self.count == 1 {
                        return z_off0 * limb5_factor * geom_range_weight(z5, &rho_hi[3..], base_g0 >> 3, num_exts);
                    }
                    let sl_s = sl - 3;
                    let low_s_mask = (1usize << sl_s) - 1;
                    let mut acc = BinExt::ZERO;
                    let mut ze = z_off0 * limb5_factor;
                    for e in 0..num_exts {
                        let slot_g = (base_g0 >> 3) + e;
                        let low_s = eq_at_index(&rho_hi[3..3 + sl_s], slot_g & low_s_mask);
                        let g = geom_range_weight(z_step, &rho_hi[sl..], slot_g >> sl_s, self.count);
                        acc ^= ze * low_s * g;
                        ze *= z5;
                    }
                    return acc;
                }
                // Unaligned fallback.
                let low_mask = (1usize << sl) - 1;
                let mut acc = BinExt::ZERO;
                let mut zw = z_off0;
                for e in 0..num_exts {
                    for limb in 0..5 {
                        let bg = base_g0 + e * 8 + limb;
                        let w_g = if self.count == 1 {
                            eq_at_index(rho_hi, bg)
                        } else {
                            eq_at_index(&rho_hi[..sl], bg & low_mask)
                                * geom_range_weight(z_step, &rho_hi[sl..], bg >> sl, self.count)
                        };
                        acc ^= zw * w_g;
                        zw *= zeta;
                    }
                }
                acc
            }
        }
    }
}

/// Recorded permutation trace & metadata from executing a word-duplex [`BinTranscript`].
#[derive(Clone, Debug)]
pub struct RecordedTranscript {
    /// `T_calls` duplex permutation inputs (`S_KECCAK[0..T_calls]`).
    pub call_inputs: Vec<State>,
    /// `T_calls` duplex permutation outputs (`S_KECCAK[0..T_calls]`).
    pub call_outputs: Vec<State>,
    /// Number of absorbed message words `k_p in 0..=16` per call `p in 0..T_calls`.
    pub call_k_words: Vec<usize>,
    /// Number of squeezed rate words `used_p in 0..=17` per call `p in 0..T_calls`.
    pub call_used_words: Vec<usize>,
    /// All constant word runs `(stream_word_offset, words)`.
    pub const_runs: Vec<(usize, Vec<u64>)>,
    /// All witness spans recorded during execution.
    pub witness_spans: Vec<WitnessSpan>,
    /// Calls that begin a new duplex from the zero state ([`TranscriptRecorder::restart`]).
    pub restarts: Vec<usize>,
}

/// Deterministic recorder mirroring `dsig_field::Duplex` (`BinTranscript`) word-for-word.
pub struct TranscriptRecorder {
    state: State,
    pending: [u64; BLOCK_WORDS],
    len: usize,
    squeezing: bool,
    pos: usize,
    call_inputs: Vec<State>,
    call_outputs: Vec<State>,
    call_k_words: Vec<usize>,
    call_used_words: Vec<usize>,
    total_squeezed_words: usize,
    const_runs: Vec<(usize, Vec<u64>)>,
    witness_spans: Vec<WitnessSpan>,
    restarts: Vec<usize>,
}

impl TranscriptRecorder {
    /// Mirror `BinTranscript::new(context)` (`FORMAT_WORD`, then `absorb_bytes(context)`).
    pub fn new(context: &[u8]) -> Self {
        let mut r = Self::from_aligned_state([0; 25]);
        r.absorb_const_word(FORMAT_WORD);
        r.absorb_const_header(context);
        r
    }

    /// Continue from a duplex boundary after align(). The caller must
    /// constrain all 25 incoming words, including rate word 16.
    pub fn from_aligned_state(state: State) -> Self {
        Self {
            state,
            pending: [0u64; BLOCK_WORDS],
            len: 0,
            squeezing: false,
            pos: 0,
            call_inputs: Vec::new(),
            call_outputs: Vec::new(),
            call_k_words: Vec::new(),
            call_used_words: Vec::new(),
            total_squeezed_words: 0,
            const_runs: Vec::new(),
            witness_spans: Vec::new(),
            restarts: Vec::new(),
        }
    }

    /// Close this duplex and go on from the zero state, with nothing absorbed: for a stream that has its format word and
    /// its context itself.
    pub(crate) fn restart_bare(&mut self) {
        self.align();
        if !self.call_inputs.is_empty() {
            self.restarts.push(self.call_inputs.len());
        }
        self.state = [0; 25];
    }

    /// Close this duplex and record `BinTranscript::new(context)` on the
    /// same tape: the next call starts from the zero state. Call
    /// positions and stream offsets keep counting across the restart.
    pub fn restart(&mut self, context: &[u8]) {
        self.restart_bare();
        self.absorb_const_word(FORMAT_WORD);
        self.absorb_const_header(context);
    }

    /// Execute one duplex permutation `call(&self.pending[..k])`.
    fn run_call(&mut self, k: usize) {
        debug_assert!(k <= BLOCK_WORDS);
        for w in 0..k {
            self.state[w] ^= self.pending[w];
        }
        self.state[k] ^= DOMAIN_DUPLEX as u64;
        self.state[BLOCK_WORDS] ^= PAD_TOP_WORD;
        self.call_inputs.push(self.state);
        keccak_p12(&mut self.state);
        self.call_outputs.push(self.state);
        self.call_k_words.push(k);
        self.call_used_words.push(0);
    }

    /// Stream word index `16 * p + w` where the next absorbed word will land.
    #[inline]
    fn next_stream_word_offset(&self) -> usize {
        let p = self.call_inputs.len();
        if self.squeezing { 16 * p } else { 16 * p + self.len }
    }

    #[inline]
    fn push_raw_word(&mut self, w: u64) {
        if self.squeezing {
            self.squeezing = false;
            self.len = 0;
        }
        if self.len == BLOCK_WORDS {
            self.run_call(BLOCK_WORDS);
            self.len = 0;
        }
        self.pending[self.len] = w;
        self.len += 1;
    }

    fn push_raw_words(&mut self, words: &[u64]) {
        for &w in words {
            self.push_raw_word(w);
        }
    }

    /// Record one or more public constant words (no-op if `words.is_empty()`).
    pub fn absorb_const_words(&mut self, words: &[u64]) {
        if words.is_empty() {
            return;
        }
        let off = self.next_stream_word_offset();
        if let Some((last_off, last_vec)) = self.const_runs.last_mut() {
            if *last_off + last_vec.len() == off {
                last_vec.extend_from_slice(words);
                self.push_raw_words(words);
                return;
            }
        }
        self.const_runs.push((off, words.to_vec()));
        self.push_raw_words(words);
    }

    /// Mirror `BinTranscript::absorb_word` for a public constant word.
    #[inline]
    pub fn absorb_const_word(&mut self, w: u64) {
        self.absorb_const_words(&[w]);
    }

    /// Mirror `BinTranscript::absorb_count` for a public constant count.
    #[inline]
    pub fn absorb_const_count(&mut self, n: usize) {
        self.absorb_const_word(n as u64);
    }

    /// Mirror `BinTranscript::absorb_small` for public constant small parameters.
    pub fn absorb_const_small(&mut self, params: &[u8]) {
        if params.is_empty() {
            return;
        }
        let words: Vec<u64> = params.iter().map(|&b| b as u64).collect();
        self.absorb_const_words(&words);
    }

    /// Mirror `BinTranscript::absorb_header` (`Duplex::absorb_bytes`) for a constant byte string.
    pub fn absorb_const_header(&mut self, bytes: &[u8]) {
        let mut words = Vec::with_capacity(1 + bytes.len().div_ceil(8));
        words.push(bytes.len() as u64);
        words.extend(pack_le_words(bytes));
        self.absorb_const_words(&words);
    }

    /// Mirror `BinTranscript::absorb_digest32` for a constant 32-byte digest (4 words).
    pub fn absorb_const_digest32(&mut self, digest: &[u8; 32]) {
        self.absorb_const_words(&pack_le_words(digest));
    }

    /// Mirror `BinTranscript::absorb_digest` for a constant 48-byte digest (6 words).
    pub fn absorb_const_digest(&mut self, digest: &[u8; 48]) {
        self.absorb_const_words(&pack_le_words(digest));
    }

    /// Mirror `BinTranscript::absorb_app_digest` for a constant 50-byte digest (7 words, zero-padded).
    pub fn absorb_const_app_digest(&mut self, digest: &[u8; 50]) {
        self.absorb_const_words(&pack_le_words(digest));
    }

    /// Mirror `BinTranscript::absorb_ext` for public constant `BinExt` elements (5 limbs each).
    pub fn absorb_const_exts(&mut self, values: &[BinExt]) {
        if values.is_empty() {
            return;
        }
        let mut words = Vec::with_capacity(values.len() * 5);
        for v in values {
            for limb in &v.0 {
                words.push(limb.0);
            }
        }
        self.absorb_const_words(&words);
    }

    /// Record absorbed witness `u64` words at `(seg, base_word)`.
    pub fn absorb_witness_words(&mut self, seg: SegId, base_word: usize, words: &[u64]) {
        if words.is_empty() {
            return;
        }
        let off = self.next_stream_word_offset();
        self.witness_spans.push(WitnessSpan {
            stream_word_offset: off,
            seg,
            base_word,
            stride_words: 0,
            count: 1,
            stream_word_stride: 0,
            elem_kind: WitnessElemKind::RawWords { num_words: words.len() },
        });
        self.push_raw_words(words);
    }

    /// Record absorbed witness `BinExt` values stored in consecutive 512-bit slots at `(seg, base_word)`.
    pub fn absorb_witness_exts(&mut self, seg: SegId, base_word: usize, values: &[BinExt]) {
        if values.is_empty() {
            return;
        }
        let off = self.next_stream_word_offset();
        self.witness_spans.push(WitnessSpan {
            stream_word_offset: off,
            seg,
            base_word,
            stride_words: 0,
            count: 1,
            stream_word_stride: 0,
            elem_kind: WitnessElemKind::BinExtSlots { num_exts: values.len() },
        });
        for v in values {
            for limb in &v.0 {
                self.push_raw_word(limb.0);
            }
        }
    }

    /// Mirror `BinTranscript::align()` (`Duplex::align()`): flush pending words if absorbing and non-empty.
    pub fn align(&mut self) {
        if !self.squeezing && self.len > 0 {
            self.run_call(self.len);
        }
        self.squeezing = false;
        self.len = 0;
        self.pos = 0;
    }

    /// Keep recording on the same duplex after a protocol alignment.
    /// The count locates the exact permutation that supplied this state.
    pub(crate) fn checkpoint(&mut self) -> (State, usize) {
        self.align();
        (self.state, self.call_outputs.len())
    }

    /// The duplex this recorder mirrors, as [`dsig_field::Duplex::export`] writes it: a
    /// `BinTranscript` from these words continues the recorded schedule exactly.
    pub(crate) fn duplex_words(&self) -> [u64; 44] {
        let mut out = [0u64; 44];
        out[..25].copy_from_slice(&self.state);
        out[25..41].copy_from_slice(&self.pending);
        out[41] = self.len as u64;
        out[42] = u64::from(self.squeezing);
        out[43] = self.pos as u64;
        out
    }

    /// Permutation calls recorded so far.
    pub(crate) fn calls(&self) -> usize {
        self.call_inputs.len()
    }

    /// Total 64-bit words squeezed so far across all calls (current global squeeze word index).
    #[inline]
    pub fn squeezed_words(&self) -> usize {
        self.total_squeezed_words
    }

    /// Mirror `BinTranscript::draw_word()`, returning `(value, call_idx, word_in_rate)`.
    pub fn draw_word(&mut self) -> (u64, usize, usize) {
        if !self.squeezing {
            let k = self.len;
            self.run_call(k);
            self.len = 0;
            self.squeezing = true;
            self.pos = 0;
        } else if self.pos == RATE_WORDS {
            self.run_call(0);
            self.pos = 0;
        }
        let w_idx = self.pos;
        let val = self.state[w_idx];
        self.pos += 1;
        let call_idx = self.call_inputs.len() - 1;
        debug_assert_eq!(self.call_used_words[call_idx], w_idx);
        self.call_used_words[call_idx] += 1;
        self.total_squeezed_words += 1;
        (val, call_idx, w_idx)
    }

    /// Mirror `BinTranscript::challenge_ext()`, returning `(val, [(call_idx, word_in_rate); 5])`.
    pub fn challenge_ext(&mut self) -> (BinExt, [(usize, usize); 5]) {
        let mut limbs = [GF2_64::ZERO; 5];
        let mut locs = [(0usize, 0usize); 5];
        for k in 0..5 {
            let (v, c, w) = self.draw_word();
            limbs[k] = GF2_64(v);
            locs[k] = (c, w);
        }
        (BinExt(limbs), locs)
    }

    pub fn challenge_exts(&mut self, count: usize) -> Vec<(BinExt, [(usize, usize); 5])> {
        (0..count).map(|_| self.challenge_ext()).collect()
    }

    pub fn challenge_index(&mut self, bits: usize) -> (usize, usize, usize) {
        let (v, c, w) = self.draw_word();
        let idx = if bits == 0 { 0 } else { (v & ((1u64 << bits) - 1)) as usize };
        (idx, c, w)
    }

    /// Finalize recording and return the complete trace.
    ///
    /// Every absorbed word must have entered a duplex call (via `draw_word` or `align`).
    pub fn finish(self) -> RecordedTranscript {
        assert!(
            self.squeezing || self.len == 0,
            "TranscriptRecorder::finish called with {} un-permuted pending words (call draw or align first)",
            self.len
        );
        RecordedTranscript {
            call_inputs: self.call_inputs,
            call_outputs: self.call_outputs,
            call_k_words: self.call_k_words,
            call_used_words: self.call_used_words,
            const_runs: self.const_runs,
            witness_spans: self.witness_spans,
            restarts: self.restarts,
        }
    }
}

/// Coalesced arithmetic progression of duplex calls sharing identical `k_words in 0..=16`:
/// calls `p_start + t * p_stride` for `t in 0..count`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PadRun {
    pub p_start: usize,
    /// Call stride (`0` when `count == 1`).
    pub p_stride: usize,
    pub count: usize,
    pub k_words: usize,
}

/// Regular-stride constant word run coalesced from `const_runs`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstWordSpan {
    pub offset: usize,
    pub word_stride: usize,
    pub count: usize,
    pub words: Vec<u64>,
}

/// One distinct constant word slice packed into a committed `P_PROG`-pinned table segment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstWordsEntry {
    /// Word offset relative to [`ConstWordsTable::base_word`].
    pub word_offset: usize,
    /// Exact word length of this constant slice.
    pub word_len: usize,
    /// Coalesced `(stream_word_offset, word_stride, count)` occurrences in the absorb stream.
    pub occurrences: Vec<(usize, usize, usize)>,
}

/// Committed table region holding all distinct constant word slices of a transcript (hash-pinned
/// into `step_vk_digest` by `P_PROG`), moving constant-word evaluation from the public RHS into
/// the committed inner sumcheck LHS.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ConstWordsTable {
    pub seg: SegId,
    /// Must be `2^block_bits`-aligned inside `seg`.
    pub base_word: usize,
    pub block_bits: usize,
    pub total_words: usize,
    pub entries: Vec<ConstWordsEntry>,
}

impl ConstWordsTable {
    /// Deduplicate `const_runs` into a compact `16`-word-padded word array (`<= 2^block_bits` words)
    /// and its static [`ConstWordsTable`] descriptor.
    pub fn from_const_runs(
        seg: SegId,
        base_word: usize,
        block_bits: usize,
        const_runs: &[(usize, Vec<u64>)],
    ) -> (Self, Vec<u64>) {
        assert!(base_word.is_multiple_of(1usize << block_bits), "ConstWordsTable base_word must be 2^block_bits aligned");
        let spans = TranscriptCheckSpec::coalesce_const_runs(const_runs);
        let mut by_words: BTreeMap<&[u64], Vec<(usize, usize, usize)>> = BTreeMap::new();
        for sp in &spans {
            by_words.entry(sp.words.as_slice()).or_default().push((sp.offset, sp.word_stride, sp.count));
        }
        let mut words: Vec<u64> = Vec::new();
        let mut entries: Vec<ConstWordsEntry> = Vec::with_capacity(by_words.len());
        for (slice, occurrences) in by_words {
            let word_offset = words.len();
            words.extend_from_slice(slice);
            entries.push(ConstWordsEntry { word_offset, word_len: slice.len(), occurrences });
        }
        let padded_len = words.len().next_multiple_of(16);
        words.resize(padded_len, 0);
        assert!(
            words.len() <= (1usize << block_bits),
            "ConstWordsTable overflow: {} > {}",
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
        if self.block_bits > 16 {
            return false;
        }
        let block = 1usize << self.block_bits;
        let Some(end) = sr
            .start
            .checked_add(self.base_word)
            .and_then(|v| v.checked_add(self.total_words))
        else {
            return false;
        };
        if !self.base_word.is_multiple_of(block) || self.total_words > block || end > sr.end {
            return false;
        }
        for e in &self.entries {
            if e.word_len == 0
                || e.word_offset
                    .checked_add(e.word_len)
                    .is_none_or(|e_end| e_end > self.total_words)
            {
                return false;
            }
            for &(off, st, cnt) in &e.occurrences {
                if cnt == 0
                    || (cnt > 1 && st == 0)
                    || (cnt - 1)
                        .checked_mul(st)
                        .and_then(|d| off.checked_add(d))
                        .and_then(|v| v.checked_add(e.word_len))
                        .is_none()
                {
                    return false;
                }
            }
        }
        true
    }

    pub fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(b"dsig-recursion/const-words-table/v2");
        for x in [self.seg.0, self.base_word, self.block_bits, self.total_words, self.entries.len()] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        for e in &self.entries {
            for x in [e.word_offset, e.word_len, e.occurrences.len()] {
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

/// Static specification of a word-duplex [`BinTranscript`] check inside `UnifiedStepCo`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TranscriptCheckSpec {
    pub keccak_seg: SegId,
    /// Total number of duplex permutations `T_calls` (`S_KECCAK[0..T_calls]`).
    pub t_calls: usize,
    /// Coalesced padding-position runs partitioning `0..T_calls` by `k_p in 0..=16`.
    pub pad_runs: Vec<PadRun>,
    /// Public constant word runs (empty when `const_words_table.is_some()`).
    pub const_runs: Vec<(usize, Vec<u64>)>,
    /// Optional `P_PROG`-pinned constant-word table in a committed segment.
    pub const_words_table: Option<ConstWordsTable>,
    /// Coalesced witness spans absorbed into the duplex stream.
    pub witness_spans: Vec<WitnessSpan>,
    /// Calls, strictly increasing in `1..T_calls`, that begin a new duplex
    /// from the zero state, as call 0 does: their input is not chained to
    /// the previous call's output. One tape then replays several
    /// independent transcripts.
    pub restarts: Vec<usize>,
}

impl TranscriptCheckSpec {
    /// Whether call `p` starts from the zero state.
    pub fn starts_fresh(&self, p: usize) -> bool {
        p == 0 || self.restarts.binary_search(&p).is_ok()
    }

    /// Coalesce per-call `k_p in 0..=16` into arithmetic-progression [`PadRun`]s (window 4 handles
    /// single-call rounds, 2-call fold rounds, 3-call and 4-call multi-block rounds).
    pub fn coalesce_pad_runs(call_k_words: &[usize]) -> Vec<PadRun> {
        let mut out: Vec<PadRun> = Vec::new();
        for (p, &k) in call_k_words.iter().enumerate() {
            debug_assert!(k <= BLOCK_WORDS);
            let mut merged = false;
            let start = out.len().saturating_sub(4);
            for cand in out[start..].iter_mut().rev() {
                if cand.k_words == k {
                    if cand.count == 1 && p > cand.p_start && p - cand.p_start <= 4 {
                        cand.p_stride = p - cand.p_start;
                        cand.count = 2;
                        merged = true;
                        break;
                    } else if cand.count > 1 && p == cand.p_start + cand.count * cand.p_stride {
                        cand.count += 1;
                        merged = true;
                        break;
                    }
                }
            }
            if !merged {
                out.push(PadRun { p_start: p, p_stride: 0, count: 1, k_words: k });
            }
        }
        out
    }

    /// Merge regular constant runs with identical `words` and constant word stride (window 4).
    pub fn coalesce_const_runs(runs: &[(usize, Vec<u64>)]) -> Vec<ConstWordSpan> {
        let mut out: Vec<ConstWordSpan> = Vec::new();
        for (off, words) in runs {
            if words.is_empty() {
                continue;
            }
            let mut merged = false;
            let start = out.len().saturating_sub(4);
            for cand in out[start..].iter_mut().rev() {
                if cand.words == *words {
                    if cand.count == 1 && *off > cand.offset {
                        cand.word_stride = *off - cand.offset;
                        cand.count = 2;
                        merged = true;
                        break;
                    } else if cand.count > 1 && *off == cand.offset + cand.count * cand.word_stride {
                        cand.count += 1;
                        merged = true;
                        break;
                    }
                }
            }
            if !merged {
                out.push(ConstWordSpan { offset: *off, word_stride: 0, count: 1, words: words.clone() });
            }
        }
        out
    }

    /// Merge adjacent (or interleaved within a window of 4) regular [`WitnessSpan`]s with identical
    /// `(seg, elem_kind, stride_words, stream_word_stride)` into single geometric-series spans.
    pub fn coalesce_spans(spans: &[WitnessSpan]) -> Vec<WitnessSpan> {
        let mut out: Vec<WitnessSpan> = Vec::new();
        for sp in spans {
            let mut merged = false;
            if sp.count == 1 {
                let start = out.len().saturating_sub(4);
                for cand in out[start..].iter_mut().rev() {
                    if cand.seg == sp.seg && cand.elem_kind == sp.elem_kind {
                        if cand.count == 1 {
                            if sp.base_word > cand.base_word && sp.stream_word_offset > cand.stream_word_offset {
                                let ws = sp.base_word - cand.base_word;
                                if ws.is_power_of_two() {
                                    cand.stride_words = ws;
                                    cand.stream_word_stride = sp.stream_word_offset - cand.stream_word_offset;
                                    cand.count = 2;
                                    merged = true;
                                    break;
                                }
                            }
                        } else if sp.base_word == cand.base_word + cand.count * cand.stride_words
                            && sp.stream_word_offset == cand.stream_word_offset + cand.count * cand.stream_word_stride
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

    pub fn validate(&self, layout: &Layout) -> bool {
        let Some(k_seg) = layout.segments().get(self.keccak_seg.0) else {
            return false;
        };
        if k_seg.vars < 13 || k_seg.vars - 12 >= usize::BITS as usize {
            return false;
        }
        let max_k = 1usize << (k_seg.vars - 12);
        if self.t_calls > max_k {
            return false;
        }
        for r in &self.pad_runs {
            if r.count == 0 || r.k_words > BLOCK_WORDS || (r.count > 1 && r.p_stride == 0) {
                return false;
            }
            let Some(last_p) = (r.count - 1)
                .checked_mul(r.p_stride)
                .and_then(|d| r.p_start.checked_add(d))
            else {
                return false;
            };
            if last_p >= self.t_calls {
                return false;
            }
        }
        if let Some(ct) = &self.const_words_table {
            if !self.const_runs.is_empty() || !ct.validate(layout) {
                return false;
            }
        }
        if self.restarts.first().is_some_and(|&p| p == 0)
            || self.restarts.last().is_some_and(|&p| p >= self.t_calls)
            || self.restarts.windows(2).any(|w| w[0] >= w[1])
        {
            return false;
        }
        self.witness_spans.iter().all(|sp| sp.validate(layout))
    }

    pub fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(b"dsig-recursion/transcript-check/v2");
        for x in [
            self.keccak_seg.0,
            self.t_calls,
            self.pad_runs.len(),
            self.const_runs.len(),
            self.witness_spans.len(),
        ] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        for r in &self.pad_runs {
            for x in [r.p_start, r.p_stride, r.count, r.k_words] {
                out.extend_from_slice(&(x as u64).to_le_bytes());
            }
        }
        for (off, words) in &self.const_runs {
            out.extend_from_slice(&(*off as u64).to_le_bytes());
            out.extend_from_slice(&(words.len() as u64).to_le_bytes());
            for &w in words {
                out.extend_from_slice(&w.to_le_bytes());
            }
        }
        match &self.const_words_table {
            None => out.push(0),
            Some(ct) => {
                out.push(1);
                ct.append_digest_bytes(out);
            }
        }
        for sp in &self.witness_spans {
            let (kind_tag, kind_n) = match sp.elem_kind {
                WitnessElemKind::RawWords { num_words } => (0usize, num_words),
                WitnessElemKind::BinExtSlots { num_exts } => (1usize, num_exts),
            };
            for x in [
                sp.stream_word_offset,
                sp.seg.0,
                sp.base_word,
                sp.stride_words,
                sp.count,
                sp.stream_word_stride,
                kind_tag,
                kind_n,
            ] {
                out.extend_from_slice(&(x as u64).to_le_bytes());
            }
        }
        // A single duplex keeps the digest it had before restarts existed.
        if !self.restarts.is_empty() {
            out.extend_from_slice(b"restarts");
            out.extend_from_slice(&(self.restarts.len() as u64).to_le_bytes());
            for &p in &self.restarts {
                out.extend_from_slice(&(p as u64).to_le_bytes());
            }
        }
    }

    /// Evaluate the exact public RHS target: `C_const(zeta) ^ C_pad(zeta, eta)`.
    pub fn eval_public_target(&self, zeta: BinExt, eta: BinExt) -> BinExt {
        let mut c_const = BinExt::ZERO;
        if self.const_words_table.is_none() {
            for (off, words) in &self.const_runs {
                let mut zw = pow_ext(zeta, *off as u64);
                for &w in words {
                    if w != 0 {
                        c_const ^= zw.mul_gf64(GF2_64(w));
                    }
                    zw *= zeta;
                }
            }
        } else {
            debug_assert!(self.const_runs.is_empty(), "const_runs must be empty when const_words_table is used");
        }
        let z16 = pow_ext(zeta, 16);
        let top_sum = (eta * geom_sum_ext(z16, self.t_calls)).mul_gf64(GF2_64(PAD_TOP_WORD));
        let mut dom_lo = BinExt::ZERO;
        let mut dom_hi = BinExt::ZERO;
        for r in &self.pad_runs {
            let g = if r.count == 1 {
                BinExt::ONE
            } else {
                geom_sum_ext(pow_ext(z16, r.p_stride as u64), r.count)
            };
            if r.k_words < BLOCK_WORDS {
                dom_lo ^= pow_ext(zeta, (16 * r.p_start + r.k_words) as u64) * g;
            } else {
                dom_hi ^= pow_ext(z16, r.p_start as u64) * g;
            }
        }
        let dom_sum = (dom_lo ^ (eta * dom_hi)).mul_gf64(GF2_64(DOMAIN_DUPLEX as u64));
        c_const ^ top_sum ^ dom_sum
    }

    /// Accumulate all bit weights of this word-duplex identity into `w_table` (`1 << layout.bit_vars()`).
    pub fn accumulate_weights(
        &self,
        layout: &Layout,
        scale: BinExt,
        zeta: BinExt,
        eta: BinExt,
        w_table: &mut (impl WeightSink + ?Sized),
    ) {
        if scale == BinExt::ZERO {
            return;
        }
        let k_start = layout.word_range(self.keccak_seg).start;
        let k_vars = layout.segment(self.keccak_seg).vars;
        let half_words = 1usize << (k_vars - 6 - 1);
        w_table.add_gf64_product(|add| {
            // Pair each input with its predecessor output under the same
            // coefficient. The initial state is zero. Word 16 uses eta
            // and consumes no extra power of zeta in the message stream.
            let mut zw = scale;
            for p in 0..self.t_calls {
                let input = k_start + p * 32;
                let fresh = self.starts_fresh(p);
                let mut pair = |i, coeff| {
                    if fresh {
                        add(&[input + i], coeff);
                    } else {
                        add(&[input + i, input + half_words - 32 + i], coeff);
                    }
                };
                let top = zw * eta;
                for w in 0..BLOCK_WORDS {
                    pair(w, zw);
                    zw *= zeta;
                }
                pair(BLOCK_WORDS, top);
            }

            // 2. Witness spans.
            for sp in &self.witness_spans {
                sp.emit_words(layout, scale, zeta, add);
            }

            // 3. Optional `P_PROG`-pinned `const_words_table`.
            if let Some(ct) = &self.const_words_table {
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
                    for w_off in 0..e.word_len {
                        add(&[c_start + e.word_offset + w_off], zw);
                        zw *= zeta;
                    }
                }
            }
        });
    }

    /// Analytical verifier evaluation of the word-duplex weight at `rho`.
    pub fn eval_weight(
        &self,
        layout: &Layout,
        scale: BinExt,
        zeta: BinExt,
        eta: BinExt,
        rho: &[BinExt],
    ) -> BinExt {
        if scale == BinExt::ZERO {
            return BinExt::ZERO;
        }
        let rho_lo = &rho[..6];
        let rho_hi = &rho[6..];
        let beta_gf64 = tilde_beta_gf64(0, rho_lo);

        let k_seg = layout.segment(self.keccak_seg);
        let k_vars = k_seg.vars;
        let log_k = (k_vars - 6) - 6;
        let k_sel_eq = eq_at_index(&rho[k_vars..], k_seg.offset >> k_vars);
        let rho_kw = &rho[6..11];
        let rho_kl = &rho[11..11 + log_k];
        let rho_kh = rho[11 + log_k];

        let eq_kw = eq_table(rho_kw);
        let z16 = pow_ext(zeta, 16);
        let z5 = pow_ext(zeta, 5);

        let mut block_w_sum = BinExt::ZERO;
        let mut zw = BinExt::ONE;
        for w in 0..BLOCK_WORDS {
            block_w_sum ^= zw * eq_kw[w];
            zw *= zeta;
        }
        let rate_w_sum = block_w_sum ^ (eta * eq_kw[BLOCK_WORDS]);

        let in_sel = k_sel_eq * (BinExt::ONE ^ rho_kh);
        let out_sel = k_sel_eq * rho_kh;
        let g_in = geom_range_weight(z16, rho_kl, 0, self.t_calls);
        // Output q pairs with input q + 1 under z16^(q + 1), except before
        // a call that starts from the zero state.
        let g_out = if self.t_calls > 1 {
            self.restarts.iter().fold(
                z16 * geom_range_weight(z16, rho_kl, 0, self.t_calls - 1),
                |g, &r| g ^ pow_ext(z16, r as u64) * eq_at_index(rho_kl, r - 1),
            )
        } else {
            BinExt::ZERO
        };
        let mut word_acc = rate_w_sum * ((in_sel * g_in) ^ (out_sel * g_out));

        // Shared 5-limb slot factor for `BinExtSlots` witness spans.
        let eq_limb3 = eq_table(&rho_hi[..3]);
        let mut limb5_factor = BinExt::ZERO;
        let mut zl = BinExt::ONE;
        for limb in 0..5usize {
            limb5_factor ^= zl * eq_limb3[limb];
            zl *= zeta;
        }

        for sp in &self.witness_spans {
            word_acc ^= sp.eval_word_weight(layout, zeta, z5, limb5_factor, rho_hi);
        }

        if let Some(ct) = &self.const_words_table {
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
                let entry_w = geom_range_weight(zeta, &rho_hi[..bb], e.word_offset, e.word_len);
                ct_acc ^= z_occ * entry_w;
            }
            word_acc ^= hi_blk * ct_acc;
        }

        scale * beta_gf64 * word_acc
    }
}

// ------------------------------------------------------------------------------------------------
// Polynomial Squeeze-Stream Binding (`SqueezeCheckSpec`): binds ALL squeezed challenges + queries
// from `S_KECCAK` outputs to destination slots in ONE random-evaluation identity (0 extra rounds!)
// ------------------------------------------------------------------------------------------------

/// Run of strided duplex calls `p_start + t * p_stride` (`t in 0..count`) each consuming `used_words`
/// (`1..=17`) 64-bit words sequentially from `Output[p][0..used_words]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SqueezeCallRun {
    pub p_start: usize,
    /// Power of two (`0` when `count == 1`).
    pub p_stride: usize,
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
/// `S_KECCAK Output[p][0..used_p]` directly to its destination witness word/slot.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SqueezeCheckSpec {
    pub keccak_seg: SegId,
    pub call_runs: Vec<SqueezeCallRun>,
    pub dst_spans: Vec<SqueezeDstSpan>,
}

impl SqueezeCheckSpec {
    /// Coalesce per-call `used_words` counts (`0..=17`) into power-of-two-strided constant-`used_words`
    /// runs, skipping calls with `used_words == 0`.
    pub fn coalesce_call_used(used_words: &[usize]) -> Vec<SqueezeCallRun> {
        let mut out: Vec<SqueezeCallRun> = Vec::new();
        let mut cur_off = 0usize;
        for (p, &uw) in used_words.iter().enumerate() {
            if uw == 0 {
                continue;
            }
            debug_assert!(uw <= RATE_WORDS);
            if let Some(last) = out.last_mut() {
                if last.used_words == uw {
                    if last.count == 1 && p > last.p_start {
                        let stride = p - last.p_start;
                        if stride.is_power_of_two() && stride <= 8 {
                            last.p_stride = stride;
                            last.count = 2;
                            cur_off += uw;
                            continue;
                        }
                    } else if last.count > 1 && p == last.p_start + last.count * last.p_stride {
                        last.count += 1;
                        cur_off += uw;
                        continue;
                    }
                }
            }
            out.push(SqueezeCallRun {
                p_start: p,
                p_stride: 0,
                count: 1,
                used_words: uw,
                sqz_word_offset: cur_off,
            });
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

    pub fn total_squeezed_words(&self) -> usize {
        self.call_runs
            .iter()
            .fold(0usize, |acc, r| acc.saturating_add(r.count.saturating_mul(r.used_words)))
    }

    pub fn validate(&self, layout: &Layout) -> bool {
        let Some(k_seg) = layout.segments().get(self.keccak_seg.0) else {
            return false;
        };
        if k_seg.vars < 13 || k_seg.vars - 12 >= usize::BITS as usize {
            return false;
        }
        let max_k = 1usize << (k_seg.vars - 12);
        let Some(max_total) = max_k.checked_mul(RATE_WORDS) else {
            return false;
        };
        let mut total = 0usize;
        for r in &self.call_runs {
            if r.count == 0
                || r.used_words == 0
                || r.used_words > RATE_WORDS
                || (r.count > 1 && (!r.p_stride.is_power_of_two() || r.p_stride > max_k))
            {
                return false;
            }
            let Some(last_p) = (r.count - 1)
                .checked_mul(r.p_stride)
                .and_then(|d| r.p_start.checked_add(d))
            else {
                return false;
            };
            if last_p >= max_k {
                return false;
            }
            let Some(run_words) = r.count.checked_mul(r.used_words) else {
                return false;
            };
            let Some(next_total) = total.checked_add(run_words) else {
                return false;
            };
            if next_total > max_total {
                return false;
            }
            total = next_total;
        }

        // Enforce that `call_runs` partition `0..total` with zero holes and zero overlaps.
        let mut lhs_seen = vec![false; total];
        for r in &self.call_runs {
            for t in 0..r.count {
                let Some(base) = t
                    .checked_mul(r.used_words)
                    .and_then(|d| r.sqz_word_offset.checked_add(d))
                else {
                    return false;
                };
                for w in 0..r.used_words {
                    let Some(idx) = base.checked_add(w) else {
                        return false;
                    };
                    if idx >= total || lhs_seen[idx] {
                        return false;
                    }
                    lhs_seen[idx] = true;
                }
            }
        }
        if lhs_seen.iter().any(|&seen| !seen) {
            return false;
        }

        // Enforce segment bounds and that `dst_spans` partition `0..total` with zero holes/overlaps.
        let mut rhs_seen = vec![false; total];
        let mut rhs_count = 0usize;
        for sp in &self.dst_spans {
            let Some(dr) = layout.segments().get(sp.seg.0).map(|_| layout.word_range(sp.seg)) else {
                return false;
            };
            if sp.elem_words == 0 || (sp.count > 1 && !sp.stride_words.is_power_of_two()) {
                return false;
            }
            if sp.count > 0 {
                let Some(last) = dr
                    .start
                    .checked_add(sp.base_word)
                    .and_then(|v| v.checked_add((sp.count - 1).checked_mul(sp.stride_words)?))
                    .and_then(|v| v.checked_add(sp.elem_words))
                else {
                    return false;
                };
                if last > dr.end {
                    return false;
                }
                let Some(span_words) = sp.count.checked_mul(sp.elem_words) else {
                    return false;
                };
                let Some(next_rhs) = rhs_count.checked_add(span_words) else {
                    return false;
                };
                if next_rhs > total {
                    return false;
                }
                rhs_count = next_rhs;
                for t in 0..sp.count {
                    let Some(base) = t
                        .checked_mul(sp.sqz_word_stride)
                        .and_then(|d| sp.sqz_word_offset.checked_add(d))
                    else {
                        return false;
                    };
                    for limb in 0..sp.elem_words {
                        let Some(idx) = base.checked_add(limb) else {
                            return false;
                        };
                        if idx >= total || rhs_seen[idx] {
                            return false;
                        }
                        rhs_seen[idx] = true;
                    }
                }
            }
        }
        rhs_count == total && rhs_seen.iter().all(|&seen| seen)
    }

    pub fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(b"dsig-recursion/squeeze-check/v2");
        for x in [self.keccak_seg.0, self.call_runs.len(), self.dst_spans.len()] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        for r in &self.call_runs {
            for x in [r.p_start, r.p_stride, r.count, r.used_words, r.sqz_word_offset] {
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

    /// Exact witness check verifying every squeezed word matches its destination word.
    pub fn check_witness(&self, layout: &Layout, words: &[u64]) -> Result<(), String> {
        let k_start = layout.word_range(self.keccak_seg).start;
        let k_vars = layout.segment(self.keccak_seg).vars;
        let half_words = 1usize << (k_vars - 6 - 1);
        let total = self.total_squeezed_words();
        let mut lhs = vec![0u64; total];
        let mut lhs_seen = vec![false; total];
        for r in &self.call_runs {
            for t in 0..r.count {
                let p = r.p_start + t * r.p_stride;
                let out_base = k_start + half_words + p * 32;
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

    pub fn accumulate_weights(&self, layout: &Layout, scale: BinExt, zeta_sqz: BinExt, w_table: &mut (impl WeightSink + ?Sized)) {
        if scale == BinExt::ZERO {
            return;
        }
        let k_start = layout.word_range(self.keccak_seg).start;
        let k_vars = layout.segment(self.keccak_seg).vars;
        let half_words = 1usize << (k_vars - 6 - 1);

        w_table.add_gf64_product(|add| {
            // LHS: `S_KECCAK` squeeze outputs.
            for r in &self.call_runs {
                let mut z_cur = scale * pow_ext(zeta_sqz, r.sqz_word_offset as u64);
                for t in 0..r.count {
                    let p = r.p_start + t * r.p_stride;
                    let out_base = k_start + half_words + p * 32;
                    for w in 0..r.used_words {
                        add(&[out_base + w], z_cur);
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
                        add(&[w_base + limb], zw);
                        zw *= zeta_sqz;
                    }
                    z_lane *= z_step;
                }
            }
        });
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
        for r in &self.call_runs {
            let z_off = pow_ext(zeta_sqz, r.sqz_word_offset as u64);
            let g = if r.count == 1 {
                eq_at_index(rho_kl, r.p_start)
            } else {
                let z_u = pow_ext(zeta_sqz, r.used_words as u64);
                let sl = r.p_stride.trailing_zeros() as usize;
                if sl == 0 {
                    geom_range_weight(z_u, rho_kl, r.p_start, r.count)
                } else {
                    let low_mask = (1usize << sl) - 1;
                    eq_at_index(&rho_kl[..sl], r.p_start & low_mask)
                        * geom_range_weight(z_u, &rho_kl[sl..], r.p_start >> sl, r.count)
                }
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


fn bits(last: usize) -> usize {
    usize::BITS as usize - last.leading_zeros() as usize
}

impl TranscriptCheckSpec {
    /// The binary powers of the transcript coordinate a lifted query reads (`zeta` included):
    /// enough bits for every stream word the schedule names. The regular recorder fits in
    /// `16 * t_calls` words; explicit spans and constant tables may reach farther.
    pub fn lift_width(&self) -> usize {
        let mut end = self.t_calls.saturating_mul(BLOCK_WORDS);
        for (base, words) in &self.const_runs {
            end = end.max(base.saturating_add(words.len()));
        }
        let mut include = |base: usize, stride: usize, count: usize, len: usize| {
            let extent = count.saturating_sub(1).saturating_mul(stride);
            end = end.max(base.saturating_add(extent).saturating_add(len));
        };
        for s in &self.witness_spans {
            include(s.stream_word_offset, s.stream_word_stride, s.count, s.words_per_lane());
        }
        if let Some(table) = &self.const_words_table {
            for e in &table.entries {
                for &(base, stride, count) in &e.occurrences {
                    include(base, stride, count, e.word_len);
                }
            }
        }
        bits(end.saturating_sub(1))
    }
}

impl SqueezeCheckSpec {
    /// The binary powers of the squeeze coordinate a lifted query reads: enough bits for every
    /// squeezed word (runs and destinations partition the same prefix).
    pub fn lift_width(&self) -> usize {
        bits(self.total_squeezed_words().saturating_sub(1))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structured::RowBinExtRegion;
    use dsig_binfield::BinTranscript;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn transcript_recorder_matches_bin_transcript_and_polynom_identities_hold() {
        let mut rng = SplitMix64::new(0xBEEF_CAFE);
        let mut rand_ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        // Layout: keccak (128 perms -> vars = 19), wit (64 lanes x 8 slots -> vars = 18).
        let layout = Layout::new(&[("keccak", 19), ("wit", 18)]).unwrap();
        let k_seg = layout.id("keccak").unwrap();
        let wit_seg = layout.id("wit").unwrap();

        let mut real_t = BinTranscript::new(b"test-proto");
        let mut rec = TranscriptRecorder::new(b"test-proto");

        let mut words = vec![0u64; layout.words()];
        let wit_start = layout.word_range(wit_seg).start;

        // Absorb a 130-byte statement (17 zero-padded LE words!), a 48-byte root (6 words),
        // a 50-byte app digest (7 words), small params, and a header.
        let stmt: Vec<u8> = (0..130).map(|i| (i * 37 + 11) as u8).collect();
        let stmt_words = pack_le_words(&stmt);
        assert_eq!(stmt_words.len(), 17);
        words[wit_start..wit_start + 17].copy_from_slice(&stmt_words);
        real_t.absorb_header(b"stmt", &stmt);
        rec.absorb_const_count(stmt.len());
        rec.absorb_witness_words(wit_seg, 0, &stmt_words);

        let root: dsig_binfield::BinDigest = core::array::from_fn(|i| (i * 13 + 7) as u8);
        let root_words = pack_le_words(&root);
        assert_eq!(root_words.len(), 6);
        words[wit_start + 32..wit_start + 38].copy_from_slice(&root_words);
        real_t.absorb_digest(b"root", &root);
        rec.absorb_witness_words(wit_seg, 32, &root_words);

        let app_d: [u8; 50] = core::array::from_fn(|i| (i * 29 + 3) as u8);
        let app_words = pack_le_words(&app_d);
        assert_eq!(app_words.len(), 7);
        words[wit_start + 40..wit_start + 47].copy_from_slice(&app_words);
        real_t.absorb_app_digest(b"app", &app_d);
        rec.absorb_witness_words(wit_seg, 40, &app_words);

        real_t.absorb_small(b"params", &[4, 18, 12, 6]);
        rec.absorb_const_small(&[4, 18, 12, 6]);

        real_t.absorb_header(b"const", b"hello-constant");
        rec.absorb_const_header(b"hello-constant");

        // Exercise align() before a draw!
        real_t.align();
        rec.align();
        assert_eq!(real_t.state(), rec.call_outputs.last().unwrap());

        // Draw 4 challenges immediately (20 words -> crosses 17-word rate boundary!).
        for _ in 0..4 {
            let c_real = real_t.challenge_ext();
            let (c_rec, _) = rec.challenge_ext();
            assert_eq!(c_real, c_rec);
        }

        // 12 sumcheck rounds of `[c0, c1, c2, c3]` (20 words -> 2 duplex calls/round, stride 2!).
        for r in 0..12usize {
            let msg = [rand_ext(), rand_ext(), rand_ext(), rand_ext()];
            let lane_w = (1 + r) * 64;
            for (ei, v) in msg.iter().enumerate() {
                for limb in 0..5 {
                    words[wit_start + lane_w + ei * 8 + limb] = v.0[limb].0;
                }
            }
            real_t.absorb_ext(b"sc/round", &msg);
            rec.absorb_witness_exts(wit_seg, lane_w, &msg);
            let ch_real = real_t.challenge_ext();
            let (ch_rec, _) = rec.challenge_ext();
            assert_eq!(ch_real, ch_rec);
        }

        // 25 query indices (triggers multiple consecutive empty-absorb calls!).
        for _ in 0..25 {
            let q_real = real_t.challenge_index(17);
            let (q_rec, _, _) = rec.challenge_index(17);
            assert_eq!(q_real, q_rec);
        }

        let trace = rec.finish();
        let t_calls = trace.call_inputs.len();
        assert!(t_calls <= 128);

        let mut k_in = vec![[0u64; 25]; 128];
        let mut k_out = vec![[0u64; 25]; 128];
        for p in 0..t_calls {
            k_in[p] = trace.call_inputs[p];
            k_out[p] = trace.call_outputs[p];
        }
        words[layout.word_range(k_seg)].copy_from_slice(&dsig_keccak_gkr::stacked_boundary_words(&k_in, &k_out));

        let coalesced = TranscriptCheckSpec::coalesce_spans(&trace.witness_spans);
        assert!(coalesced.len() < trace.witness_spans.len(), "sumcheck loop should coalesce!");
        let pad_runs = TranscriptCheckSpec::coalesce_pad_runs(&trace.call_k_words);
        assert!(pad_runs.len() < t_calls, "pad runs should coalesce across rounds!");

        let spec = TranscriptCheckSpec {
            keccak_seg: k_seg,
            t_calls,
            pad_runs,
            const_runs: trace.const_runs.clone(),
            const_words_table: None,
            witness_spans: coalesced,
            restarts: vec![],
        };
        assert!(spec.validate(&layout));

        let zeta = rand_ext();
        let eta = rand_ext();
        let scale = rand_ext();

        let mut w_table = vec![BinExt::ZERO; 1usize << layout.bit_vars()];
        spec.accumulate_weights(&layout, scale, zeta, eta, &mut w_table);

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
        let want_dot = scale * spec.eval_public_target(zeta, eta);
        assert_eq!(got_dot, want_dot, "word-duplex polynomial identity must hold identically");

        let rho: Vec<BinExt> = (0..layout.bit_vars()).map(|_| rand_ext()).collect();
        let dense_w = dsig_binfield::poly::mle_eval(&w_table, &rho);
        let analytic_w = spec.eval_weight(&layout, scale, zeta, eta, &rho);
        assert_eq!(analytic_w, dense_w, "analytical transcript weight must match dense MLE");

        // Flipping any rate word (including word 16!), output word, or absorbed witness breaks the identity.
        for &flip_word in &[
            layout.word_range(k_seg).start + 32 * 1 + 5,
            layout.word_range(k_seg).start + 32 * 2 + 16,
            layout.word_range(k_seg).start + 128 * 32 + 32 * 1 + 16,
            wit_start + 32 + 1,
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
    }

    #[test]
    fn const_words_table_and_squeeze_check_prove_and_reject_tamper_in_unified() {
        use crate::unified::{UnifiedStepCo, UnifiedStepSpec};
        use dsig_binfield::BinTarget;
        use dsig_field::rng::XofRng;
        use dsig_slab::{SlabProver, SlabVerifier};

        let mut rng = SplitMix64::new(0xA11C_E001);
        let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        // Layout: keccak(19: 128 perms), wit(18: 64 lanes x 8 slots), cwords(15: 512w).
        let layout = Layout::new(&[("keccak", 19), ("wit", 18), ("cwords", 15)]).unwrap();
        let k_seg = layout.id("keccak").unwrap();
        let wit_seg = layout.id("wit").unwrap();
        let cw_seg = layout.id("cwords").unwrap();

        let mut words = vec![0u64; layout.words()];
        let wit_start = layout.word_range(wit_seg).start;

        let mut rec = TranscriptRecorder::new(b"cw-sqz-test");
        let mut raw_dst_spans = Vec::new();

        rec.absorb_const_header(b"fixed-header-bytes-123456789");
        // Squeeze 5 consecutive BinExts (25 words -> crosses 17-word rate boundary!) into lanes 0..5 slot 0.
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
        // 8 rounds absorbing 4 exts (20 words -> 2 calls/round, stride 2 in SqueezeCallRun!) & squeezing 1 ext.
        for r in 0..8usize {
            let msg = [ext(), ext(), ext(), ext()];
            for s in 0..4 {
                RowBinExtRegion::write_slot(&mut words[layout.word_range(wit_seg)], 3, 10 + r, s, msg[s]);
            }
            rec.absorb_witness_exts(wit_seg, (10 + r) * 64, &msg);
            let sqz_off = rec.squeezed_words();
            let (ch, _) = rec.challenge_ext();
            RowBinExtRegion::write_slot(&mut words[layout.word_range(wit_seg)], 3, 10 + r, 4, ch);
            raw_dst_spans.push(SqueezeDstSpan {
                sqz_word_offset: sqz_off,
                sqz_word_stride: 0,
                seg: wit_seg,
                base_word: (10 + r) * 64 + 32,
                stride_words: 0,
                count: 1,
                elem_words: 5,
            });
        }
        // 22 raw u64 queries (crosses 17-word rate boundary!) into lanes 30..52 word 0.
        for q in 0..22usize {
            let sqz_off = rec.squeezed_words();
            let (v, _, _) = rec.draw_word();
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
        let t_calls = trace.call_inputs.len();

        let mut k_in = vec![[0u64; 25]; 128];
        let mut k_out = vec![[0u64; 25]; 128];
        for p in 0..t_calls {
            k_in[p] = trace.call_inputs[p];
            k_out[p] = trace.call_outputs[p];
        }
        words[layout.word_range(k_seg)].copy_from_slice(&dsig_keccak_gkr::stacked_boundary_words(&k_in, &k_out));

        let (cw_table, cw_words) = ConstWordsTable::from_const_runs(cw_seg, 0, 9, &trace.const_runs);
        let cw_start = layout.word_range(cw_seg).start;
        words[cw_start..cw_start + cw_words.len()].copy_from_slice(&cw_words);

        let ts_spec = TranscriptCheckSpec {
            keccak_seg: k_seg,
            t_calls,
            pad_runs: TranscriptCheckSpec::coalesce_pad_runs(&trace.call_k_words),
            const_runs: Vec::new(),
            const_words_table: Some(cw_table),
            witness_spans: TranscriptCheckSpec::coalesce_spans(&trace.witness_spans),
            restarts: vec![],
        };
        let sqz_spec = SqueezeCheckSpec {
            keccak_seg: k_seg,
            call_runs: SqueezeCheckSpec::coalesce_call_used(&trace.call_used_words),
            dst_spans: SqueezeCheckSpec::coalesce_dst_spans(&raw_dst_spans),
        };
        assert_eq!(sqz_spec.dst_spans.len(), 3, "expected 3 coalesced dst spans (5 exts + 8 sc + 22 q)");
        assert!(sqz_spec.call_runs.iter().any(|r| r.p_stride == 2 && r.count == 7), "expected stride-2 SqueezeCallRun!");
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
            transcript: Some(ts_spec),
            squeeze: Some(sqz_spec),
        };

        let run = |tbl: Vec<u64>| -> Result<(), ()> {
            let mut xrng = XofRng::from_seed([88; 32]);
            let mut tp = BinTranscript::new(b"cw-sqz-uni");
            let mut sp = SlabProver::commit(layout.clone(), tbl, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"cs", &mut tp).unwrap();
            let uni = UnifiedStepCo { spec: &uni_spec, vk_digest: [0x44; 50], dynamic_values: &[], prior_claims: &[], bound: false };
            let uproof = sp.run(&uni, &mut xrng, &mut tp).unwrap();
            let op = sp.open(&mut tp).unwrap();

            let mut tv = BinTranscript::new(b"cw-sqz-uni");
            let mut sv = SlabVerifier::new(layout.clone(), &op.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"cs", &mut tv).unwrap();
            sv.run(&uni, &uproof, &mut tv).map_err(|_| ())?;
            sv.finish(&op, &mut tv).map_err(|_| ())
        };

        assert!(run(words.clone()).is_ok());
        // Tamper 1 bit in ConstWordsTable -> rejected!
        let mut bad_cw = words.clone();
        bad_cw[cw_start] ^= 1;
        assert!(run(bad_cw).is_err());
        // Tamper 1 bit in squeezed destination query -> rejected!
        let mut bad_sqz = words;
        bad_sqz[wit_start + 35 * 64] ^= 1;
        assert!(run(bad_sqz).is_err());
    }

    #[test]
    fn validate_rejects_overflows_and_squeeze_holes_or_overlaps() {
        let layout = Layout::new(&[("keccak", 19), ("wit", 18)]).unwrap();
        let k_seg = layout.id("keccak").unwrap();
        let wit_seg = layout.id("wit").unwrap();

        // ConstWordsTable: shift overflow and usize addition overflow rejected.
        let bad_cw_shift = ConstWordsTable {
            seg: wit_seg,
            base_word: 0,
            block_bits: 100,
            total_words: 16,
            entries: vec![],
        };
        assert!(!bad_cw_shift.validate(&layout));

        let bad_cw_add = ConstWordsTable {
            seg: wit_seg,
            base_word: usize::MAX - 7,
            block_bits: 4,
            total_words: 16,
            entries: vec![],
        };
        assert!(!bad_cw_add.validate(&layout));

        let bad_cw_entry = ConstWordsTable {
            seg: wit_seg,
            base_word: 0,
            block_bits: 4,
            total_words: 16,
            entries: vec![ConstWordsEntry {
                word_offset: usize::MAX - 2,
                word_len: 4,
                occurrences: vec![(0, 0, 1)],
            }],
        };
        assert!(!bad_cw_entry.validate(&layout));

        // TranscriptCheckSpec: pad_run arithmetic overflow rejected.
        let bad_ts = TranscriptCheckSpec {
            keccak_seg: k_seg,
            t_calls: 16,
            pad_runs: vec![PadRun { p_start: usize::MAX, p_stride: 1, count: 2, k_words: 1 }],
            const_runs: vec![],
            const_words_table: None,
            witness_spans: vec![],
            restarts: vec![],
        };
        assert!(!bad_ts.validate(&layout));

        // Valid SqueezeCheckSpec covering 0..4 with 0 holes and 0 overlaps.
        let valid_sqz = SqueezeCheckSpec {
            keccak_seg: k_seg,
            call_runs: vec![SqueezeCallRun { p_start: 0, p_stride: 0, count: 1, used_words: 4, sqz_word_offset: 0 }],
            dst_spans: vec![SqueezeDstSpan {
                sqz_word_offset: 0,
                sqz_word_stride: 1,
                seg: wit_seg,
                base_word: 0,
                stride_words: 1,
                count: 4,
                elem_words: 1,
            }],
        };
        assert!(valid_sqz.validate(&layout));

        // Hole in dst_spans (missing squeeze word 3) rejected.
        let mut holey_rhs = valid_sqz.clone();
        holey_rhs.dst_spans[0].count = 3;
        assert!(!holey_rhs.validate(&layout));

        // Overlap in dst_spans (words 0,1 covered twice; 2,3 omitted -> char-2 cancellation hazard) rejected.
        let mut overlapping_rhs = valid_sqz.clone();
        overlapping_rhs.dst_spans = vec![
            SqueezeDstSpan {
                sqz_word_offset: 0,
                sqz_word_stride: 1,
                seg: wit_seg,
                base_word: 0,
                stride_words: 1,
                count: 2,
                elem_words: 1,
            },
            SqueezeDstSpan {
                sqz_word_offset: 0,
                sqz_word_stride: 1,
                seg: wit_seg,
                base_word: 2,
                stride_words: 1,
                count: 2,
                elem_words: 1,
            },
        ];
        assert!(!overlapping_rhs.validate(&layout));

        // Overlap/hole in call_runs (LHS) rejected.
        let mut overlapping_lhs = valid_sqz.clone();
        overlapping_lhs.call_runs = vec![
            SqueezeCallRun { p_start: 0, p_stride: 0, count: 1, used_words: 2, sqz_word_offset: 0 },
            SqueezeCallRun { p_start: 1, p_stride: 0, count: 1, used_words: 2, sqz_word_offset: 0 },
        ];
        assert!(!overlapping_lhs.validate(&layout));

        // Arithmetic overflow in call_runs and dst_spans rejected.
        let mut overflow_lhs = valid_sqz.clone();
        overflow_lhs.call_runs[0] = SqueezeCallRun {
            p_start: usize::MAX,
            p_stride: 1,
            count: 2,
            used_words: 1,
            sqz_word_offset: 0,
        };
        assert!(!overflow_lhs.validate(&layout));

        let mut overflow_rhs = valid_sqz;
        overflow_rhs.dst_spans[0].base_word = usize::MAX;
        assert!(!overflow_rhs.validate(&layout));
    }
}
