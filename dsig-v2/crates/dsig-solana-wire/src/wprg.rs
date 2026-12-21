//! Zero-copy `#![no_std]` reader for Lean-emitted 36-byte `WPRG` v1 word circuits and optional
//! `ShoutRead` public lookup table specs (`WprgVk` PDA payload).

use crate::field::{EXT3_BYTES, EXT5_BYTES, Ext3, mle_u64_with_eq};
use crate::pcs::TIER_STANDARD128;
use crate::slbc::{SLBC_MAGIC, SlbcVk};

pub const WPRG_MAGIC: &[u8; 4] = b"WPRG";
pub const WPRG_VERSION: u32 = 1;
pub const WPRG_HEADER_BYTES: usize = 36;

/// Maximum supported witness words per statement (`2^14 = 16,384`, covering `DRGPOOL5` depth-12
/// `11,982`-word spends).
pub const MAX_WORD_VARS: usize = 14;
/// Minimum `Everyday80` word-index variables (`2^8 = 256 >= 192` bits to mask `Ext3` ring-switch).
pub const MIN_WORD_VARS: usize = 8;
/// Minimum `Standard128` word-index variables (`2^9 = 512 >= 320` bits to mask `Ext5` ring-switch).
pub const MIN_WORD_VARS_S128: usize = 9;
/// Maximum supported `WordAndRow`s per statement (`2^14 = 16,384`, covering `DRGPOOL5` depth-12
/// `12,059`-row spends).
pub const MAX_ROW_VARS: usize = 14;
/// Floor of [`WprgView::row_vars`] and `SlbcVk::row_vars` (`16` rows). Zero knowledge depends on
/// it: each outer zerocheck final is masked by `64 << blind_row_vars` blind bits, which must be
/// able to cover a `GF(2^192)` element; the prover checks the span on every proof.
pub const MIN_ROW_VARS: usize = 4;
const _: () = {
    let min_blind_row_vars = if MIN_ROW_VARS < MIN_WORD_VARS - 2 { MIN_ROW_VARS } else { MIN_WORD_VARS - 2 };
    assert!(64 << min_blind_row_vars >= 192, "outer finals would leak: too few blind row variables");
};
/// Largest word-index and row-index variable counts whose `eq` tables fit the fixed stage
/// scratch (`2^9 = 512` entries each). A circuit above either one keeps its tables in the stage
/// scratch tail ([`WprgView::needs_scratch_tail`]).
pub const FIXED_SCRATCH_VARS: usize = 9;
/// Weight buckets of a circuit with a scratch tail: one per `(side, shift tag, shift amount)`
/// (`3 * 8 * 64`).
pub const WEIGHT_BUCKETS: usize = 3 * 8 * 64;
pub const MAX_SHOUT_READS: usize = 64;
pub const MAX_SHOUT_LOG_T: usize = 8;

/// Canonical shift amount (`< 64`) of the validated term `(tag, arg)`, or `None` when the op maps
/// every word to zero. `(tag, bucket_amount(tag, arg))` decodes to an op acting identically.
#[inline(always)]
pub const fn bucket_amount(tag: u8, arg: u8) -> Option<u8> {
    match tag {
        0 => Some(0),
        1 | 2 => if arg >= 64 { None } else { Some(arg) },
        3 => Some(if arg > 63 { 63 } else { arg }),
        4 => Some(arg & 31),
        5 => Some(arg & 63),
        _ => if arg >= 32 { None } else { Some(arg) },
    }
}

/// Shift operation matching `PanZk.Zkvm.WordCompile.ShiftOp` tags `0..=7`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeanShiftOp {
    Id,
    Sll(u8),
    Srl(u8),
    Sar(u8),
    Rotr32(u8),
    Rotr64(u8),
    Sll32(u8),
    Srl32(u8),
}

impl LeanShiftOp {
    #[inline]
    pub const fn decode(tag: u8, arg: u8) -> Option<Self> {
        match tag {
            0 => if arg == 0 { Some(Self::Id) } else { None },
            1 => Some(Self::Sll(arg)),
            2 => Some(Self::Srl(arg)),
            3 => Some(Self::Sar(arg)),
            4 => Some(Self::Rotr32(arg)),
            5 => Some(Self::Rotr64(arg)),
            6 => Some(Self::Sll32(arg)),
            7 => Some(Self::Srl32(arg)),
            _ => None,
        }
    }

    #[inline]
    pub const fn encode(self) -> (u8, u8) {
        match self {
            Self::Id => (0, 0),
            Self::Sll(s) => (1, s),
            Self::Srl(s) => (2, s),
            Self::Sar(s) => (3, s),
            Self::Rotr32(s) => (4, s),
            Self::Rotr64(s) => (5, s),
            Self::Sll32(s) => (6, s),
            Self::Srl32(s) => (7, s),
        }
    }

    /// Canonical `(tag, amount < 64)` of this op, or `None` when it maps every word to zero.
    /// Two ops with the same value act identically on all 64-bit words.
    #[inline]
    pub const fn bucket(self) -> Option<(u8, u8)> {
        let (tag, arg) = self.encode();
        match bucket_amount(tag, arg) {
            Some(amt) => Some((tag, amt)),
            None => None,
        }
    }

    #[inline]
    pub const fn pack_u16(self) -> u16 {
        let (t, a) = self.encode();
        (t as u16) | ((a as u16) << 8)
    }

    #[inline]
    pub const fn apply(self, x: u64) -> u64 {
        match self {
            Self::Id => x,
            Self::Sll(s) => if s >= 64 { 0 } else { x << s },
            Self::Srl(s) => if s >= 64 { 0 } else { x >> s },
            Self::Sar(s) => ((x as i64) >> (if s > 63 { 63 } else { s })) as u64,
            Self::Rotr32(s) => {
                let r = (s & 31) as u32;
                let lo = (x as u32).rotate_right(r) as u64;
                let hi = ((x >> 32) as u32).rotate_right(r) as u64;
                lo | (hi << 32)
            }
            Self::Rotr64(s) => x.rotate_right((s & 63) as u32),
            Self::Sll32(s) => {
                if s >= 32 {
                    return 0;
                }
                let lo = ((x as u32) << s) as u64;
                let hi = (((x >> 32) as u32) << s) as u64;
                lo | (hi << 32)
            }
            Self::Srl32(s) => {
                if s >= 32 {
                    return 0;
                }
                let lo = ((x as u32) >> s) as u64;
                let hi = (((x >> 32) as u32) >> s) as u64;
                lo | (hi << 32)
            }
        }
    }

    #[inline]
    pub const fn src_bit(self, dst_bit: usize) -> Option<usize> {
        match self {
            Self::Id => Some(dst_bit),
            Self::Sll(s) => {
                let s = s as usize;
                if dst_bit >= s { Some(dst_bit - s) } else { None }
            }
            Self::Srl(s) => {
                let s = s as usize;
                if dst_bit + s < 64 { Some(dst_bit + s) } else { None }
            }
            Self::Sar(s) => {
                let s = if s > 63 { 63 } else { s as usize };
                let idx = dst_bit + s;
                Some(if idx > 63 { 63 } else { idx })
            }
            Self::Rotr32(s) => {
                let half = dst_bit & 32;
                Some(half + (((dst_bit & 31) + ((s as usize) & 31)) & 31))
            }
            Self::Rotr64(s) => Some((dst_bit + ((s as usize) & 63)) & 63),
            Self::Sll32(s) => {
                let s = s as usize;
                let b = dst_bit & 31;
                if b >= s { Some((dst_bit & 32) + b - s) } else { None }
            }
            Self::Srl32(s) => {
                let s = s as usize;
                let b = dst_bit & 31;
                if b + s < 32 { Some((dst_bit & 32) + b + s) } else { None }
            }
        }
    }
}

#[inline(always)]
fn rd_u16(b: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([b[off], b[off + 1]])
}

#[inline(always)]
fn rd_u32(b: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([b[off], b[off + 1], b[off + 2], b[off + 3]])
}

#[inline(always)]
fn rd_u64(b: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        b[off], b[off + 1], b[off + 2], b[off + 3], b[off + 4], b[off + 5], b[off + 6], b[off + 7],
    ])
}

/// Zero-copy view of a validated 36-byte-header Lean `WPRG` v1 binary program.
#[derive(Clone, Copy, Debug)]
pub struct WprgView<'a> {
    bytes: &'a [u8],
    pub num_words: usize,
    pub input_words: usize,
    pub output_offset: usize,
    pub output_words: usize,
    pub num_and_rows: usize,
    pub total_terms: usize,
    consts_base: usize,
    offsets_base: usize,
    terms_base: usize,
}

impl<'a> WprgView<'a> {
    /// Validate and wrap a raw 36-byte Lean `WPRG` v1 byte slice (zero allocation).
    pub fn parse(bytes: &'a [u8]) -> Option<Self> {
        let v = Self::parse_header(bytes)?;
        if !v.offsets_valid() || !v.terms_valid(0, v.total_terms) {
            return None;
        }
        Some(v)
    }

    /// Validate the header and the exact byte length only. The CSR offsets and the terms are
    /// checked separately by [`Self::offsets_valid`] and [`Self::terms_valid`], so a large circuit
    /// can be validated across several transactions.
    pub fn parse_header(bytes: &'a [u8]) -> Option<Self> {
        if bytes.len() < WPRG_HEADER_BYTES || &bytes[0..4] != WPRG_MAGIC {
            return None;
        }
        if rd_u32(bytes, 4) != WPRG_VERSION {
            return None;
        }
        let num_words = rd_u32(bytes, 8) as usize;
        let input_words = rd_u32(bytes, 12) as usize;
        let output_offset = rd_u32(bytes, 16) as usize;
        let output_words = rd_u32(bytes, 20) as usize;
        let num_and_rows = rd_u32(bytes, 24) as usize;
        let num_mul_rows = rd_u32(bytes, 28) as usize;
        let total_terms = rd_u32(bytes, 32) as usize;

        if num_mul_rows != 0 || num_words == 0 || num_words > (1usize << MAX_WORD_VARS) {
            return None;
        }
        if num_and_rows == 0 || num_and_rows > (1usize << MAX_ROW_VARS) {
            return None;
        }
        if input_words > num_words || output_offset.checked_add(output_words)? > num_words {
            return None;
        }

        let num_lins = num_and_rows.checked_mul(3)?;
        let consts_base = WPRG_HEADER_BYTES;
        let offsets_base = consts_base.checked_add(num_lins.checked_mul(8)?)?;
        let terms_base = offsets_base.checked_add(num_lins.checked_add(1)?.checked_mul(4)?)?;
        let expected = terms_base.checked_add(total_terms.checked_mul(6)?)?;
        if bytes.len() != expected {
            return None;
        }

        Some(Self {
            bytes,
            num_words,
            input_words,
            output_offset,
            output_words,
            num_and_rows,
            total_terms,
            consts_base,
            offsets_base,
            terms_base,
        })
    }

    /// Strict CSR monotonicity: offsets start at `0`, never decrease, and end at `total_terms`.
    pub fn offsets_valid(&self) -> bool {
        let mut prev = 0u32;
        let mut first = true;
        for c in self.bytes[self.offsets_base..self.terms_base].chunks_exact(4) {
            let off = u32::from_le_bytes([c[0], c[1], c[2], c[3]]);
            if (first && off != 0) || off < prev {
                return false;
            }
            first = false;
            prev = off;
        }
        prev as usize == self.total_terms
    }

    /// Every term in `lo..hi` names a word below `num_words` and a decodable shift op.
    pub fn terms_valid(&self, lo: usize, hi: usize) -> bool {
        let hi = hi.min(self.total_terms);
        if lo >= hi {
            return true;
        }
        let num_words = self.num_words as u32;
        for t in self.bytes[self.terms_base + 6 * lo..self.terms_base + 6 * hi].chunks_exact(6) {
            let w_idx = u32::from_le_bytes([t[0], t[1], t[2], t[3]]);
            if w_idx >= num_words || LeanShiftOp::decode(t[4], t[5]).is_none() {
                return false;
            }
        }
        true
    }

    /// Fast `O(1)` view over an already-validated immutable frozen `WprgVk` PDA payload.
    pub fn from_frozen(bytes: &'a [u8]) -> Option<Self> {
        if bytes.len() < WPRG_HEADER_BYTES || &bytes[0..4] != WPRG_MAGIC {
            return None;
        }
        let num_words = rd_u32(bytes, 8) as usize;
        let input_words = rd_u32(bytes, 12) as usize;
        let output_offset = rd_u32(bytes, 16) as usize;
        let output_words = rd_u32(bytes, 20) as usize;
        let num_and_rows = rd_u32(bytes, 24) as usize;
        let total_terms = rd_u32(bytes, 32) as usize;
        let num_lins = num_and_rows * 3;
        let consts_base = WPRG_HEADER_BYTES;
        let offsets_base = consts_base + num_lins * 8;
        let terms_base = offsets_base + (num_lins + 1) * 4;
        Some(Self {
            bytes,
            num_words,
            input_words,
            output_offset,
            output_words,
            num_and_rows,
            total_terms,
            consts_base,
            offsets_base,
            terms_base,
        })
    }

    /// The program bytes.
    #[inline]
    pub fn raw(&self) -> &'a [u8] {
        self.bytes
    }

    /// Byte offset of the `3 * num_and_rows + 1` CSR term offsets.
    #[inline]
    pub fn offsets_base(&self) -> usize {
        self.offsets_base
    }

    /// Byte offset of the 6-byte terms.
    #[inline]
    pub fn terms_base(&self) -> usize {
        self.terms_base
    }

    /// Word-index variable count: `ceil(log2(num_words))`, at least [`MIN_WORD_VARS`].
    #[inline]
    pub const fn word_vars(&self) -> usize {
        let v = self.num_words.next_power_of_two().trailing_zeros() as usize;
        if v < MIN_WORD_VARS { MIN_WORD_VARS } else { v }
    }

    /// Word-index variable count for security tier `tier`: `>= 8` for `Everyday80` (`256 >= 192`
    /// blind bits for `Ext3`), `>= 9` for `Standard128` (`512 >= 320` blind bits for `Ext5`).
    #[inline]
    pub const fn word_vars_for_tier(&self, tier: u8) -> usize {
        let v = self.word_vars();
        if tier == TIER_STANDARD128 && v < MIN_WORD_VARS_S128 {
            MIN_WORD_VARS_S128
        } else {
            v
        }
    }

    /// Whether this circuit's `eq` tables exceed the fixed stage scratch, so that its stage
    /// carries a scratch tail of [`Self::scratch_tail_bytes`] bytes after the proof.
    #[inline]
    pub fn needs_scratch_tail(&self) -> bool {
        self.word_vars() > FIXED_SCRATCH_VARS || self.row_vars() > FIXED_SCRATCH_VARS
    }

    /// Entries of the row `eq` table as laid out in stage scratch (at least `2^9`).
    #[inline]
    pub fn row_table_entries(&self) -> usize {
        self.num_and_rows.max(1 << FIXED_SCRATCH_VARS)
    }

    /// Entries of the word `eq` table as laid out in stage scratch (at least `2^9`).
    #[inline]
    pub fn word_table_entries(&self) -> usize {
        self.num_words.max(1 << FIXED_SCRATCH_VARS)
    }

    /// Bytes of scratch tail a stage of this circuit carries after its proof for `Everyday80`
    /// (`Ext3 = 24 B`): the row and word `eq` tables plus the `(side, shift op)` weight buckets.
    /// Zero for circuits that fit the fixed scratch.
    #[inline]
    pub fn scratch_tail_bytes(&self) -> usize {
        if !self.needs_scratch_tail() {
            return 0;
        }
        (self.row_table_entries() + self.word_table_entries() + WEIGHT_BUCKETS) * EXT3_BYTES
    }

    /// Bytes of scratch tail a stage of this circuit carries after its proof for `tier`
    /// (`* 24 B` for `Everyday80`, `* 40 B` for `Standard128`).
    #[inline]
    pub fn scratch_tail_bytes_for_tier(&self, tier: u8) -> usize {
        if !self.needs_scratch_tail() {
            return 0;
        }
        let elem_bytes = if tier == TIER_STANDARD128 { EXT5_BYTES } else { EXT3_BYTES };
        (self.row_table_entries() + self.word_table_entries() + WEIGHT_BUCKETS) * elem_bytes
    }

    /// Row-index variable count, at least [`MIN_ROW_VARS`] (the outer finals' blinding needs it).
    #[inline]
    pub fn row_vars(&self) -> usize {
        self.num_and_rows.max(1 << MIN_ROW_VARS).next_power_of_two().trailing_zeros() as usize
    }

    /// Blinding sub-word variable count `word_vars - 2` (4 quadrants in `b = 1`).
    #[inline]
    pub const fn sub_word_vars(&self) -> usize {
        self.word_vars() - 2
    }

    /// Active row variables mirrored in `b = 1` blinding quadrants (`min(row_vars, sub_word_vars)`).
    #[inline]
    pub fn blind_row_vars(&self) -> usize {
        self.row_vars().min(self.sub_word_vars())
    }

    #[inline(always)]
    pub fn row_const(&self, row: usize, side: usize) -> u64 {
        let lin = row * 3 + side;
        rd_u64(self.bytes, self.consts_base + 8 * lin)
    }

    /// The three side constants `(A, B, C)` of `row`.
    #[inline(always)]
    pub fn row_consts(&self, row: usize) -> [u64; 3] {
        let at = self.consts_base + 24 * row;
        let c: &[u8; 24] = self.bytes[at..at + 24].try_into().unwrap();
        [
            u64::from_le_bytes([c[0], c[1], c[2], c[3], c[4], c[5], c[6], c[7]]),
            u64::from_le_bytes([c[8], c[9], c[10], c[11], c[12], c[13], c[14], c[15]]),
            u64::from_le_bytes([c[16], c[17], c[18], c[19], c[20], c[21], c[22], c[23]]),
        ]
    }

    #[inline(always)]
    pub fn row_term_range(&self, row: usize, side: usize) -> (usize, usize) {
        let lin = row * 3 + side;
        let lo = rd_u32(self.bytes, self.offsets_base + 4 * lin) as usize;
        let hi = rd_u32(self.bytes, self.offsets_base + 4 * (lin + 1)) as usize;
        (lo, hi)
    }

    /// The raw 6-byte terms `(word: u32 LE, tag: u8, amount: u8)` of `(row, side)`.
    #[inline(always)]
    pub fn side_terms(&self, row: usize, side: usize) -> &[u8] {
        let (lo, hi) = self.row_term_range(row, side);
        &self.bytes[self.terms_base + 6 * lo..self.terms_base + 6 * hi]
    }

    #[inline(always)]
    pub fn term(&self, idx: usize) -> (usize, LeanShiftOp) {
        let pos = self.terms_base + 6 * idx;
        let w = rd_u32(self.bytes, pos) as usize;
        let op = LeanShiftOp::decode(self.bytes[pos + 4], self.bytes[pos + 5]).unwrap();
        (w, op)
    }

    /// Evaluate `(A_i, B_i, C_i)` for row `row` on `words`.
    pub fn eval_row(&self, row: usize, words: &[u64]) -> [u64; 3] {
        let mut out = [0u64; 3];
        for side in 0..3 {
            let mut acc = self.row_const(row, side);
            let (lo, hi) = self.row_term_range(row, side);
            for idx in lo..hi {
                let (w, op) = self.term(idx);
                acc ^= op.apply(words[w]);
            }
            out[side] = acc;
        }
        out
    }

    /// Check all `WordAndRow`s on `words`.
    pub fn eval_check(&self, words: &[u64]) -> bool {
        if words.len() < self.num_words {
            return false;
        }
        for i in 0..self.num_and_rows {
            let [a, b, c] = self.eval_row(i, words);
            if (a & b) ^ c != 0 {
                return false;
            }
        }
        true
    }
}

/// Zero-copy view of an optional `ShoutRead` public lookup specification appended after the
/// Lean `WPRG` payload inside a `WprgVk` PDA.
///
/// Binary layout:
/// * `num_reads: u16` (`0` = disabled, else power of two `1..=64`)
/// * `log_table: u8` (`0` if disabled, else `4..=8`, `table_len = 1 << log_table`)
/// * `reserved: u8` (must be `0`)
/// * `read_pairs`: `num_reads` × `(addr_word: u16, val_word: u16)` (4 B each)
/// * `table`: `table_len` × `u64` (8 B each, present only when `num_reads > 0`).
#[derive(Clone, Copy, Debug)]
pub struct ShoutSpec<'a> {
    bytes: &'a [u8],
    pub num_reads: usize,
    pub log_table: usize,
    pairs_base: usize,
    table_base: usize,
}

impl<'a> ShoutSpec<'a> {
    /// The disabled spec (`num_reads = 0`).
    pub const DISABLED: ShoutSpec<'static> =
        ShoutSpec { bytes: &[0; 4], num_reads: 0, log_table: 0, pairs_base: 4, table_base: 4 };

    pub fn parse(bytes: &'a [u8], num_words: usize) -> Option<Self> {
        if bytes.len() < 4 {
            return None;
        }
        let num_reads = rd_u16(bytes, 0) as usize;
        let log_table = bytes[2] as usize;
        if bytes[3] != 0 {
            return None;
        }
        if num_reads == 0 {
            if log_table != 0 || bytes.len() != 4 {
                return None;
            }
            return Some(Self { bytes, num_reads: 0, log_table: 0, pairs_base: 4, table_base: 4 });
        }
        if !num_reads.is_power_of_two() || num_reads > MAX_SHOUT_READS {
            return None;
        }
        if !(4..=MAX_SHOUT_LOG_T).contains(&log_table) || !log_table.is_power_of_two() {
            // `log_table` is 4 or 8 so the binary GKR product tree over address bits has exact depth 2 or 3.
            return None;
        }
        let table_len = 1usize << log_table;
        let pairs_base = 4;
        let table_base = pairs_base + 4 * num_reads;
        let expected = table_base + 8 * table_len;
        if bytes.len() != expected {
            return None;
        }
        for k in 0..num_reads {
            let aw = rd_u16(bytes, pairs_base + 4 * k) as usize;
            let vw = rd_u16(bytes, pairs_base + 4 * k + 2) as usize;
            if aw >= num_words || vw >= num_words {
                return None;
            }
        }
        Some(Self { bytes, num_reads, log_table, pairs_base, table_base })
    }

    /// Fast `O(1)` view over an already-validated immutable frozen `WprgVk` PDA payload.
    pub fn from_frozen(bytes: &'a [u8]) -> Option<Self> {
        if bytes.len() < 4 {
            return None;
        }
        let num_reads = rd_u16(bytes, 0) as usize;
        let log_table = bytes[2] as usize;
        let pairs_base = 4;
        let table_base = pairs_base + 4 * num_reads;
        Some(Self { bytes, num_reads, log_table, pairs_base, table_base })
    }

    #[inline]
    pub const fn enabled(&self) -> bool {
        self.num_reads > 0
    }

    #[inline]
    pub const fn read_vars(&self) -> usize {
        if self.num_reads <= 1 { 0 } else { self.num_reads.trailing_zeros() as usize }
    }

    #[inline]
    pub const fn gkr_depth(&self) -> usize {
        if self.log_table == 0 { 0 } else { self.log_table.trailing_zeros() as usize }
    }

    #[inline]
    pub const fn table_len(&self) -> usize {
        if self.log_table == 0 { 0 } else { 1usize << self.log_table }
    }

    #[inline(always)]
    pub fn read_pair(&self, k: usize) -> (usize, usize) {
        let off = self.pairs_base + 4 * k;
        (rd_u16(self.bytes, off) as usize, rd_u16(self.bytes, off + 2) as usize)
    }

    #[inline(always)]
    pub fn table_entry(&self, t: usize) -> u64 {
        rd_u64(self.bytes, self.table_base + 8 * t)
    }

    /// Check all `ShoutRead` lookups on witness `words`.
    pub fn eval_check(&self, words: &[u64]) -> bool {
        if !self.enabled() {
            return true;
        }
        let max_addr = self.table_len() as u64;
        for k in 0..self.num_reads {
            let (aw, vw) = self.read_pair(k);
            let addr = words[aw];
            if addr >= max_addr || words[vw] != self.table_entry(addr as usize) {
                return false;
            }
        }
        true
    }
}

/// Combined zero-copy view of a `WprgVk` PDA payload, dispatched on the circuit magic at bytes
/// `4..8`:
/// * `WPRG`: `[wprg_len: u32][wprg_bytes][shout_spec_bytes]`;
/// * `SLBC`: `[slbc_len: u32][slbc_bytes][SLIR]` ([`crate::slbc`]). `wprg` is then the lowered
///   flat region over the extended witness, `shout` is disabled (reads are lowered to rows), and
///   `slbc` carries the blocks and the row layout.
#[derive(Clone, Copy, Debug)]
pub struct VkView<'a> {
    pub wprg: WprgView<'a>,
    pub shout: ShoutSpec<'a>,
    pub slbc: Option<SlbcVk<'a>>,
}

#[inline]
fn is_slbc_payload(payload: &[u8]) -> bool {
    payload.get(4..8) == Some(SLBC_MAGIC.as_slice())
}

impl<'a> VkView<'a> {
    pub fn parse(payload: &'a [u8]) -> Option<Self> {
        if is_slbc_payload(payload) {
            return Some(Self::of_slbc(SlbcVk::parse(payload).ok()?));
        }
        if payload.len() < 4 {
            return None;
        }
        let wprg_len = rd_u32(payload, 0) as usize;
        if payload.len() < 4usize.checked_add(wprg_len)? {
            return None;
        }
        let wprg = WprgView::parse(&payload[4..4 + wprg_len])?;
        let shout = ShoutSpec::parse(&payload[4 + wprg_len..], wprg.num_words)?;
        Some(Self { wprg, shout, slbc: None })
    }

    /// Fast view over an already-validated immutable frozen `WprgVk` PDA payload
    /// (full validation is enforced once in `OP_FREEZE_VK`).
    pub fn from_frozen(payload: &'a [u8]) -> Option<Self> {
        if is_slbc_payload(payload) {
            return Some(Self::of_slbc(SlbcVk::from_frozen(payload)?));
        }
        if payload.len() < 4 {
            return None;
        }
        let wprg_len = rd_u32(payload, 0) as usize;
        if payload.len() < 4usize.checked_add(wprg_len)? {
            return None;
        }
        let wprg = WprgView::from_frozen(&payload[4..4 + wprg_len])?;
        let shout = ShoutSpec::from_frozen(&payload[4 + wprg_len..])?;
        Some(Self { wprg, shout, slbc: None })
    }

    fn of_slbc(s: SlbcVk<'a>) -> Self {
        Self { wprg: s.flat, shout: ShoutSpec::DISABLED, slbc: Some(s) }
    }

    /// Whether proofs under this VK are honest-verifier zero-knowledge.
    ///
    /// Every sum-check a proof sends is masked by committed randomness: the `AND`-row (outer)
    /// zero-check by a degree-3 mask in every round (`prover::OuterMask`; Lean
    /// `Dsig.Spine.SlabOuterMask.sent_rounds_unique_mask`: for fixed nonzero challenges the sent
    /// sum and rounds are those of exactly one mask whatever the rows hold), its finals by the
    /// blind rows, and the public I/O and inner sumcheck by the inner mask (GLM S-1). Both masks'
    /// evaluations are tied to their committed coefficients by the opening. The `ShoutRead`
    /// sub-protocol is not masked: it publishes `v_read`, its table-sumcheck messages, `ek` and
    /// every GKR layer value, all fixed by the read addresses and values and the public
    /// challenges (GLM S-5). So a VK with `ShoutRead` reads is not zero-knowledge; every `SLBC`
    /// VK (tables lowered to `AND` rows) is.
    #[inline]
    pub fn hvzk(&self) -> bool {
        !self.shout.enabled()
    }

    /// Row-index variables of the whole circuit (the flat region's for a `WPRG` circuit).
    #[inline]
    pub fn row_vars(&self) -> usize {
        match &self.slbc {
            Some(s) => s.row_vars(),
            None => self.wprg.row_vars(),
        }
    }

    /// Rows `0..row_span` hold every constraint; the outer zerocheck's `eq` covers exactly them.
    #[inline]
    pub fn row_span(&self) -> usize {
        match &self.slbc {
            Some(s) => s.row_span,
            None => self.wprg.num_and_rows,
        }
    }

    /// `(flat_base, flat_vars)`: flat row `i` is circuit row `flat_base + i`, and the flat
    /// region's `eq` table spans `flat_vars` row variables.
    #[inline]
    pub fn flat_region(&self) -> (usize, usize) {
        match &self.slbc {
            Some(s) => (s.flat_base, s.flat_vars),
            None => (0, self.wprg.row_vars()),
        }
    }

    /// Lowered blocks verified in closed form (`0` for a `WPRG` circuit).
    #[inline]
    pub fn n_blocks(&self) -> usize {
        self.slbc.as_ref().map_or(0, |s| s.n_blocks)
    }
}

/// Compute `sum_{dst=0..64, Some(src) = op.src_bit(dst)} eq_r_j[dst] * eq_rho_j[src]`.
pub fn shift_bilinear(op: LeanShiftOp, eq_r_j: &[Ext3; 64], eq_rho_j: &[Ext3; 64]) -> Ext3 {
    let mut acc = Ext3::ZERO;
    for dst in 0..64 {
        if let Some(src) = op.src_bit(dst) {
            acc ^= eq_r_j[dst] * eq_rho_j[src];
        }
    }
    acc
}

/// Compact fixed-capacity memoization cache for `shift_bilinear` keyed by packed 16-bit Lean shift op.
/// Stack footprint: `16 * (2 + 24) + 8 ≈ 424` bytes!
pub struct ShiftCache {
    keys: [u16; 16],
    vals: [Ext3; 16],
    len: usize,
}

impl ShiftCache {
    pub const fn new() -> Self {
        Self { keys: [0; 16], vals: [Ext3::ZERO; 16], len: 0 }
    }

    #[inline]
    pub fn get(&mut self, op: LeanShiftOp, eq_r_j: &[Ext3; 64], eq_rho_j: &[Ext3; 64]) -> Ext3 {
        let key = op.pack_u16();
        for i in 0..self.len {
            if self.keys[i] == key {
                return self.vals[i];
            }
        }
        let v = shift_bilinear(op, eq_r_j, eq_rho_j);
        if self.len < 16 {
            self.keys[self.len] = key;
            self.vals[self.len] = v;
            self.len += 1;
        }
        v
    }
}

/// Compute `const_sum` contribution of rows `row_start..row_end` with zero heap allocation.
pub fn compute_const_sum_range(
    wprg: &WprgView<'_>,
    row_start: usize,
    row_end: usize,
    eq_r_j: &[Ext3; 64],
    eq_r_i: &[Ext3],
    scale_data: Ext3,
    gamma: Ext3,
) -> Ext3 {
    let g2 = gamma * gamma;
    let mut acc = Ext3::ZERO;
    let end = row_end.min(wprg.num_and_rows);
    for i in row_start..end {
        let ca = wprg.row_const(i, 0);
        let cb = wprg.row_const(i, 1);
        let cc = wprg.row_const(i, 2);
        if (ca | cb | cc) == 0 {
            continue;
        }
        let ei = scale_data * eq_r_i[i];
        let mut row_acc = Ext3::ZERO;
        if ca != 0 {
            row_acc ^= mle_u64_with_eq(ca, eq_r_j);
        }
        if cb != 0 {
            row_acc ^= gamma * mle_u64_with_eq(cb, eq_r_j);
        }
        if cc != 0 {
            row_acc ^= g2 * mle_u64_with_eq(cc, eq_r_j);
        }
        acc ^= ei * row_acc;
    }
    acc
}

/// Grouped-by-op `eval_step_weight` over rows `row_start..row_end`:
/// XORs `eq_rho_w[w]` for all terms sharing `(row, side, op)` BEFORE multiplying by `eq_r_i[i]`
/// and `shift_bilinear(op)`, slashing `Ext3` multiplications by ~3x–4x on Lean `WPRG` rows!
#[allow(clippy::too_many_arguments)]
pub fn eval_step_weight_range(
    wprg: &WprgView<'_>,
    row_start: usize,
    row_end: usize,
    eq_r_j: &[Ext3; 64],
    eq_r_i: &[Ext3],
    eq_rho_j: &[Ext3; 64],
    eq_rho_w: &[Ext3],
    scale_data: Ext3,
    gamma: Ext3,
    cache: &mut ShiftCache,
) -> Ext3 {
    let g2 = gamma * gamma;
    let side_coeffs = [Ext3::ONE, gamma, g2];
    let mut acc = Ext3::ZERO;
    let end = row_end.min(wprg.num_and_rows);
    for i in row_start..end {
        // Group terms in this row by distinct shift op (a Lean WPRG row has at most ~4 distinct ops).
        let mut row_ops = [0u16; 8];
        let mut row_sums = [Ext3::ZERO; 8];
        let mut row_op_len = 0usize;

        for side in 0..3 {
            let (lo, hi) = wprg.row_term_range(i, side);
            if lo == hi {
                continue;
            }
            // Accumulate per-op XOR sums for this `(row, side)` first (0 muls per term!).
            let mut side_ops = [0u16; 8];
            let mut side_xors = [Ext3::ZERO; 8];
            let mut side_op_len = 0usize;
            for idx in lo..hi {
                let (w, op) = wprg.term(idx);
                let key = op.pack_u16();
                let mut found = false;
                for k in 0..side_op_len {
                    if side_ops[k] == key {
                        side_xors[k] ^= eq_rho_w[w];
                        found = true;
                        break;
                    }
                }
                if !found {
                    if side_op_len < 8 {
                        side_ops[side_op_len] = key;
                        side_xors[side_op_len] = eq_rho_w[w];
                        side_op_len += 1;
                    } else {
                        // Overflow fallback (never hit by Lean WPRG rows, still exact).
                        let sc = if side == 0 { eq_rho_w[w] } else { side_coeffs[side] * eq_rho_w[w] };
                        acc ^= eq_r_i[i] * sc * cache.get(op, eq_r_j, eq_rho_j);
                    }
                }
            }
            for k in 0..side_op_len {
                let key = side_ops[k];
                let val = if side == 0 { side_xors[k] } else { side_coeffs[side] * side_xors[k] };
                let mut found = false;
                for r in 0..row_op_len {
                    if row_ops[r] == key {
                        row_sums[r] ^= val;
                        found = true;
                        break;
                    }
                }
                if !found {
                    if row_op_len < 8 {
                        row_ops[row_op_len] = key;
                        row_sums[row_op_len] = val;
                        row_op_len += 1;
                    } else {
                        let op = LeanShiftOp::decode((key & 0xFF) as u8, (key >> 8) as u8).unwrap();
                        acc ^= eq_r_i[i] * val * cache.get(op, eq_r_j, eq_rho_j);
                    }
                }
            }
        }

        let mut row_val = Ext3::ZERO;
        for r in 0..row_op_len {
            let key = row_ops[r];
            let op = LeanShiftOp::decode((key & 0xFF) as u8, (key >> 8) as u8).unwrap();
            row_val ^= row_sums[r] * cache.get(op, eq_r_j, eq_rho_j);
        }
        acc ^= eq_r_i[i] * row_val;
    }
    scale_data * acc
}

/// Evaluate `T~(r_t, tau_j) = sum_{t=0}^{2^log_t - 1} eq_t[t] * mle_u64(table[t], eq_j)`
/// (at most `256` `Ext3` multiplies!).
pub fn eval_shout_table_mle(spec: &ShoutSpec<'_>, eq_t: &[Ext3], eq_j: &[Ext3; 64]) -> Ext3 {
    let mut acc = Ext3::ZERO;
    for t in 0..spec.table_len() {
        let entry = spec.table_entry(t);
        if entry != 0 {
            acc ^= eq_t[t] * mle_u64_with_eq(entry, eq_j);
        }
    }
    acc
}
