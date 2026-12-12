//! Wiring: public copy and constant constraints between positions of the table.
//!
//! The statement is a list of pairs `(p, q)` ("bit `p` equals bit `q`") and a list `(p, c)`
//! ("bit `p` is `c`"). Number the constraints `i = 0 .. M`, pairs first, and let
//! `d_i = m(p_i) + m(q_i)` for a pair and `d_i = m(p_i) + c_i` for a constant. All constraints
//! hold iff `d = 0`.
//!
//! With `r` drawn after the commitment and `e_i = eq(r, i)`, the verifier checks
//! `sum_i e_i d_i = 0`, which for `d != 0` holds with probability at most `ceil(log2 M) / |E|`
//! (the left side is the multilinear extension of `d` at `r`). That is the error of the weighting
//! alone; the sumcheck below adds at most `2 n / |E|` for its `n` degree-2 rounds, and the
//! returned claim is only as good as the table's opening. Moving the constants to the right,
//!
//! ```text
//! sum_x W(x) m(x) = sum_{constants with c_i = 1} e_i,    W(x) = sum_i e_i ([x = p_i] + [x = q_i])
//! ```
//!
//! **Blocks.** `W` is zero away from the constrained positions, so the sum splits over any
//! partition of the table. The partition is the *cover* of the layout ([`cover`]): its segments,
//! and the largest aligned blocks that fill the gaps between them, so every position lies in
//! exactly one block. The verifier derives from the public constraint list which blocks hold a
//! constrained position ([`Wiring::touched_blocks`], from the compact descriptors, without
//! expanding them). The prover sends one partial sum `s_B` per touched block, the verifier checks
//! `sum_B s_B = target`, and one degree-2 sumcheck per block over that block's own variables
//! reduces `sum_{x in B} W(x) m(x) = s_B` to a claim `m~(rho_B || sel_B)`, `sel_B` the block's
//! offset bits. The verifier computes `W~` there from the public lists: at a point whose high
//! coordinates are a block's selector bits, `W~` sums only that block's weights. If the
//! constraints fail, the true block sums add up to something other than `target` (except with the
//! weighting's error), so some sent `s_B` is false and its sumcheck accepts with error at most
//! `2 v_B / |E|`. Proving costs the touched blocks' sizes, not the table's.
//!
//! Round messages are `[c0, c2]` of `g(X) = c0 + c1 X + c2 X^2`; in characteristic 2,
//! `g(0) + g(1) = c1 + c2`, so `c1 = claim + c2`.
//!
//! [`WiringZk`] keeps one masked sumcheck over the whole table: its hiding needs a uniform top
//! coordinate over the blinding half, which a block of the data half does not have.

use dsig_binfield::ext::{dot, mul_slice, pair_products_c02, scale_slice};
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::layout::Layout;
use crate::word_ops::{eq_inner_prefix, eq_prefix_sum};
use crate::slab::{Claim, CoProver, CoVerifier, Bits};

const LABEL: &[u8] = b"dsig-spine/wiring";
const LABEL_COMPACT: &[u8] = b"dsig-spine/wiring/compact/v1";
const LABEL_ROUND: &[u8] = b"dsig-spine/wiring/round";
const LABEL_PARTS: &[u8] = b"dsig-spine/wiring/parts/v2";
const LABEL_VALUE: &[u8] = b"dsig-spine/wiring/value";

/// Contiguous or strided block of bit-equality constraints:
/// for `k in 0..count`, `b in 0..bit_width`:
/// `table.bit(src_bit + k * src_stride + b) == table.bit(dst_bit + k * dst_stride + b)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StridedCopy {
    pub src_bit: usize,
    pub src_stride: usize,
    pub dst_bit: usize,
    pub dst_stride: usize,
    pub count: usize,
    pub bit_width: usize,
}

/// Contiguous or strided block of all-zero fixed-bit constraints:
/// for `k in 0..count`, `b in 0..bit_width`:
/// `table.bit(start_bit + k * stride + b) == false`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StridedZero {
    pub start_bit: usize,
    pub stride: usize,
    pub count: usize,
    pub bit_width: usize,
}

/// Contiguous or strided slice of 64-bit word constants (64-bit aligned `start_bit`):
/// for `k in 0..values.len()`, `b in 0..64`:
/// `table.bit(start_bit + k * (stride_words << 6) + b) == ((values[k] >> b) & 1 == 1)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FixedWordSlice {
    pub start_bit: usize,
    pub stride_words: usize,
    pub values: Vec<u64>,
}

/// Copy and constant constraints on table positions.
///
/// Individual bit constraints live in `equal` and `fixed`; 64-bit word copies/constants, short bit
/// runs, and strided word/bit slices stay compact in the word- and block-level fields so both plan
/// RAM and verifier weight evaluation avoid bit-by-bit expansion.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Wiring {
    pub equal: Vec<(usize, usize)>,
    pub fixed: Vec<(usize, bool)>,
    /// Aligned 64-bit word equality pairs `(src_word, dst_word)` (`bit = word << 6`).
    pub word_copies: Vec<(usize, usize)>,
    /// Aligned 64-bit word constants `(word_idx, value)` (`bit = word_idx << 6`).
    pub fixed_words: Vec<(usize, u64)>,
    /// Short or unaligned bit-run equalities `(src_bit, dst_bit, bit_width)` (`1 <= bit_width <= 64`).
    pub subword_copies: Vec<(usize, usize, u8)>,
    /// Short or unaligned fixed bit-runs `(start_bit, value, bit_width)` (`1 <= bit_width <= 64`).
    pub subword_fixed: Vec<(usize, u64, u8)>,
    /// Compact strided bit/word copy blocks (`count` instances × `bit_width` bits).
    pub strided_copies: Vec<StridedCopy>,
    /// Compact strided all-zero fixed blocks (`count` instances × `bit_width` bits).
    pub strided_zeros: Vec<StridedZero>,
    /// Compact strided 64-bit constant word slices.
    pub fixed_word_slices: Vec<FixedWordSlice>,
}

/// One touched block's share of the wiring sum and its sumcheck.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiringPart {
    /// `s_B = sum_{x in B} W(x) m(x)`.
    pub sum: BinExt,
    pub rounds: Vec<[BinExt; 2]>,
    /// `m~(rho_B || sel_B)`.
    pub value: BinExt,
}

/// One [`WiringPart`] per touched block of the cover, in cover order.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiringProof {
    pub parts: Vec<WiringPart>,
}

impl WiringProof {
    /// Field elements of the proof, in bytes.
    pub fn byte_len(&self) -> usize {
        self.parts.iter().map(|p| dsig_binfield::BIN_EXT_BYTES * (2 * p.rounds.len() + 2)).sum()
    }

    /// Length of [`Self::to_bytes`]: [`Self::byte_len`] plus the `u32` counts.
    pub fn wire_len(&self) -> usize {
        4 + 4 * self.parts.len() + self.byte_len()
    }

    /// `u32_le(parts)`, then per part `u32_le(rounds)`, `sum`, each round's `c0, c2`, `value`,
    /// every element as [`BinExt::to_bytes`] (40 bytes, five little-endian limbs).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_len());
        out.extend_from_slice(&u32::try_from(self.parts.len()).expect("fewer than 2^32 parts").to_le_bytes());
        for p in &self.parts {
            out.extend_from_slice(&u32::try_from(p.rounds.len()).expect("fewer than 2^32 rounds").to_le_bytes());
            out.extend_from_slice(&p.sum.to_bytes());
            for [c0, c2] in &p.rounds {
                out.extend_from_slice(&c0.to_bytes());
                out.extend_from_slice(&c2.to_bytes());
            }
            out.extend_from_slice(&p.value.to_bytes());
        }
        out
    }

    /// The inverse of [`Self::to_bytes`]. Every 40-byte string is a field element, so the
    /// encoding is canonical once the length is exact; a short or long input is refused.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        const E: usize = dsig_binfield::BIN_EXT_BYTES;
        let (count, mut rest) = bytes.split_first_chunk::<4>()?;
        let parts = u32::from_le_bytes(*count) as usize;
        let ext = |rest: &mut &[u8]| -> Option<BinExt> {
            let (head, tail) = rest.split_first_chunk::<E>()?;
            *rest = tail;
            Some(BinExt::from_bytes(head))
        };
        let mut out = Vec::with_capacity(parts.min(1 << 10));
        for _ in 0..parts {
            let (rc, tail) = rest.split_first_chunk::<4>()?;
            rest = tail;
            let rounds = u32::from_le_bytes(*rc) as usize;
            if rest.len() < rounds.checked_mul(2 * E)?.checked_add(2 * E)? {
                return None;
            }
            let sum = ext(&mut rest)?;
            let rounds = (0..rounds).map(|_| Some([ext(&mut rest)?, ext(&mut rest)?])).collect::<Option<Vec<_>>>()?;
            let value = ext(&mut rest)?;
            out.push(WiringPart { sum, rounds, value });
        }
        rest.is_empty().then_some(Self { parts: out })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WiringError {
    /// A constraint names a position outside the table.
    Position,
    Shape,
    /// The sumcheck's final claim is not `W~(rho) m~(rho)`.
    Final,
}

/// The table cut into aligned blocks `(offset, vars)`, sorted by offset: every segment of the
/// layout, and the largest aligned blocks filling the gaps between segments. Every position of
/// the table lies in exactly one block.
pub fn cover(layout: &Layout) -> Vec<(usize, usize)> {
    let size = 1usize << layout.bit_vars();
    let mut segs: Vec<(usize, usize)> = layout.segments().iter().map(|s| (s.offset, s.vars)).collect();
    segs.sort_unstable();
    let mut out = Vec::with_capacity(2 * segs.len() + 1);
    let mut pos = 0usize;
    let mut next = segs.iter().peekable();
    while pos < size {
        if let Some(&&(off, vars)) = next.peek()
            && off == pos
        {
            out.push((off, vars));
            pos += 1 << vars;
            next.next();
            continue;
        }
        let gap_end = next.peek().map_or(size, |&&(off, _)| off);
        let align = if pos == 0 { size } else { 1usize << pos.trailing_zeros() };
        let room = 1usize << (usize::BITS - 1 - (gap_end - pos).leading_zeros());
        let len = align.min(room);
        out.push((pos, len.trailing_zeros() as usize));
        pos += len;
    }
    out
}

/// Index of the block of `cover` that holds `pos`.
#[inline]
fn block_of(cover: &[(usize, usize)], pos: usize) -> usize {
    cover.partition_point(|&(off, _)| off <= pos) - 1
}

/// Mark every block that meets `[start, start + len)`.
fn mark_range(cover: &[(usize, usize)], touched: &mut [bool], start: usize, len: usize) {
    if len == 0 {
        return;
    }
    let mut i = block_of(cover, start);
    while i < cover.len() && cover[i].0 < start + len {
        touched[i] = true;
        i += 1;
    }
}

/// Mark every block that meets one of the runs `[start + k stride, start + k stride + width)`,
/// `k < count`, in `O(blocks)` without visiting the runs.
fn mark_progression(cover: &[(usize, usize)], touched: &mut [bool], start: usize, stride: usize, count: usize, width: usize) {
    if count == 0 || width == 0 {
        return;
    }
    if count == 1 || stride == 0 {
        mark_range(cover, touched, start, width);
        return;
    }
    for (i, &(o, vars)) in cover.iter().enumerate() {
        let e = o + (1usize << vars);
        if start >= e {
            continue;
        }
        let k_hi = ((e - 1 - start) / stride).min(count - 1);
        let k_lo = if start + width > o { 0 } else { (o - start - width) / stride + 1 };
        if k_lo <= k_hi {
            touched[i] = true;
        }
    }
}

/// The weights `e_i = eq(r, i)` of [`Wiring`], as the product of two half tables
/// (`O(2^(mu/2))` field elements instead of `2^mu`).
struct EqWeights {
    lo: Vec<BinExt>,
    hi: Vec<BinExt>,
    lo_vars: usize,
}

impl EqWeights {
    fn new(r: &[BinExt]) -> Self {
        let lo_vars = r.len() / 2;
        Self { lo: eq_table(&r[..lo_vars]), hi: eq_table(&r[lo_vars..]), lo_vars }
    }

    #[inline(always)]
    fn at(&self, i: usize) -> BinExt {
        self.lo[i & ((1 << self.lo_vars) - 1)] * self.hi[i >> self.lo_vars]
    }

    /// Fill `dst` with `self.at(start + k)` for `k in 0..dst.len()` using vectorized `scale_slice`.
    fn fill_range(&self, start: usize, dst: &mut [BinExt]) {
        let lo_len = 1usize << self.lo_vars;
        let lo_mask = lo_len - 1;
        let mut off = 0usize;
        while off < dst.len() {
            let idx = start + off;
            let lo_i = idx & lo_mask;
            let hi_i = idx >> self.lo_vars;
            let take = (lo_len - lo_i).min(dst.len() - off);
            scale_slice(self.hi[hi_i], &self.lo[lo_i..lo_i + take], &mut dst[off..off + take]);
            off += take;
        }
    }
}

#[inline]
fn ceil_log2(n: usize) -> usize {
    n.max(1).next_power_of_two().trailing_zeros() as usize
}

/// Safe `eq_at_index`: returns `ZERO` if `idx >= 2^{r.len()}`.
#[inline]
fn eq_at_index_safe(r: &[BinExt], idx: usize) -> BinExt {
    let n = r.len();
    if n < usize::BITS as usize && idx >= (1usize << n) {
        return BinExt::ZERO;
    }
    eq_at_index(r, idx)
}

/// Exact carry automaton over `b in 0..width` (`1 <= width <= 2^B`, `B = r_b.len() = rho_lo.len()`,
/// `0 <= lo < 2^B`), returning `[dp0, dp1]` where:
/// `dp[c] = sum_{0 <= b < width : ((lo + b) >> B) == c} eq(r_b, b) * eq(rho_lo, (lo + b) & (2^B - 1))`.
fn eval_bit_run_dp(r_b: &[BinExt], width: usize, rho_lo: &[BinExt], lo: usize) -> [BinExt; 2] {
    let b_vars = r_b.len();
    debug_assert_eq!(b_vars, rho_lo.len());
    if width == 0 {
        return [BinExt::ZERO; 2];
    }
    if b_vars == 0 {
        debug_assert_eq!(width, 1);
        debug_assert_eq!(lo, 0);
        return [BinExt::ONE, BinExt::ZERO];
    }
    if lo == 0 {
        return [eq_inner_prefix(r_b, rho_lo, width), BinExt::ZERO];
    }
    if b_vars < usize::BITS as usize && width == (1usize << b_vars) {
        let mut dp = [BinExt::ONE, BinExt::ZERO];
        for j in 0..b_vars {
            let lj = (lo >> j) & 1;
            let (r0, r1) = (BinExt::ONE ^ r_b[j], r_b[j]);
            let (w0, w1) = (BinExt::ONE ^ rho_lo[j], rho_lo[j]);
            let wt = [[r0 * w0, r0 * w1], [r1 * w0, r1 * w1]];
            let mut next = [BinExt::ZERO; 2];
            for (c, &v) in dp.iter().enumerate() {
                if v == BinExt::ZERO {
                    continue;
                }
                let s0 = lj + c;
                next[s0 >> 1] ^= v * wt[0][s0 & 1];
                let s1 = s0 + 1;
                next[s1 >> 1] ^= v * wt[1][s1 & 1];
            }
            dp = next;
        }
        return dp;
    }
    let mut dp_lt = [BinExt::ZERO; 2];
    let mut dp_ge = [BinExt::ONE, BinExt::ZERO];
    for j in 0..b_vars {
        let lj = (lo >> j) & 1;
        let wj = (width >> j) & 1;
        let (r0, r1) = (BinExt::ONE ^ r_b[j], r_b[j]);
        let (w0, w1) = (BinExt::ONE ^ rho_lo[j], rho_lo[j]);
        let wt = [[r0 * w0, r0 * w1], [r1 * w0, r1 * w1]];
        let mut next_lt = [BinExt::ZERO; 2];
        let mut next_ge = [BinExt::ZERO; 2];
        for c in 0..2 {
            let v_lt = dp_lt[c];
            let v_ge = dp_ge[c];
            if v_lt == BinExt::ZERO && v_ge == BinExt::ZERO {
                continue;
            }
            let s0 = lj + c;
            let s1 = s0 + 1;
            if wj == 1 {
                let v_both = v_lt ^ v_ge;
                if v_both != BinExt::ZERO {
                    next_lt[s0 >> 1] ^= v_both * wt[0][s0 & 1];
                }
                if v_lt != BinExt::ZERO {
                    next_lt[s1 >> 1] ^= v_lt * wt[1][s1 & 1];
                }
                if v_ge != BinExt::ZERO {
                    next_ge[s1 >> 1] ^= v_ge * wt[1][s1 & 1];
                }
            } else {
                if v_lt != BinExt::ZERO {
                    next_lt[s0 >> 1] ^= v_lt * wt[0][s0 & 1];
                }
                if v_ge != BinExt::ZERO {
                    next_ge[s0 >> 1] ^= v_ge * wt[0][s0 & 1];
                }
                let v_both = v_lt ^ v_ge;
                if v_both != BinExt::ZERO {
                    next_ge[s1 >> 1] ^= v_both * wt[1][s1 & 1];
                }
            }
        }
        dp_lt = next_lt;
        dp_ge = next_ge;
    }
    dp_lt
}

/// Exact carry-automaton evaluation of
/// `sum_{d = 0..init_dp.len()} init_dp[d] * sum_{k = 0..count} eq(r_k, k) * eq(rho_hi, base_hi + d + k * stride_hi)`.
/// Runs in `O(s_odd * log(count))` when `stride_hi = s_odd * 2^tz` has manageable `s_odd`, and falls
/// back cleanly to a direct `O(count)` sum for pathological huge odd strides.
fn eval_affine_sum(
    r_k: &[BinExt],
    count: usize,
    rho_hi: &[BinExt],
    base_hi: usize,
    stride_hi: usize,
    init_dp: &[BinExt],
) -> BinExt {
    if count == 0 || init_dp.iter().all(|&v| v == BinExt::ZERO) {
        return BinExt::ZERO;
    }
    let k_vars = r_k.len();
    if count == 1 || stride_hi == 0 {
        let mut s = BinExt::ZERO;
        for (d, &v) in init_dp.iter().enumerate() {
            if v != BinExt::ZERO {
                s ^= v * eq_at_index_safe(rho_hi, base_hi + d);
            }
        }
        return if count == 1 { s } else { eq_prefix_sum(r_k, count) * s };
    }

    let tz = stride_hi.trailing_zeros() as usize;
    let s_odd = stride_hi >> tz;
    // Direct fallback if `s_odd` is too wide for the carry automaton to beat a linear scan.
    if tz >= rho_hi.len() || k_vars > rho_hi.len() - tz || (s_odd > 256 && s_odd > count / 4) {
        let ek = EqWeights::new(r_k);
        let h = rho_hi.len() / 2;
        let lo_mask = (1usize << h) - 1;
        let (lo, hi) = (eq_table(&rho_hi[..h]), eq_table(&rho_hi[h..]));
        let mut acc = BinExt::ZERO;
        for k in 0..count {
            let mut inner = BinExt::ZERO;
            let pos0 = base_hi + k * stride_hi;
            for (d, &v) in init_dp.iter().enumerate() {
                if v != BinExt::ZERO {
                    let pos = pos0 + d;
                    inner ^= v * lo[pos & lo_mask] * hi[pos >> h];
                }
            }
            acc ^= ek.at(k) * inner;
        }
        return acc;
    }

    // Factor out the `tz` low bits untouched by `k * (s_odd << tz)`.
    let (base_sub, rho_sub, sub_dp) = if tz == 0 {
        (base_hi, rho_hi, init_dp.to_vec())
    } else {
        let low_mask = (1usize << tz) - 1;
        let base_shifted = base_hi >> tz;
        let max_carry = ((base_hi + init_dp.len() - 1) >> tz) - base_shifted;
        let mut folded = vec![BinExt::ZERO; max_carry + 1];
        for (d, &v) in init_dp.iter().enumerate() {
            if v != BinExt::ZERO {
                let bd = base_hi + d;
                let carry = (bd >> tz) - base_shifted;
                folded[carry] ^= v * eq_at_index_safe(&rho_hi[..tz], bd & low_mask);
            }
        }
        (base_shifted, &rho_hi[tz..], folded)
    };

    let hi_base = base_sub >> k_vars;
    let rho_tail = &rho_sub[k_vars..];

    if k_vars < usize::BITS as usize && count == (1usize << k_vars) {
        let mut dp = sub_dp;
        for k in 0..k_vars {
            let bk = (base_sub >> k) & 1;
            let (r0, r1) = (BinExt::ONE ^ r_k[k], r_k[k]);
            let (w0, w1) = (BinExt::ONE ^ rho_sub[k], rho_sub[k]);
            let wt = [[r0 * w0, r0 * w1], [r1 * w0, r1 * w1]];
            let next_len = ((1 + (dp.len() - 1) + s_odd) >> 1) + 1;
            let mut next_dp = vec![BinExt::ZERO; next_len];
            for (c, &v) in dp.iter().enumerate() {
                if v == BinExt::ZERO {
                    continue;
                }
                let s0 = bk + c;
                next_dp[s0 >> 1] ^= v * wt[0][s0 & 1];
                let s1 = s0 + s_odd;
                next_dp[s1 >> 1] ^= v * wt[1][s1 & 1];
            }
            dp = next_dp;
        }
        let mut acc = BinExt::ZERO;
        for (c, &v) in dp.iter().enumerate() {
            if v != BinExt::ZERO {
                acc ^= v * eq_at_index_safe(rho_tail, hi_base + c);
            }
        }
        return acc;
    }

    let mut dp_lt = vec![BinExt::ZERO; sub_dp.len()];
    let mut dp_ge = sub_dp;
    for k in 0..k_vars {
        let bk = (base_sub >> k) & 1;
        let ck = (count >> k) & 1;
        let (r0, r1) = (BinExt::ONE ^ r_k[k], r_k[k]);
        let (w0, w1) = (BinExt::ONE ^ rho_sub[k], rho_sub[k]);
        let wt = [[r0 * w0, r0 * w1], [r1 * w0, r1 * w1]];
        let next_len = ((1 + (dp_lt.len() - 1) + s_odd) >> 1) + 1;
        let mut next_lt = vec![BinExt::ZERO; next_len];
        let mut next_ge = vec![BinExt::ZERO; next_len];
        for c in 0..dp_lt.len() {
            let v_lt = dp_lt[c];
            let v_ge = dp_ge[c];
            if v_lt == BinExt::ZERO && v_ge == BinExt::ZERO {
                continue;
            }
            let s0 = bk + c;
            let s1 = s0 + s_odd;
            if ck == 1 {
                let v_both = v_lt ^ v_ge;
                if v_both != BinExt::ZERO {
                    next_lt[s0 >> 1] ^= v_both * wt[0][s0 & 1];
                }
                if v_lt != BinExt::ZERO {
                    next_lt[s1 >> 1] ^= v_lt * wt[1][s1 & 1];
                }
                if v_ge != BinExt::ZERO {
                    next_ge[s1 >> 1] ^= v_ge * wt[1][s1 & 1];
                }
            } else {
                if v_lt != BinExt::ZERO {
                    next_lt[s0 >> 1] ^= v_lt * wt[0][s0 & 1];
                }
                if v_ge != BinExt::ZERO {
                    next_ge[s0 >> 1] ^= v_ge * wt[0][s0 & 1];
                }
                let v_both = v_lt ^ v_ge;
                if v_both != BinExt::ZERO {
                    next_ge[s1 >> 1] ^= v_both * wt[1][s1 & 1];
                }
            }
        }
        dp_lt = next_lt;
        dp_ge = next_ge;
    }
    let mut acc = BinExt::ZERO;
    for (c, &v) in dp_lt.iter().enumerate() {
        if v != BinExt::ZERO {
            acc ^= v * eq_at_index_safe(rho_tail, hi_base + c);
        }
    }
    acc
}

/// Evaluate `sum_{k=0..count} sum_{b=0..width} eq(r_k, k) * eq(r_b, b) * eq(rho, start + k * stride + b)`
/// in closed-form sublinear time whenever `2^{r_b.len()} | stride` (all word/shout/intmul descriptors),
/// falling back to a direct `O(count)` sum over `eval_bit_run_dp` otherwise.
fn eval_strided_side(
    r_k: &[BinExt],
    count: usize,
    r_b: &[BinExt],
    width: usize,
    rho: &[BinExt],
    start: usize,
    stride: usize,
) -> BinExt {
    if count == 0 || width == 0 {
        return BinExt::ZERO;
    }
    let b_vars = r_b.len();
    if b_vars <= rho.len() && (b_vars == 0 || (stride & ((1usize << b_vars) - 1)) == 0) {
        let lo_mask = if b_vars == 0 { 0 } else { (1usize << b_vars) - 1 };
        let init_dp = eval_bit_run_dp(r_b, width, &rho[..b_vars], start & lo_mask);
        return eval_affine_sum(r_k, count, &rho[b_vars..], start >> b_vars, stride >> b_vars, &init_dp);
    }
    // General fallback when `stride` is not a multiple of `2^{b_vars}`.
    let ek = EqWeights::new(r_k);
    let eb = EqWeights::new(r_b);
    let h = rho.len() / 2;
    let lo_mask = (1usize << h) - 1;
    let (lo, hi) = (eq_table(&rho[..h]), eq_table(&rho[h..]));
    let mut acc = BinExt::ZERO;
    for k in 0..count {
        let base = start + k * stride;
        let mut inner = BinExt::ZERO;
        for b in 0..width {
            let pos = base + b;
            inner ^= eb.at(b) * lo[pos & lo_mask] * hi[pos >> h];
        }
        acc ^= ek.at(k) * inner;
    }
    acc
}

/// Sub-cube kind inside compact [`Wiring`] constraint indexing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum BlockKind {
    LegacyEqual,
    LegacyFixed,
    WordCopies,
    FixedWords,
    SubwordCopies,
    SubwordFixed,
    StridedCopy(usize),
    StridedZero(usize),
    FixedWordSlice(usize),
}

#[derive(Clone, Copy, Debug)]
struct PlacedBlock {
    kind: BlockKind,
    b_vars: usize,
    vars: usize,
    hi_scale: BinExt,
}

/// Challenge state returned by [`Wiring::weights`]: preserves exact legacy bit-level layout when
/// only `equal`/`fixed` are populated, and uses aligned power-of-2 sub-cubes when compact word or
/// strided descriptors are present.
struct WiringChallenges {
    r: Vec<BinExt>,
    legacy_e: Option<EqWeights>,
    blocks: Vec<PlacedBlock>,
}

/// `bit_acc` XOR-only target accumulator for 64-bit word constants (0 field muls per word, 64 muls total).
fn target_words_xor<I: Iterator<Item = (usize, u64)>>(
    ek: &EqWeights,
    eq_rb: &[BinExt],
    iter: I,
) -> BinExt {
    let mut bit_acc = [BinExt::ZERO; 64];
    for (k, mut c) in iter {
        if c == 0 {
            continue;
        }
        let e = ek.at(k);
        while c != 0 {
            let b = c.trailing_zeros() as usize;
            bit_acc[b] ^= e;
            c &= c - 1;
        }
    }
    (0..64).fold(BinExt::ZERO, |acc, b| acc ^ (eq_rb[b] * bit_acc[b]))
}

#[inline]
fn mask_u64_bits(len: u8) -> u64 {
    if len >= 64 { u64::MAX } else { (1u64 << len) - 1 }
}

impl Wiring {
    /// True when only the flat bit-level `equal`/`fixed` lists are populated.
    fn is_legacy_flat(&self) -> bool {
        self.word_copies.is_empty()
            && self.fixed_words.is_empty()
            && self.subword_copies.is_empty()
            && self.subword_fixed.is_empty()
            && self.strided_copies.is_empty()
            && self.strided_zeros.is_empty()
            && self.fixed_word_slices.is_empty()
    }

    /// Total logical bit constraints across all legacy and compact descriptors.
    pub fn logical_constraints(&self) -> usize {
        self.equal.len()
            + self.fixed.len()
            + self.word_copies.len() * 64
            + self.fixed_words.len() * 64
            + self.subword_copies.iter().map(|&(_, _, l)| l as usize).sum::<usize>()
            + self.subword_fixed.iter().map(|&(_, _, l)| l as usize).sum::<usize>()
            + self.strided_copies.iter().map(|s| s.count * s.bit_width).sum::<usize>()
            + self.strided_zeros.iter().map(|s| s.count * s.bit_width).sum::<usize>()
            + self.fixed_word_slices.iter().map(|s| s.values.len() * 64).sum::<usize>()
    }

    /// Heap bytes occupied by this [`Wiring`] plan's constraint buffers.
    pub fn heap_bytes(&self) -> usize {
        self.equal.len() * core::mem::size_of::<(usize, usize)>()
            + self.fixed.len() * core::mem::size_of::<(usize, bool)>()
            + self.word_copies.len() * core::mem::size_of::<(usize, usize)>()
            + self.fixed_words.len() * core::mem::size_of::<(usize, u64)>()
            + self.subword_copies.len() * core::mem::size_of::<(usize, usize, u8)>()
            + self.subword_fixed.len() * core::mem::size_of::<(usize, u64, u8)>()
            + self.strided_copies.len() * core::mem::size_of::<StridedCopy>()
            + self.strided_zeros.len() * core::mem::size_of::<StridedZero>()
            + self.fixed_word_slices.len() * core::mem::size_of::<FixedWordSlice>()
            + self.fixed_word_slices.iter().map(|s| s.values.len() * core::mem::size_of::<u64>()).sum::<usize>()
    }

    /// Build aligned power-of-2 sub-cube placements (largest-first) for compact mode.
    fn place_compact_blocks(&self) -> Result<(Vec<(BlockKind, usize, usize, usize, usize)>, usize), WiringError> {
        let mut items: Vec<(BlockKind, usize, usize, usize)> = Vec::new();
        if !self.equal.is_empty() {
            let kv = ceil_log2(self.equal.len());
            items.push((BlockKind::LegacyEqual, 0, kv, kv));
        }
        if !self.fixed.is_empty() {
            let kv = ceil_log2(self.fixed.len());
            items.push((BlockKind::LegacyFixed, 0, kv, kv));
        }
        if !self.word_copies.is_empty() {
            let kv = ceil_log2(self.word_copies.len());
            items.push((BlockKind::WordCopies, 6, kv, 6 + kv));
        }
        if !self.fixed_words.is_empty() {
            let kv = ceil_log2(self.fixed_words.len());
            items.push((BlockKind::FixedWords, 6, kv, 6 + kv));
        }
        if !self.subword_copies.is_empty() {
            let kv = ceil_log2(self.subword_copies.len());
            items.push((BlockKind::SubwordCopies, 6, kv, 6 + kv));
        }
        if !self.subword_fixed.is_empty() {
            let kv = ceil_log2(self.subword_fixed.len());
            items.push((BlockKind::SubwordFixed, 6, kv, 6 + kv));
        }
        for (idx, sc) in self.strided_copies.iter().enumerate() {
            if sc.count > 0 && sc.bit_width > 0 {
                let bv = ceil_log2(sc.bit_width);
                let kv = ceil_log2(sc.count);
                let vars = bv.checked_add(kv).ok_or(WiringError::Position)?;
                items.push((BlockKind::StridedCopy(idx), bv, kv, vars));
            }
        }
        for (idx, sz) in self.strided_zeros.iter().enumerate() {
            if sz.count > 0 && sz.bit_width > 0 {
                let bv = ceil_log2(sz.bit_width);
                let kv = ceil_log2(sz.count);
                let vars = bv.checked_add(kv).ok_or(WiringError::Position)?;
                items.push((BlockKind::StridedZero(idx), bv, kv, vars));
            }
        }
        for (idx, fs) in self.fixed_word_slices.iter().enumerate() {
            if !fs.values.is_empty() {
                let kv = ceil_log2(fs.values.len());
                let vars = 6usize.checked_add(kv).ok_or(WiringError::Position)?;
                items.push((BlockKind::FixedWordSlice(idx), 6, kv, vars));
            }
        }
        // Largest-first guarantees `cursor` is aligned to `1 << vars`.
        items.sort_by(|a, b| b.3.cmp(&a.3).then_with(|| a.0.cmp(&b.0)));
        let max_bits = (usize::BITS as usize) - 2;
        let mut cursor = 0usize;
        let mut placed = Vec::with_capacity(items.len());
        for (kind, bv, kv, vars) in items {
            if vars > max_bits {
                return Err(WiringError::Position);
            }
            let size = 1usize << vars;
            debug_assert_eq!(cursor & (size - 1), 0);
            placed.push((kind, cursor, bv, kv, vars));
            cursor = cursor.checked_add(size).ok_or(WiringError::Position)?;
        }
        let mu = cursor.max(1).checked_next_power_of_two().ok_or(WiringError::Position)?.trailing_zeros() as usize;
        Ok((placed, mu))
    }

    /// Evaluate `W~(rho)` in parallel (legacy SIMD bit-level path, or sublinear word/strided path).
    fn eval_weight_at_rho(&self, ch: &WiringChallenges, rho: &[BinExt]) -> BinExt {
        if let Some(e) = &ch.legacy_e {
            return self.eval_weight_at_rho_legacy(e, rho);
        }
        const BATCH: usize = 64;
        let r = &ch.r;
        let need_word_tables = !self.word_copies.is_empty()
            || !self.fixed_words.is_empty()
            || !self.subword_copies.is_empty()
            || !self.subword_fixed.is_empty();
        let word_rho = &rho[6..];
        let wh = word_rho.len() / 2;
        let w_lo_mask = (1usize << wh) - 1;
        let (w_lo, w_hi) = if need_word_tables {
            (eq_table(&word_rho[..wh]), eq_table(&word_rho[wh..]))
        } else {
            (Vec::new(), Vec::new())
        };
        let need_bit_tables = !self.equal.is_empty() || !self.fixed.is_empty();
        let bh = rho.len() / 2;
        let b_lo_mask = (1usize << bh) - 1;
        let (b_lo, b_hi) = if need_bit_tables {
            (eq_table(&rho[..bh]), eq_table(&rho[bh..]))
        } else {
            (Vec::new(), Vec::new())
        };
        let eq_r6_rho6 = if r.len() >= 6 { eq_inner_prefix(&r[..6], &rho[..6], 64) } else { BinExt::ZERO };
        let at_word = |w: usize| w_lo[w & w_lo_mask] * w_hi[w >> wh];

        let mut total = BinExt::ZERO;
        for blk in &ch.blocks {
            if blk.hi_scale == BinExt::ZERO {
                continue;
            }
            let r_b = &r[..blk.b_vars];
            let r_k = &r[blk.b_vars..blk.vars];
            let contrib = match blk.kind {
                BlockKind::LegacyEqual => {
                    let ek = EqWeights::new(r_k);
                    let n_blk = self.equal.len().div_ceil(BATCH);
                    par::fold_range(
                        n_blk,
                        8,
                        || BinExt::ZERO,
                        |acc, bi| {
                            let start = bi * BATCH;
                            let end = (start + BATCH).min(self.equal.len());
                            let n = end - start;
                            let mut e_buf = [BinExt::ZERO; BATCH];
                            let mut p_lo = [BinExt::ZERO; BATCH];
                            let mut p_hi = [BinExt::ZERO; BATCH];
                            let mut q_lo = [BinExt::ZERO; BATCH];
                            let mut q_hi = [BinExt::ZERO; BATCH];
                            let mut at_p = [BinExt::ZERO; BATCH];
                            let mut at_q = [BinExt::ZERO; BATCH];
                            ek.fill_range(start, &mut e_buf[..n]);
                            for (k, &(p, q)) in self.equal[start..end].iter().enumerate() {
                                p_lo[k] = b_lo[p & b_lo_mask];
                                p_hi[k] = b_hi[p >> bh];
                                q_lo[k] = b_lo[q & b_lo_mask];
                                q_hi[k] = b_hi[q >> bh];
                            }
                            mul_slice(&p_lo[..n], &p_hi[..n], &mut at_p[..n]);
                            mul_slice(&q_lo[..n], &q_hi[..n], &mut at_q[..n]);
                            for k in 0..n {
                                at_p[k] ^= at_q[k];
                            }
                            acc ^ dot(&e_buf[..n], &at_p[..n])
                        },
                        |a, b| a ^ b,
                    )
                }
                BlockKind::LegacyFixed => {
                    let ek = EqWeights::new(r_k);
                    let n_blk = self.fixed.len().div_ceil(BATCH);
                    par::fold_range(
                        n_blk,
                        8,
                        || BinExt::ZERO,
                        |acc, bi| {
                            let start = bi * BATCH;
                            let end = (start + BATCH).min(self.fixed.len());
                            let n = end - start;
                            let mut e_buf = [BinExt::ZERO; BATCH];
                            let mut p_lo = [BinExt::ZERO; BATCH];
                            let mut p_hi = [BinExt::ZERO; BATCH];
                            let mut at_p = [BinExt::ZERO; BATCH];
                            ek.fill_range(start, &mut e_buf[..n]);
                            for (k, &(p, _)) in self.fixed[start..end].iter().enumerate() {
                                p_lo[k] = b_lo[p & b_lo_mask];
                                p_hi[k] = b_hi[p >> bh];
                            }
                            mul_slice(&p_lo[..n], &p_hi[..n], &mut at_p[..n]);
                            acc ^ dot(&e_buf[..n], &at_p[..n])
                        },
                        |a, b| a ^ b,
                    )
                }
                BlockKind::WordCopies => {
                    let ek = EqWeights::new(r_k);
                    let n_blk = self.word_copies.len().div_ceil(BATCH);
                    let sum = par::fold_range(
                        n_blk,
                        8,
                        || BinExt::ZERO,
                        |acc, bi| {
                            let start = bi * BATCH;
                            let end = (start + BATCH).min(self.word_copies.len());
                            let n = end - start;
                            let mut e_buf = [BinExt::ZERO; BATCH];
                            let mut p_lo = [BinExt::ZERO; BATCH];
                            let mut p_hi = [BinExt::ZERO; BATCH];
                            let mut q_lo = [BinExt::ZERO; BATCH];
                            let mut q_hi = [BinExt::ZERO; BATCH];
                            let mut at_p = [BinExt::ZERO; BATCH];
                            let mut at_q = [BinExt::ZERO; BATCH];
                            ek.fill_range(start, &mut e_buf[..n]);
                            for (k, &(wp, wq)) in self.word_copies[start..end].iter().enumerate() {
                                p_lo[k] = w_lo[wp & w_lo_mask];
                                p_hi[k] = w_hi[wp >> wh];
                                q_lo[k] = w_lo[wq & w_lo_mask];
                                q_hi[k] = w_hi[wq >> wh];
                            }
                            mul_slice(&p_lo[..n], &p_hi[..n], &mut at_p[..n]);
                            mul_slice(&q_lo[..n], &q_hi[..n], &mut at_q[..n]);
                            for k in 0..n {
                                at_p[k] ^= at_q[k];
                            }
                            acc ^ dot(&e_buf[..n], &at_p[..n])
                        },
                        |a, b| a ^ b,
                    );
                    eq_r6_rho6 * sum
                }
                BlockKind::FixedWords => {
                    let ek = EqWeights::new(r_k);
                    let n_blk = self.fixed_words.len().div_ceil(BATCH);
                    let sum = par::fold_range(
                        n_blk,
                        8,
                        || BinExt::ZERO,
                        |acc, bi| {
                            let start = bi * BATCH;
                            let end = (start + BATCH).min(self.fixed_words.len());
                            let n = end - start;
                            let mut e_buf = [BinExt::ZERO; BATCH];
                            let mut p_lo = [BinExt::ZERO; BATCH];
                            let mut p_hi = [BinExt::ZERO; BATCH];
                            let mut at_p = [BinExt::ZERO; BATCH];
                            ek.fill_range(start, &mut e_buf[..n]);
                            for (k, &(wp, _)) in self.fixed_words[start..end].iter().enumerate() {
                                p_lo[k] = w_lo[wp & w_lo_mask];
                                p_hi[k] = w_hi[wp >> wh];
                            }
                            mul_slice(&p_lo[..n], &p_hi[..n], &mut at_p[..n]);
                            acc ^ dot(&e_buf[..n], &at_p[..n])
                        },
                        |a, b| a ^ b,
                    );
                    eq_r6_rho6 * sum
                }
                BlockKind::SubwordCopies => {
                    let ek = EqWeights::new(r_k);
                    let mut dp_cache = vec![None::<[BinExt; 2]>; 64 * 65];
                    for &(p, q, len) in &self.subword_copies {
                        for pos in [p, q] {
                            let off = pos & 63;
                            let key = off * 65 + len as usize;
                            if dp_cache[key].is_none() {
                                dp_cache[key] = Some(eval_bit_run_dp(r_b, len as usize, &rho[..6], off));
                            }
                        }
                    }
                    let n_blk = self.subword_copies.len().div_ceil(BATCH);
                    par::fold_range(
                        n_blk,
                        8,
                        || BinExt::ZERO,
                        |acc, bi| {
                            let start = bi * BATCH;
                            let end = (start + BATCH).min(self.subword_copies.len());
                            let n = end - start;
                            let mut e_buf = [BinExt::ZERO; BATCH];
                            let mut v_buf = [BinExt::ZERO; BATCH];
                            ek.fill_range(start, &mut e_buf[..n]);
                            for (k, &(p, q, len)) in self.subword_copies[start..end].iter().enumerate() {
                                let dp_p = dp_cache[(p & 63) * 65 + len as usize].unwrap();
                                let mut vp = dp_p[0] * at_word(p >> 6);
                                if dp_p[1] != BinExt::ZERO {
                                    vp ^= dp_p[1] * at_word((p >> 6) + 1);
                                }
                                let dp_q = dp_cache[(q & 63) * 65 + len as usize].unwrap();
                                let mut vq = dp_q[0] * at_word(q >> 6);
                                if dp_q[1] != BinExt::ZERO {
                                    vq ^= dp_q[1] * at_word((q >> 6) + 1);
                                }
                                v_buf[k] = vp ^ vq;
                            }
                            acc ^ dot(&e_buf[..n], &v_buf[..n])
                        },
                        |a, b| a ^ b,
                    )
                }
                BlockKind::SubwordFixed => {
                    let ek = EqWeights::new(r_k);
                    let mut dp_cache = vec![None::<[BinExt; 2]>; 64 * 65];
                    for &(p, _, len) in &self.subword_fixed {
                        let off = p & 63;
                        let key = off * 65 + len as usize;
                        if dp_cache[key].is_none() {
                            dp_cache[key] = Some(eval_bit_run_dp(r_b, len as usize, &rho[..6], off));
                        }
                    }
                    let n_blk = self.subword_fixed.len().div_ceil(BATCH);
                    par::fold_range(
                        n_blk,
                        8,
                        || BinExt::ZERO,
                        |acc, bi| {
                            let start = bi * BATCH;
                            let end = (start + BATCH).min(self.subword_fixed.len());
                            let n = end - start;
                            let mut e_buf = [BinExt::ZERO; BATCH];
                            let mut v_buf = [BinExt::ZERO; BATCH];
                            ek.fill_range(start, &mut e_buf[..n]);
                            for (k, &(p, _, len)) in self.subword_fixed[start..end].iter().enumerate() {
                                let dp_p = dp_cache[(p & 63) * 65 + len as usize].unwrap();
                                let mut vp = dp_p[0] * at_word(p >> 6);
                                if dp_p[1] != BinExt::ZERO {
                                    vp ^= dp_p[1] * at_word((p >> 6) + 1);
                                }
                                v_buf[k] = vp;
                            }
                            acc ^ dot(&e_buf[..n], &v_buf[..n])
                        },
                        |a, b| a ^ b,
                    )
                }
                BlockKind::StridedCopy(idx) => {
                    let sc = &self.strided_copies[idx];
                    eval_strided_side(r_k, sc.count, r_b, sc.bit_width, rho, sc.src_bit, sc.src_stride)
                        ^ eval_strided_side(r_k, sc.count, r_b, sc.bit_width, rho, sc.dst_bit, sc.dst_stride)
                }
                BlockKind::StridedZero(idx) => {
                    let sz = &self.strided_zeros[idx];
                    eval_strided_side(r_k, sz.count, r_b, sz.bit_width, rho, sz.start_bit, sz.stride)
                }
                BlockKind::FixedWordSlice(idx) => {
                    let fs = &self.fixed_word_slices[idx];
                    eq_r6_rho6
                        * eval_affine_sum(
                            r_k,
                            fs.values.len(),
                            word_rho,
                            fs.start_bit >> 6,
                            fs.stride_words,
                            &[BinExt::ONE],
                        )
                }
            };
            total ^= blk.hi_scale * contrib;
        }
        total
    }

    /// Legacy flat bit-level weight evaluation (used when only `equal`/`fixed` are populated).
    fn eval_weight_at_rho_legacy(&self, e: &EqWeights, rho: &[BinExt]) -> BinExt {
        const BATCH: usize = 64;
        let h = rho.len() / 2;
        let lo_mask = (1usize << h) - 1;
        let (lo, hi) = (eq_table(&rho[..h]), eq_table(&rho[h..]));

        let eq_blocks = self.equal.len().div_ceil(BATCH);
        let w_eq = par::fold_range(
            eq_blocks,
            8,
            || BinExt::ZERO,
            |acc, blk| {
                let start = blk * BATCH;
                let end = (start + BATCH).min(self.equal.len());
                let n = end - start;
                let mut e_buf = [BinExt::ZERO; BATCH];
                let mut p_lo = [BinExt::ZERO; BATCH];
                let mut p_hi = [BinExt::ZERO; BATCH];
                let mut q_lo = [BinExt::ZERO; BATCH];
                let mut q_hi = [BinExt::ZERO; BATCH];
                let mut at_p = [BinExt::ZERO; BATCH];
                let mut at_q = [BinExt::ZERO; BATCH];
                e.fill_range(start, &mut e_buf[..n]);
                for (k, &(p, q)) in self.equal[start..end].iter().enumerate() {
                    p_lo[k] = lo[p & lo_mask];
                    p_hi[k] = hi[p >> h];
                    q_lo[k] = lo[q & lo_mask];
                    q_hi[k] = hi[q >> h];
                }
                mul_slice(&p_lo[..n], &p_hi[..n], &mut at_p[..n]);
                mul_slice(&q_lo[..n], &q_hi[..n], &mut at_q[..n]);
                for k in 0..n {
                    at_p[k] ^= at_q[k];
                }
                acc ^ dot(&e_buf[..n], &at_p[..n])
            },
            |a, b| a ^ b,
        );

        let eq_len = self.equal.len();
        let fx_blocks = self.fixed.len().div_ceil(BATCH);
        let w_fx = par::fold_range(
            fx_blocks,
            8,
            || BinExt::ZERO,
            |acc, blk| {
                let start = blk * BATCH;
                let end = (start + BATCH).min(self.fixed.len());
                let n = end - start;
                let mut e_buf = [BinExt::ZERO; BATCH];
                let mut p_lo = [BinExt::ZERO; BATCH];
                let mut p_hi = [BinExt::ZERO; BATCH];
                let mut at_p = [BinExt::ZERO; BATCH];
                e.fill_range(eq_len + start, &mut e_buf[..n]);
                for (k, &(p, _)) in self.fixed[start..end].iter().enumerate() {
                    p_lo[k] = lo[p & lo_mask];
                    p_hi[k] = hi[p >> h];
                }
                mul_slice(&p_lo[..n], &p_hi[..n], &mut at_p[..n]);
                acc ^ dot(&e_buf[..n], &at_p[..n])
            },
            |a, b| a ^ b,
        );
        w_eq ^ w_fx
    }

    pub fn equal(&mut self, p: usize, q: usize) {
        self.equal.push((p, q));
    }

    pub fn fix(&mut self, p: usize, bit: bool) {
        self.fixed.push((p, bit));
    }

    /// `p + i` equals `q + i` for `i < len`, stored compactly without bit-by-bit expansion.
    pub fn equal_run(&mut self, p: usize, q: usize, len: usize) {
        if len == 0 {
            return;
        }
        if len == 64 && (p & 63) == 0 && (q & 63) == 0 {
            self.word_copies.push((p >> 6, q >> 6));
        } else if len <= 64 {
            self.subword_copies.push((p, q, len as u8));
        } else {
            self.strided_copies.push(StridedCopy {
                src_bit: p,
                src_stride: 0,
                dst_bit: q,
                dst_stride: 0,
                count: 1,
                bit_width: len,
            });
        }
    }

    /// Bits `p + i` hold the low `len` bits of `value` (`len <= 64`), least significant first.
    pub fn fix_word(&mut self, p: usize, value: u64, len: usize) {
        assert!(len <= 64, "fix_word length must be <= 64");
        if len == 0 {
            return;
        }
        if len == 64 && (p & 63) == 0 {
            self.fixed_words.push((p >> 6, value));
        } else {
            let masked = value & mask_u64_bits(len as u8);
            self.subword_fixed.push((p, masked, len as u8));
        }
    }

    /// Contiguous aligned 64-bit word slice copy: `word_count` words from `src_bit` to `dst_bit`.
    pub fn equal_word_slice(&mut self, src_bit: usize, dst_bit: usize, word_count: usize) {
        assert!((src_bit & 63) == 0 && (dst_bit & 63) == 0, "word slice endpoints must be 64-bit aligned");
        if word_count == 0 {
            return;
        }
        if word_count == 1 {
            self.word_copies.push((src_bit >> 6, dst_bit >> 6));
        } else {
            self.strided_copies.push(StridedCopy {
                src_bit,
                src_stride: 64,
                dst_bit,
                dst_stride: 64,
                count: word_count,
                bit_width: 64,
            });
        }
    }

    /// Strided bit/word copy block: `count` instances of `bit_width` contiguous bits.
    pub fn equal_strided(
        &mut self,
        src_bit: usize,
        src_stride: usize,
        dst_bit: usize,
        dst_stride: usize,
        count: usize,
        bit_width: usize,
    ) {
        if count == 0 || bit_width == 0 {
            return;
        }
        if count == 1 {
            self.equal_run(src_bit, dst_bit, bit_width);
        } else {
            self.strided_copies.push(StridedCopy { src_bit, src_stride, dst_bit, dst_stride, count, bit_width });
        }
    }

    /// Strided all-zero fixed bit-run block: `count` instances of `bit_width` zero bits.
    pub fn fix_zero_strided(&mut self, start_bit: usize, stride: usize, count: usize, bit_width: usize) {
        if count == 0 || bit_width == 0 {
            return;
        }
        if count == 1 && bit_width <= 64 {
            self.fix_word(start_bit, 0, bit_width);
        } else {
            self.strided_zeros.push(StridedZero { start_bit, stride, count, bit_width });
        }
    }

    /// Strided 64-bit aligned constant word slice: `values[k]` pinned at `start_bit + k * (stride_words << 6)`.
    pub fn fix_word_slice(&mut self, start_bit: usize, stride_words: usize, values: Vec<u64>) {
        assert!((start_bit & 63) == 0, "fixed word slice start must be 64-bit aligned");
        if values.is_empty() {
            return;
        }
        if values.len() == 1 {
            self.fixed_words.push((start_bit >> 6, values[0]));
        } else {
            self.fixed_word_slices.push(FixedWordSlice { start_bit, stride_words, values });
        }
    }

    /// Whether `table` satisfies every constraint.
    pub fn holds(&self, table: &Bits<'_>) -> bool {
        let size = 1usize << table.layout.bit_vars();
        let num_words = table.layout.words();
        if !self.equal.iter().all(|&(p, q)| p < size && q < size && table.bit(p) == table.bit(q)) {
            return false;
        }
        if !self.fixed.iter().all(|&(p, c)| p < size && table.bit(p) == c) {
            return false;
        }
        if !self.word_copies.iter().all(|&(wp, wq)| wp < num_words && wq < num_words && table.words[wp] == table.words[wq])
        {
            return false;
        }
        if !self.fixed_words.iter().all(|&(wp, v)| wp < num_words && table.words[wp] == v) {
            return false;
        }
        for &(p, q, len) in &self.subword_copies {
            let l = len as usize;
            if l == 0 || l > 64 || p + l > size || q + l > size {
                return false;
            }
            for b in 0..l {
                if table.bit(p + b) != table.bit(q + b) {
                    return false;
                }
            }
        }
        for &(p, val, len) in &self.subword_fixed {
            let l = len as usize;
            if l == 0 || l > 64 || p + l > size {
                return false;
            }
            for b in 0..l {
                if table.bit(p + b) != (((val >> b) & 1) == 1) {
                    return false;
                }
            }
        }
        for sc in &self.strided_copies {
            if sc.count == 0 || sc.bit_width == 0 {
                continue;
            }
            if sc.bit_width == 64
                && (sc.src_bit & 63) == 0
                && (sc.dst_bit & 63) == 0
                && (sc.src_stride & 63) == 0
                && (sc.dst_stride & 63) == 0
            {
                let (sw0, ss) = (sc.src_bit >> 6, sc.src_stride >> 6);
                let (dw0, ds) = (sc.dst_bit >> 6, sc.dst_stride >> 6);
                for k in 0..sc.count {
                    let sw = sw0 + k * ss;
                    let dw = dw0 + k * ds;
                    if sw >= num_words || dw >= num_words || table.words[sw] != table.words[dw] {
                        return false;
                    }
                }
            } else {
                for k in 0..sc.count {
                    let sp = sc.src_bit + k * sc.src_stride;
                    let dp = sc.dst_bit + k * sc.dst_stride;
                    if sp + sc.bit_width > size || dp + sc.bit_width > size {
                        return false;
                    }
                    for b in 0..sc.bit_width {
                        if table.bit(sp + b) != table.bit(dp + b) {
                            return false;
                        }
                    }
                }
            }
        }
        for sz in &self.strided_zeros {
            if sz.count == 0 || sz.bit_width == 0 {
                continue;
            }
            for k in 0..sz.count {
                let sp = sz.start_bit + k * sz.stride;
                if sp + sz.bit_width > size {
                    return false;
                }
                for b in 0..sz.bit_width {
                    if table.bit(sp + b) {
                        return false;
                    }
                }
            }
        }
        for fs in &self.fixed_word_slices {
            if (fs.start_bit & 63) != 0 {
                return false;
            }
            let w0 = fs.start_bit >> 6;
            for (k, &val) in fs.values.iter().enumerate() {
                let w = w0 + k * fs.stride_words;
                if w >= num_words || table.words[w] != val {
                    return false;
                }
            }
        }
        true
    }

    fn legacy_count(&self) -> usize {
        self.equal.len() + self.fixed.len()
    }

    /// Which blocks of `cover` hold a constrained position, read off the public lists without
    /// expanding the compact descriptors. Call after [`Self::validate_bounds`].
    pub fn touched_blocks(&self, cover: &[(usize, usize)]) -> Vec<bool> {
        let mut t = vec![false; cover.len()];
        for &(p, q) in &self.equal {
            mark_range(cover, &mut t, p, 1);
            mark_range(cover, &mut t, q, 1);
        }
        for &(p, _) in &self.fixed {
            mark_range(cover, &mut t, p, 1);
        }
        for &(wp, wq) in &self.word_copies {
            mark_range(cover, &mut t, wp << 6, 64);
            mark_range(cover, &mut t, wq << 6, 64);
        }
        for &(wp, _) in &self.fixed_words {
            mark_range(cover, &mut t, wp << 6, 64);
        }
        for &(p, q, len) in &self.subword_copies {
            mark_range(cover, &mut t, p, len as usize);
            mark_range(cover, &mut t, q, len as usize);
        }
        for &(p, _, len) in &self.subword_fixed {
            mark_range(cover, &mut t, p, len as usize);
        }
        for sc in &self.strided_copies {
            mark_progression(cover, &mut t, sc.src_bit, sc.src_stride, sc.count, sc.bit_width);
            mark_progression(cover, &mut t, sc.dst_bit, sc.dst_stride, sc.count, sc.bit_width);
        }
        for sz in &self.strided_zeros {
            mark_progression(cover, &mut t, sz.start_bit, sz.stride, sz.count, sz.bit_width);
        }
        for fs in &self.fixed_word_slices {
            mark_progression(cover, &mut t, fs.start_bit, fs.stride_words << 6, fs.values.len(), 64);
        }
        t
    }

    fn validate_bounds(&self, layout: &Layout) -> Result<(), WiringError> {
        let size = 1usize << layout.bit_vars();
        let num_words = layout.words();
        if self.equal.iter().any(|&(p, q)| p >= size || q >= size)
            || self.fixed.iter().any(|&(p, _)| p >= size)
            || self.word_copies.iter().any(|&(wp, wq)| wp >= num_words || wq >= num_words)
            || self.fixed_words.iter().any(|&(wp, _)| wp >= num_words)
        {
            return Err(WiringError::Position);
        }
        for &(p, q, len) in &self.subword_copies {
            let l = len as usize;
            if l == 0 || l > 64 || p.checked_add(l).is_none_or(|e| e > size) || q.checked_add(l).is_none_or(|e| e > size) {
                return Err(WiringError::Position);
            }
        }
        for &(p, _, len) in &self.subword_fixed {
            let l = len as usize;
            if l == 0 || l > 64 || p.checked_add(l).is_none_or(|e| e > size) {
                return Err(WiringError::Position);
            }
        }
        for sc in &self.strided_copies {
            if sc.count == 0 || sc.bit_width == 0 {
                continue;
            }
            let last_src = (sc.count - 1)
                .checked_mul(sc.src_stride)
                .and_then(|s| s.checked_add(sc.src_bit))
                .and_then(|s| s.checked_add(sc.bit_width));
            let last_dst = (sc.count - 1)
                .checked_mul(sc.dst_stride)
                .and_then(|s| s.checked_add(sc.dst_bit))
                .and_then(|s| s.checked_add(sc.bit_width));
            if last_src.is_none_or(|e| e > size) || last_dst.is_none_or(|e| e > size) {
                return Err(WiringError::Position);
            }
        }
        for sz in &self.strided_zeros {
            if sz.count == 0 || sz.bit_width == 0 {
                continue;
            }
            let last = (sz.count - 1)
                .checked_mul(sz.stride)
                .and_then(|s| s.checked_add(sz.start_bit))
                .and_then(|s| s.checked_add(sz.bit_width));
            if last.is_none_or(|e| e > size) {
                return Err(WiringError::Position);
            }
        }
        for fs in &self.fixed_word_slices {
            if (fs.start_bit & 63) != 0 {
                return Err(WiringError::Position);
            }
            if !fs.values.is_empty() {
                let last_w = (fs.values.len() - 1)
                    .checked_mul(fs.stride_words)
                    .and_then(|s| s.checked_add(fs.start_bit >> 6));
                if last_w.is_none_or(|w| w >= num_words) {
                    return Err(WiringError::Position);
                }
            }
        }
        Ok(())
    }

    /// Absorb the constraints and draw the challenge weights.
    fn weights(&self, layout: &Layout, t: &mut BinTranscript) -> Result<WiringChallenges, WiringError> {
        self.validate_bounds(layout)?;
        if self.is_legacy_flat() {
            let mut bytes = Vec::with_capacity(16 + 16 * self.equal.len() + 9 * self.fixed.len());
            bytes.extend_from_slice(&(self.equal.len() as u64).to_le_bytes());
            bytes.extend_from_slice(&(self.fixed.len() as u64).to_le_bytes());
            for &(p, q) in &self.equal {
                bytes.extend_from_slice(&(p as u64).to_le_bytes());
                bytes.extend_from_slice(&(q as u64).to_le_bytes());
            }
            for &(p, c) in &self.fixed {
                bytes.extend_from_slice(&(p as u64).to_le_bytes());
                bytes.push(c as u8);
            }
            t.absorb_header(LABEL, &bytes);
            drop(bytes);
            let mu = self.legacy_count().max(1).next_power_of_two().trailing_zeros() as usize;
            let r = t.challenge_exts(mu);
            let e = EqWeights::new(&r);
            return Ok(WiringChallenges { r, legacy_e: Some(e), blocks: Vec::new() });
        }

        let (placed_raw, mu) = self.place_compact_blocks()?;
        let mut bytes = Vec::with_capacity(
            72 + 16 * (self.equal.len() + self.word_copies.len() + self.fixed_words.len())
                + 9 * self.fixed.len()
                + 17 * (self.subword_copies.len() + self.subword_fixed.len())
                + 48 * self.strided_copies.len()
                + 32 * self.strided_zeros.len()
                + 24 * self.fixed_word_slices.len()
                + 8 * self.fixed_word_slices.iter().map(|s| s.values.len()).sum::<usize>(),
        );
        for len in [
            self.equal.len(),
            self.fixed.len(),
            self.word_copies.len(),
            self.fixed_words.len(),
            self.subword_copies.len(),
            self.subword_fixed.len(),
            self.strided_copies.len(),
            self.strided_zeros.len(),
            self.fixed_word_slices.len(),
        ] {
            bytes.extend_from_slice(&(len as u64).to_le_bytes());
        }
        for &(p, q) in &self.equal {
            bytes.extend_from_slice(&(p as u64).to_le_bytes());
            bytes.extend_from_slice(&(q as u64).to_le_bytes());
        }
        for &(p, c) in &self.fixed {
            bytes.extend_from_slice(&(p as u64).to_le_bytes());
            bytes.push(c as u8);
        }
        for &(wp, wq) in &self.word_copies {
            bytes.extend_from_slice(&(wp as u64).to_le_bytes());
            bytes.extend_from_slice(&(wq as u64).to_le_bytes());
        }
        for &(wp, v) in &self.fixed_words {
            bytes.extend_from_slice(&(wp as u64).to_le_bytes());
            bytes.extend_from_slice(&v.to_le_bytes());
        }
        for &(p, q, len) in &self.subword_copies {
            bytes.extend_from_slice(&(p as u64).to_le_bytes());
            bytes.extend_from_slice(&(q as u64).to_le_bytes());
            bytes.push(len);
        }
        for &(p, v, len) in &self.subword_fixed {
            bytes.extend_from_slice(&(p as u64).to_le_bytes());
            bytes.extend_from_slice(&(v & mask_u64_bits(len)).to_le_bytes());
            bytes.push(len);
        }
        for sc in &self.strided_copies {
            for v in [sc.src_bit, sc.src_stride, sc.dst_bit, sc.dst_stride, sc.count, sc.bit_width] {
                bytes.extend_from_slice(&(v as u64).to_le_bytes());
            }
        }
        for sz in &self.strided_zeros {
            for v in [sz.start_bit, sz.stride, sz.count, sz.bit_width] {
                bytes.extend_from_slice(&(v as u64).to_le_bytes());
            }
        }
        for fs in &self.fixed_word_slices {
            bytes.extend_from_slice(&(fs.start_bit as u64).to_le_bytes());
            bytes.extend_from_slice(&(fs.stride_words as u64).to_le_bytes());
            bytes.extend_from_slice(&(fs.values.len() as u64).to_le_bytes());
            for &v in &fs.values {
                bytes.extend_from_slice(&v.to_le_bytes());
            }
        }
        t.absorb_header(LABEL_COMPACT, &bytes);
        drop(bytes);

        let r = t.challenge_exts(mu);
        let blocks = placed_raw
            .into_iter()
            .map(|(kind, base, b_vars, _k_vars, vars)| PlacedBlock {
                kind,
                b_vars,
                vars,
                hi_scale: eq_at_index_safe(&r[vars..], base >> vars),
            })
            .collect();
        Ok(WiringChallenges { r, legacy_e: None, blocks })
    }

    /// `sum_{constants with c_i = 1} e_i`.
    fn target(&self, ch: &WiringChallenges) -> BinExt {
        if let Some(e) = &ch.legacy_e {
            let base = self.equal.len();
            return self
                .fixed
                .iter()
                .enumerate()
                .filter(|(_, (_, c))| *c)
                .fold(BinExt::ZERO, |acc, (k, _)| acc ^ e.at(base + k));
        }
        let r = &ch.r;
        let eq_r6 = if r.len() >= 6 { Some(eq_table(&r[..6])) } else { None };
        let mut acc = BinExt::ZERO;
        for blk in &ch.blocks {
            if blk.hi_scale == BinExt::ZERO {
                continue;
            }
            let r_k = &r[blk.b_vars..blk.vars];
            let contrib = match blk.kind {
                BlockKind::LegacyFixed => {
                    let ek = EqWeights::new(r_k);
                    self.fixed
                        .iter()
                        .enumerate()
                        .filter(|(_, (_, c))| *c)
                        .fold(BinExt::ZERO, |s, (k, _)| s ^ ek.at(k))
                }
                BlockKind::FixedWords => {
                    let ek = EqWeights::new(r_k);
                    target_words_xor(&ek, eq_r6.as_ref().unwrap(), self.fixed_words.iter().enumerate().map(|(k, &(_, v))| (k, v)))
                }
                BlockKind::SubwordFixed => {
                    let ek = EqWeights::new(r_k);
                    target_words_xor(
                        &ek,
                        eq_r6.as_ref().unwrap(),
                        self.subword_fixed.iter().enumerate().map(|(k, &(_, v, len))| (k, v & mask_u64_bits(len))),
                    )
                }
                BlockKind::FixedWordSlice(idx) => {
                    let ek = EqWeights::new(r_k);
                    target_words_xor(
                        &ek,
                        eq_r6.as_ref().unwrap(),
                        self.fixed_word_slices[idx].values.iter().copied().enumerate(),
                    )
                }
                BlockKind::LegacyEqual
                | BlockKind::WordCopies
                | BlockKind::SubwordCopies
                | BlockKind::StridedCopy(_)
                | BlockKind::StridedZero(_) => BinExt::ZERO,
            };
            acc ^= blk.hi_scale * contrib;
        }
        acc
    }

    /// Hand every nonzero contribution `(x, e)` to `W(x)` to `emit` (a position may be handed
    /// several contributions, which add).
    fn for_each_weight(&self, ch: &WiringChallenges, mut emit: impl FnMut(usize, BinExt)) {
        if let Some(e) = &ch.legacy_e {
            for (i, &(p, q)) in self.equal.iter().enumerate() {
                emit(p, e.at(i));
                emit(q, e.at(i));
            }
            for (k, &(p, _)) in self.fixed.iter().enumerate() {
                emit(p, e.at(self.equal.len() + k));
            }
            return;
        }
        let r = &ch.r;
        let eq_r6 = if r.len() >= 6 { Some(eq_table(&r[..6])) } else { None };
        for blk in &ch.blocks {
            if blk.hi_scale == BinExt::ZERO {
                continue;
            }
            let hi = blk.hi_scale;
            let r_b = &r[..blk.b_vars];
            let r_k = &r[blk.b_vars..blk.vars];
            let ek = EqWeights::new(r_k);
            match blk.kind {
                BlockKind::LegacyEqual => {
                    for (k, &(p, q)) in self.equal.iter().enumerate() {
                        let e = hi * ek.at(k);
                        emit(p, e);
                        emit(q, e);
                    }
                }
                BlockKind::LegacyFixed => {
                    for (k, &(p, _)) in self.fixed.iter().enumerate() {
                        emit(p, hi * ek.at(k));
                    }
                }
                BlockKind::WordCopies => {
                    let eq6 = eq_r6.as_ref().unwrap();
                    for (k, &(wp, wq)) in self.word_copies.iter().enumerate() {
                        let e = hi * ek.at(k);
                        for b in 0..64 {
                            let eb = e * eq6[b];
                            emit((wp << 6) + b, eb);
                            emit((wq << 6) + b, eb);
                        }
                    }
                }
                BlockKind::FixedWords => {
                    let eq6 = eq_r6.as_ref().unwrap();
                    for (k, &(wp, _)) in self.fixed_words.iter().enumerate() {
                        let e = hi * ek.at(k);
                        for b in 0..64 {
                            emit((wp << 6) + b, e * eq6[b]);
                        }
                    }
                }
                BlockKind::SubwordCopies => {
                    let eq6 = eq_r6.as_ref().unwrap();
                    for (k, &(p, q, len)) in self.subword_copies.iter().enumerate() {
                        let e = hi * ek.at(k);
                        for b in 0..len as usize {
                            let eb = e * eq6[b];
                            emit(p + b, eb);
                            emit(q + b, eb);
                        }
                    }
                }
                BlockKind::SubwordFixed => {
                    let eq6 = eq_r6.as_ref().unwrap();
                    for (k, &(p, _, len)) in self.subword_fixed.iter().enumerate() {
                        let e = hi * ek.at(k);
                        for b in 0..len as usize {
                            emit(p + b, e * eq6[b]);
                        }
                    }
                }
                BlockKind::StridedCopy(idx) => {
                    let sc = &self.strided_copies[idx];
                    let eq_b = eq_table(r_b);
                    for k in 0..sc.count {
                        let e = hi * ek.at(k);
                        let sp = sc.src_bit + k * sc.src_stride;
                        let dp = sc.dst_bit + k * sc.dst_stride;
                        for b in 0..sc.bit_width {
                            let eb = e * eq_b[b];
                            emit(sp + b, eb);
                            emit(dp + b, eb);
                        }
                    }
                }
                BlockKind::StridedZero(idx) => {
                    let sz = &self.strided_zeros[idx];
                    let eq_b = eq_table(r_b);
                    for k in 0..sz.count {
                        let e = hi * ek.at(k);
                        let sp = sz.start_bit + k * sz.stride;
                        for b in 0..sz.bit_width {
                            emit(sp + b, e * eq_b[b]);
                        }
                    }
                }
                BlockKind::FixedWordSlice(idx) => {
                    let fs = &self.fixed_word_slices[idx];
                    let eq6 = eq_r6.as_ref().unwrap();
                    let w0 = fs.start_bit >> 6;
                    for k in 0..fs.values.len() {
                        let e = hi * ek.at(k);
                        let base = (w0 + k * fs.stride_words) << 6;
                        for b in 0..64 {
                            emit(base + b, e * eq6[b]);
                        }
                    }
                }
            }
        }
    }

    /// One degree-2 sumcheck of `sum_{x < 2^v} w(x) m(x) = claim`, `m` the `2^v` bits of `words`.
    /// Returns the rounds, the point and `m~(point)`.
    fn block_sumcheck(
        words: &[u64],
        mut w: Vec<BinExt>,
        mut claim: BinExt,
        t: &mut BinTranscript,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
        let n = w.len().trailing_zeros() as usize;
        // Round 0 reads the block as bits.
        let (mut c0, mut c2) = (BinExt::ZERO, BinExt::ZERO);
        for (j, pair) in w.chunks_exact(2).enumerate() {
            let bits = (words[j / 32] >> (2 * (j % 32))) & 3;
            if bits & 1 == 1 {
                c0 ^= pair[0];
            }
            if bits == 1 || bits == 2 {
                c2 ^= pair[0] ^ pair[1];
            }
        }
        let mut rounds = Vec::with_capacity(n);
        let mut point = Vec::with_capacity(n);
        let mut step = |c0: BinExt, c2: BinExt, claim: &mut BinExt, t: &mut BinTranscript| {
            t.absorb_ext(LABEL_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            *claim = c0 ^ (r * ((*claim ^ c2) ^ (r * c2)));
            rounds.push([c0, c2]);
            point.push(r);
            r
        };
        let r = step(c0, c2, &mut claim, t);
        // `lo + r (lo + hi)` for the bit pair `lo | hi << 1`.
        let folded = [BinExt::ZERO, BinExt::ONE ^ r, r, BinExt::ONE];
        let mut m: Vec<BinExt> =
            (0..1usize << (n - 1)).map(|j| folded[((words[j / 32] >> (2 * (j % 32))) & 3) as usize]).collect();
        w = fold(&w, r);
        for _ in 1..n {
            let [c0, c2] = if w.len() >= 1 << 12 {
                dsig_field::sumcheck::quadratic_message(&w, &m)
            } else {
                pair_products_c02(&w, &m)
            };
            let r = step(c0, c2, &mut claim, t);
            w = fold(&w, r);
            m = fold(&m, r);
        }
        (rounds, point, m[0])
    }
}

/// `point || sel`, the table point of a block point: `sel` the block's offset bits.
fn block_table_point(point: &[BinExt], off: usize, vars: usize, n: usize) -> Vec<BinExt> {
    let sel = off >> vars;
    point.iter().copied().chain((0..n - vars).map(|i| BinExt::from_bit((sel >> i) & 1 == 1))).collect()
}

impl CoProver for Wiring {
    type Proof = WiringProof;
    type Error = WiringError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(WiringProof, Vec<Claim>), WiringError> {
        let n = table.layout.bit_vars();
        let ch = self.weights(table.layout, t)?;
        let cover = cover(table.layout);
        let touched = self.touched_blocks(&cover);
        let blocks: Vec<usize> = (0..cover.len()).filter(|&i| touched[i]).collect();
        let mut slot = vec![usize::MAX; cover.len()];
        for (j, &i) in blocks.iter().enumerate() {
            slot[i] = j;
        }

        // `W` restricted to each touched block, dense over the block only.
        let mut w: Vec<Vec<BinExt>> = blocks.iter().map(|&i| vec![BinExt::ZERO; 1 << cover[i].1]).collect();
        let (mut last, mut stray) = (0usize, false);
        self.for_each_weight(&ch, |pos, e| {
            let (off, vars) = cover[last];
            if pos < off || pos >= off + (1 << vars) {
                last = block_of(&cover, pos);
            }
            match slot[last] {
                usize::MAX => stray = true,
                j => w[j][pos - cover[last].0] ^= e,
            }
        });
        if stray {
            // `touched_blocks` and `for_each_weight` disagree: a bug here, never the prover's input.
            return Err(WiringError::Shape);
        }

        let block_words = |i: usize| {
            let (off, vars) = cover[i];
            &table.words[off >> 6..(off + (1 << vars)) >> 6]
        };
        let sums: Vec<BinExt> = blocks
            .iter()
            .zip(&w)
            .map(|(&i, wb)| {
                let mut acc = BinExt::ZERO;
                for (k, &word) in block_words(i).iter().enumerate() {
                    let mut bits = word;
                    while bits != 0 {
                        acc ^= wb[(k << 6) | bits.trailing_zeros() as usize];
                        bits &= bits - 1;
                    }
                }
                acc
            })
            .collect();
        t.absorb_ext(LABEL_PARTS, &sums);

        let mut parts = Vec::with_capacity(blocks.len());
        let mut claims = Vec::with_capacity(blocks.len());
        for ((&i, wb), &sum) in blocks.iter().zip(w).zip(&sums) {
            let (off, vars) = cover[i];
            let (rounds, point, value) = Self::block_sumcheck(block_words(i), wb, sum, t);
            t.absorb_ext(LABEL_VALUE, &[value]);
            claims.push((block_table_point(&point, off, vars, n), value));
            parts.push(WiringPart { sum, rounds, value });
        }
        Ok((WiringProof { parts }, claims))
    }
}

impl CoVerifier for Wiring {
    type Proof = WiringProof;
    type Error = WiringError;

    fn verify(&self, layout: &Layout, proof: &WiringProof, t: &mut BinTranscript) -> Result<Vec<Claim>, WiringError> {
        let n = layout.bit_vars();
        let ch = self.weights(layout, t)?;
        let cover = cover(layout);
        let touched = self.touched_blocks(&cover);
        let blocks: Vec<usize> = (0..cover.len()).filter(|&i| touched[i]).collect();
        if proof.parts.len() != blocks.len()
            || blocks.iter().zip(&proof.parts).any(|(&i, part)| part.rounds.len() != cover[i].1)
        {
            return Err(WiringError::Shape);
        }
        let sums: Vec<BinExt> = proof.parts.iter().map(|p| p.sum).collect();
        if sums.iter().fold(BinExt::ZERO, |a, &x| a ^ x) != self.target(&ch) {
            return Err(WiringError::Final);
        }
        t.absorb_ext(LABEL_PARTS, &sums);

        let mut claims = Vec::with_capacity(blocks.len());
        for (&i, part) in blocks.iter().zip(&proof.parts) {
            let (off, vars) = cover[i];
            let mut claim = part.sum;
            let mut point = Vec::with_capacity(vars);
            for &[c0, c2] in &part.rounds {
                t.absorb_ext(LABEL_ROUND, &[c0, c2]);
                let r = t.challenge_ext();
                claim = c0 ^ (r * ((claim ^ c2) ^ (r * c2)));
                point.push(r);
            }
            t.absorb_ext(LABEL_VALUE, &[part.value]);
            let full = block_table_point(&point, off, vars, n);
            if claim != self.eval_weight_at_rho(&ch, &full) * part.value {
                return Err(WiringError::Final);
            }
            claims.push((full, part.value));
        }
        Ok(claims)
    }
}

// ------------------------------------------------------------------------------------------------
// 64-bit word wiring (`WordWiring`)
// ------------------------------------------------------------------------------------------------

pub const LABEL_WORD_WIRING: &[u8] = b"dsig-spine/word-wiring";
pub const LABEL_WORD_WIRING_ROUND: &[u8] = b"dsig-spine/word-wiring/round";
pub const LABEL_WORD_WIRING_VALUE: &[u8] = b"dsig-spine/word-wiring/value";

/// Copy and constant constraints on aligned 64-bit table words (`0 .. layout.words()`).
///
/// Enforces `table.words[wp] == table.words[wq]` across all 64 bits and
/// `table.words[wp] == const_u64` across all 64 bits in `O(M + n)` verifier work (`64x` fewer
/// constraints than bit-level [`Wiring`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WordWiring {
    pub equal_words: Vec<(usize, usize)>,
    pub fixed_words: Vec<(usize, u64)>,
}

/// Proof produced by [`WordWiring`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordWiringProof {
    pub rounds: Vec<[BinExt; 2]>,
    /// `m~(rho)`.
    pub value: BinExt,
}

impl WordWiringProof {
    pub fn byte_len(&self) -> usize {
        dsig_binfield::BIN_EXT_BYTES * (2 * self.rounds.len() + 1)
    }

    /// Length of [`Self::to_bytes`]: `u32` round count followed by [`Self::byte_len`].
    pub fn wire_len(&self) -> usize {
        4 + self.byte_len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_len());
        let rounds = u32::try_from(self.rounds.len()).expect("fewer than 2^32 rounds");
        out.extend_from_slice(&rounds.to_le_bytes());
        for [c0, c2] in &self.rounds {
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
        }
        out.extend_from_slice(&self.value.to_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        const E: usize = dsig_binfield::BIN_EXT_BYTES;
        let (count, rest) = bytes.split_first_chunk::<4>()?;
        let rounds = u32::from_le_bytes(*count) as usize;
        if rest.len() != rounds.checked_mul(2 * E)?.checked_add(E)? {
            return None;
        }
        let ext = |i: usize| BinExt::from_bytes(rest[i * E..(i + 1) * E].try_into().expect("40 bytes"));
        Some(Self { rounds: (0..rounds).map(|r| [ext(2 * r), ext(2 * r + 1)]).collect(), value: ext(2 * rounds) })
    }
}

impl WordWiring {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn equal(&mut self, wp: usize, wq: usize) {
        self.equal_words.push((wp, wq));
    }

    pub fn equal_word(&mut self, wp: usize, wq: usize) {
        self.equal_words.push((wp, wq));
    }

    pub fn equal_run(&mut self, wp: usize, wq: usize, len_words: usize) {
        self.equal_words.extend((0..len_words).map(|i| (wp + i, wq + i)));
    }

    pub fn equal_word_run(&mut self, wp: usize, wq: usize, len_words: usize) {
        self.equal_run(wp, wq, len_words);
    }

    pub fn fix(&mut self, wp: usize, value: u64) {
        self.fixed_words.push((wp, value));
    }

    pub fn fix_word(&mut self, wp: usize, value: u64) {
        self.fixed_words.push((wp, value));
    }

    pub fn fix_words(&mut self, wp: usize, values: &[u64]) {
        self.fixed_words.extend(values.iter().copied().enumerate().map(|(i, v)| (wp + i, v)));
    }

    /// Whether `table` satisfies every 64-bit word copy and constant constraint.
    pub fn holds(&self, table: &Bits<'_>) -> bool {
        let num_words = table.layout.words();
        self.equal_words.iter().all(|&(wp, wq)| wp < num_words && wq < num_words && table.words[wp] == table.words[wq])
            && self.fixed_words.iter().all(|&(wp, c)| wp < num_words && table.words[wp] == c)
    }

    fn count(&self) -> usize {
        self.equal_words.len() + self.fixed_words.len()
    }

    /// Canonical 32-byte `TurboSHAKE256` (`DOMAIN_GATE_TABLE`) digest of the public word wiring
    /// constraints (`u64_le(equal_len) || u64_le(fixed_len) || equal_pairs || fixed_pairs`),
    /// keeping Fiat-Shamir absorption `O(1)` (`32` bytes) for recursive in-circuit verification.
    pub fn digest(&self) -> [u8; 32] {
        let mut bytes = Vec::with_capacity(16 + 16 * (self.equal_words.len() + self.fixed_words.len()));
        bytes.extend_from_slice(&(self.equal_words.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&(self.fixed_words.len() as u64).to_le_bytes());
        for &(wp, wq) in &self.equal_words {
            bytes.extend_from_slice(&(wp as u64).to_le_bytes());
            bytes.extend_from_slice(&(wq as u64).to_le_bytes());
        }
        for &(wp, c) in &self.fixed_words {
            bytes.extend_from_slice(&(wp as u64).to_le_bytes());
            bytes.extend_from_slice(&c.to_le_bytes());
        }
        let mut out = [0u8; 32];
        dsig_field::keccak::turboshake256(&bytes, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut out);
        out
    }

    /// Absorb the 32-byte constraint digest and draw `(e_i, tau_b)` where `e_i = eq(tau_i, i)` and `tau_b in E^6`.
    fn weights(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), WiringError> {
        let num_words = layout.words();
        if self.equal_words.iter().any(|&(wp, wq)| wp >= num_words || wq >= num_words)
            || self.fixed_words.iter().any(|&(wp, _)| wp >= num_words)
        {
            return Err(WiringError::Position);
        }
        t.absorb_digest32(LABEL_WORD_WIRING, &self.digest());
        let mu = self.count().max(1).next_power_of_two().trailing_zeros() as usize;
        let tau_i = t.challenge_exts(mu);
        let tau_b = t.challenge_exts(6);
        Ok((eq_table(&tau_i), tau_b))
    }

    /// `sum_{k} e_{E + k} * mle_u64(c_k, tau_b)` computed in 64 field multiplications.
    fn target(&self, e: &[BinExt], eq_tau_b: &[BinExt]) -> BinExt {
        let base = self.equal_words.len();
        let mut bit_acc = [BinExt::ZERO; 64];
        for (k, &(_, mut c)) in self.fixed_words.iter().enumerate() {
            let ek = e[base + k];
            while c != 0 {
                let b = c.trailing_zeros() as usize;
                bit_acc[b] ^= ek;
                c &= c - 1;
            }
        }
        (0..64).fold(BinExt::ZERO, |acc, b| acc ^ (eq_tau_b[b] * bit_acc[b]))
    }
}

impl CoProver for WordWiring {
    type Proof = WordWiringProof;
    type Error = WiringError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(WordWiringProof, Vec<Claim>), WiringError> {
        let n = table.layout.bit_vars();
        let num_words = table.layout.words();
        let (e, tau_b) = self.weights(table.layout, t)?;
        let eq_tau_b = eq_table(&tau_b);
        let mut claim = self.target(&e, &eq_tau_b);

        // Accumulate word-level weights `W_word[w]` (`1/64` of bit-table size) and 64-element bit sum
        // `S[b] = sum_w W_word[w] * bit(words[w], b)` for the first 6 rounds.
        let mut w_word = vec![BinExt::ZERO; num_words];
        for (i, &(wp, wq)) in self.equal_words.iter().enumerate() {
            w_word[wp] ^= e[i];
            w_word[wq] ^= e[i];
        }
        let base = self.equal_words.len();
        for (k, &(wp, _)) in self.fixed_words.iter().enumerate() {
            w_word[wp] ^= e[base + k];
        }

        let mut s_bits = vec![BinExt::ZERO; 64];
        for (w_idx, &ww) in w_word.iter().enumerate() {
            if ww == BinExt::ZERO {
                continue;
            }
            let mut bits = table.words[w_idx];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                s_bits[b] ^= ww;
                bits &= bits - 1;
            }
        }

        let mut rounds = Vec::with_capacity(n);
        let mut point = Vec::with_capacity(n);

        // Rounds 0..6: exact rank-1 bit-within-word sumcheck over `eq_tau_b[0..64]` and `s_bits[0..64]`.
        let mut cur_eq_b = eq_tau_b;
        for _ in 0..6 {
            let [c0, c2] = pair_products_c02(&cur_eq_b, &s_bits);
            t.absorb_ext(LABEL_WORD_WIRING_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            claim = c0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            rounds.push([c0, c2]);
            point.push(r);
            cur_eq_b = fold(&cur_eq_b, r);
            s_bits = fold(&s_bits, r);
        }
        let eq_lo_scale = cur_eq_b[0];

        // Materialize `m_word[w] = mle_u64(table.words[w], point[..6])` via 8-byte LUT and scale `w_word`.
        let eq6 = eq_table(&point[..6]);
        let mut lut = [[BinExt::ZERO; 256]; 8];
        for b in 0..8 {
            for m in 1usize..256 {
                let lsb = m.trailing_zeros() as usize;
                lut[b][m] = lut[b][m & (m - 1)] ^ eq6[8 * b + lsb];
            }
        }
        let mut m_word = vec![BinExt::ZERO; num_words];
        dsig_field::par::for_each_chunk_mut(&mut m_word, 1 << 11, |off, chunk| {
            for (i, slot) in chunk.iter_mut().enumerate() {
                let w = table.words[off + i];
                if w != 0 {
                    let bytes = w.to_le_bytes();
                    let mut acc = lut[0][bytes[0] as usize];
                    for b in 1..8 {
                        acc ^= lut[b][bytes[b] as usize];
                    }
                    *slot = acc;
                }
            }
        });
        for ww in &mut w_word {
            if *ww != BinExt::ZERO {
                *ww *= eq_lo_scale;
            }
        }

        // Rounds 6..n: word-index sumcheck at 1/64 table size.
        for _ in 6..n {
            let [c0, c2] = if w_word.len() >= 1 << 12 {
                dsig_field::sumcheck::quadratic_message(&w_word, &m_word)
            } else {
                pair_products_c02(&w_word, &m_word)
            };
            t.absorb_ext(LABEL_WORD_WIRING_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            claim = c0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            rounds.push([c0, c2]);
            point.push(r);
            w_word = fold(&w_word, r);
            m_word = fold(&m_word, r);
        }
        let value = m_word[0];
        t.absorb_ext(LABEL_WORD_WIRING_VALUE, &[value]);
        Ok((WordWiringProof { rounds, value }, vec![(point, value)]))
    }
}

impl CoVerifier for WordWiring {
    type Proof = WordWiringProof;
    type Error = WiringError;

    fn verify(&self, layout: &Layout, proof: &WordWiringProof, t: &mut BinTranscript) -> Result<Vec<Claim>, WiringError> {
        let n = layout.bit_vars();
        if proof.rounds.len() != n {
            return Err(WiringError::Shape);
        }
        let (e, tau_b) = self.weights(layout, t)?;
        let eq_tau_b = eq_table(&tau_b);
        let mut claim = self.target(&e, &eq_tau_b);
        let mut point = Vec::with_capacity(n);
        for &[c0, c2] in &proof.rounds {
            t.absorb_ext(LABEL_WORD_WIRING_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            claim = c0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            point.push(r);
        }
        t.absorb_ext(LABEL_WORD_WIRING_VALUE, &[proof.value]);

        let rho_lo = &point[..6];
        let rho_hi = &point[6..];
        let eq_lo_factor = eq_eval(&tau_b, rho_lo);
        let h = rho_hi.len() / 2;
        let (lo, hi) = (eq_table(&rho_hi[..h]), eq_table(&rho_hi[h..]));
        let at_word = |w: usize| lo[w & ((1 << h) - 1)] * hi[w >> h];
        let mut w_sum = BinExt::ZERO;
        for (i, &(wp, wq)) in self.equal_words.iter().enumerate() {
            w_sum ^= e[i] * (at_word(wp) ^ at_word(wq));
        }
        let base = self.equal_words.len();
        for (k, &(wp, _)) in self.fixed_words.iter().enumerate() {
            w_sum ^= e[base + k] * at_word(wp);
        }
        let w_eval = eq_lo_factor * w_sum;
        if claim != w_eval * proof.value {
            return Err(WiringError::Final);
        }
        Ok(vec![(point, proof.value)])
    }
}

/// The byte encoding shared by coprocessor proofs: `u32` little-endian counts and
/// [`BinExt::to_bytes`] elements, read back with an exact length.
///
/// A sumcheck transcript `rounds: &[Vec<BinExt>]` is `u32_le(rounds) u32_le(width)` followed by
/// `rounds * width` elements, round by round; `width` is `0` exactly when there are no rounds.
pub mod codec {
    use dsig_binfield::{BIN_EXT_BYTES, BinExt};

    #[derive(Default)]
    pub struct Writer(pub Vec<u8>);

    impl Writer {
        pub fn u32(&mut self, n: usize) {
            self.0.extend_from_slice(&u32::try_from(n).expect("count below 2^32").to_le_bytes());
        }

        pub fn ext(&mut self, e: BinExt) {
            self.0.extend_from_slice(&e.to_bytes());
        }

        pub fn exts(&mut self, es: &[BinExt]) {
            es.iter().for_each(|&e| self.ext(e));
        }

        /// Panics on rounds of unequal width, which no prover in this crate emits.
        pub fn rounds(&mut self, rounds: &[Vec<BinExt>]) {
            let width = rounds.first().map_or(0, Vec::len);
            assert!(rounds.iter().all(|r| r.len() == width), "sumcheck rounds of one width");
            self.u32(rounds.len());
            self.u32(width);
            rounds.iter().for_each(|r| self.exts(r));
        }
    }

    pub struct Reader<'a>(pub &'a [u8]);

    impl Reader<'_> {
        pub fn u32(&mut self) -> Option<usize> {
            let (head, rest) = self.0.split_first_chunk::<4>()?;
            self.0 = rest;
            Some(u32::from_le_bytes(*head) as usize)
        }

        pub fn ext(&mut self) -> Option<BinExt> {
            let (head, rest) = self.0.split_first_chunk::<BIN_EXT_BYTES>()?;
            self.0 = rest;
            Some(BinExt::from_bytes(head))
        }

        pub fn exts(&mut self, n: usize) -> Option<Vec<BinExt>> {
            if self.0.len() < n.checked_mul(BIN_EXT_BYTES)? {
                return None;
            }
            (0..n).map(|_| self.ext()).collect()
        }

        pub fn rounds(&mut self) -> Option<Vec<Vec<BinExt>>> {
            let (count, width) = (self.u32()?, self.u32()?);
            if (count == 0) != (width == 0) || self.0.len() < count.checked_mul(width)?.checked_mul(BIN_EXT_BYTES)? {
                return None;
            }
            (0..count).map(|_| self.exts(width)).collect()
        }

        /// `Some(())` iff every byte was read.
        pub fn finish(self) -> Option<()> {
            self.0.is_empty().then_some(())
        }
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-knowledge mode
// ------------------------------------------------------------------------------------------------

/// The wiring of a zero-knowledge spine: the same identity, summed with a masked sumcheck over
/// the whole table (the blinding half too, where `W` is zero), so its point has a uniform top
/// coordinate and its claim is hidden by the table's blinding half
/// ([`crate::zk::Blinding::Table`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiringZk<'a>(pub &'a Wiring);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiringZkProof {
    pub sumcheck: dsig_binfield::zk_sumcheck::ZkSumcheckProof,
    pub value: BinExt,
}

impl WiringZkProof {
    pub fn byte_len(&self) -> usize {
        self.sumcheck.byte_len() + dsig_binfield::BIN_EXT_BYTES
    }
}

/// Constraints per piece of [`WiringWeights`].
const WIRING_PIECE: usize = 1 << 14;

/// One piece of work inside compact [`WiringWeights`].
struct WeightPiece {
    block_idx: usize,
    start: usize,
    end: usize,
}

/// Precomputed word-chunk profile layout for one side of a `StridedCopy` / `StridedZero`.
enum StridedSidePlan {
    /// Stride is a multiple of 64 bits: each chunk `(word_delta, profile_id)` applies to all `k`.
    WordAligned { start_word: usize, word_stride: usize, chunks: Vec<(usize, usize)> },
    /// General bit stride fallback: emits unit profiles bit-by-bit.
    BitGeneral { start_bit: usize, stride: usize, bit_width: usize, eq_b: Vec<BinExt> },
}

enum BlockStreamPlan {
    LegacyEqual,
    LegacyFixed,
    WordCopies { pid: usize },
    FixedWords { pid: usize },
    SubwordCopies,
    SubwordFixed,
    StridedCopy { src: StridedSidePlan, dst: StridedSidePlan },
    StridedZero { side: StridedSidePlan },
    FixedWordSlice { slice_idx: usize, pid: usize },
}

struct BlockStream {
    hi_scale: BinExt,
    ek: EqWeights,
    plan: BlockStreamPlan,
}

/// Word-level streaming weights for [`WiringZk`] (`WordStreamOracle`).
///
/// Word-aligned 64-bit copies/constants share a single `eq(r[0..6], ·)` profile (64x fewer entries
/// than bit-by-bit unit profiles, hitting 8-wide SIMD `ByteLut::eval8_triple` continuously), and
/// short/unaligned runs share deduplicated per-`(bit_off, bit_width)` profiles.
struct WiringWeights<'w> {
    wiring: &'w Wiring,
    ch: &'w WiringChallenges,
    profiles: Vec<[BinExt; 64]>,
    unit_base: Option<usize>,
    /// Lookup `(pid0, pid1)` (`usize::MAX` if unused) for `(bit_off, len)` in `subword_*`.
    subword_pids: Vec<(usize, usize)>,
    streams: Vec<BlockStream>,
    pieces: Vec<WeightPiece>,
}

impl<'w> WiringWeights<'w> {
    fn push_profile(profiles: &mut Vec<[BinExt; 64]>, prof: [BinExt; 64]) -> usize {
        if let Some(pos) = profiles.iter().position(|p| p == &prof) {
            return pos;
        }
        let id = profiles.len();
        profiles.push(prof);
        id
    }

    fn ensure_units(profiles: &mut Vec<[BinExt; 64]>, unit_base: &mut Option<usize>) -> usize {
        if let Some(base) = *unit_base {
            return base;
        }
        let base = profiles.len();
        for b in 0..64 {
            profiles.push(core::array::from_fn(|j| BinExt::from_bit(j == b)));
        }
        *unit_base = Some(base);
        base
    }

    fn build_strided_side_plan(
        start_bit: usize,
        stride: usize,
        bit_width: usize,
        eq_b: &[BinExt],
        profiles: &mut Vec<[BinExt; 64]>,
        unit_base: &mut Option<usize>,
    ) -> StridedSidePlan {
        if (stride & 63) == 0 {
            let start_word = start_bit >> 6;
            let word_stride = stride >> 6;
            let mut chunks = Vec::new();
            let mut b = 0usize;
            while b < bit_width {
                let abs_bit = start_bit + b;
                let dw = (abs_bit >> 6) - start_word;
                let bit_off = abs_bit & 63;
                let take = (64 - bit_off).min(bit_width - b);
                let mut prof = [BinExt::ZERO; 64];
                for j in 0..take {
                    prof[bit_off + j] = eq_b[b + j];
                }
                let pid = Self::push_profile(profiles, prof);
                chunks.push((dw, pid));
                b += take;
            }
            StridedSidePlan::WordAligned { start_word, word_stride, chunks }
        } else {
            Self::ensure_units(profiles, unit_base);
            StridedSidePlan::BitGeneral { start_bit, stride, bit_width, eq_b: eq_b.to_vec() }
        }
    }

    fn new(wiring: &'w Wiring, ch: &'w WiringChallenges) -> Self {
        if ch.legacy_e.is_some() {
            let profiles = (0..64).map(|b| core::array::from_fn(|j| BinExt::from_bit(j == b))).collect();
            return Self {
                wiring,
                ch,
                profiles,
                unit_base: Some(0),
                subword_pids: Vec::new(),
                streams: Vec::new(),
                pieces: Vec::new(),
            };
        }

        let r = &ch.r;
        let eq_r6: Option<[BinExt; 64]> = (r.len() >= 6).then(|| eq_table(&r[..6]).try_into().unwrap());
        let mut profiles: Vec<[BinExt; 64]> = Vec::new();
        let mut unit_base: Option<usize> = None;
        let mut subword_pids = if !wiring.subword_copies.is_empty() || !wiring.subword_fixed.is_empty() {
            vec![(usize::MAX, usize::MAX); 64 * 65]
        } else {
            Vec::new()
        };
        let mut register_subword = |off: usize, len: usize, profiles: &mut Vec<[BinExt; 64]>| {
            let key = off * 65 + len;
            if subword_pids[key].0 != usize::MAX {
                return;
            }
            let eq6 = eq_r6.as_ref().unwrap();
            let take0 = (64 - off).min(len);
            let mut p0 = [BinExt::ZERO; 64];
            for j in 0..take0 {
                p0[off + j] = eq6[j];
            }
            let pid0 = Self::push_profile(profiles, p0);
            let pid1 = if take0 < len {
                let mut p1 = [BinExt::ZERO; 64];
                for j in take0..len {
                    p1[j - take0] = eq6[j];
                }
                Self::push_profile(profiles, p1)
            } else {
                usize::MAX
            };
            subword_pids[key] = (pid0, pid1);
        };
        for &(p, q, len) in &wiring.subword_copies {
            register_subword(p & 63, len as usize, &mut profiles);
            register_subword(q & 63, len as usize, &mut profiles);
        }
        for &(p, _, len) in &wiring.subword_fixed {
            register_subword(p & 63, len as usize, &mut profiles);
        }

        let mut streams = Vec::with_capacity(ch.blocks.len());
        let mut pieces = Vec::new();
        for blk in &ch.blocks {
            if blk.hi_scale == BinExt::ZERO {
                continue;
            }
            let r_b = &r[..blk.b_vars];
            let r_k = &r[blk.b_vars..blk.vars];
            let ek = EqWeights::new(r_k);
            let (count, plan) = match blk.kind {
                BlockKind::LegacyEqual => {
                    Self::ensure_units(&mut profiles, &mut unit_base);
                    (wiring.equal.len(), BlockStreamPlan::LegacyEqual)
                }
                BlockKind::LegacyFixed => {
                    Self::ensure_units(&mut profiles, &mut unit_base);
                    (wiring.fixed.len(), BlockStreamPlan::LegacyFixed)
                }
                BlockKind::WordCopies => {
                    let pid = Self::push_profile(&mut profiles, eq_r6.unwrap());
                    (wiring.word_copies.len(), BlockStreamPlan::WordCopies { pid })
                }
                BlockKind::FixedWords => {
                    let pid = Self::push_profile(&mut profiles, eq_r6.unwrap());
                    (wiring.fixed_words.len(), BlockStreamPlan::FixedWords { pid })
                }
                BlockKind::SubwordCopies => (wiring.subword_copies.len(), BlockStreamPlan::SubwordCopies),
                BlockKind::SubwordFixed => (wiring.subword_fixed.len(), BlockStreamPlan::SubwordFixed),
                BlockKind::StridedCopy(idx) => {
                    let sc = &wiring.strided_copies[idx];
                    let eq_b = eq_table(r_b);
                    let src = Self::build_strided_side_plan(
                        sc.src_bit,
                        sc.src_stride,
                        sc.bit_width,
                        &eq_b,
                        &mut profiles,
                        &mut unit_base,
                    );
                    let dst = Self::build_strided_side_plan(
                        sc.dst_bit,
                        sc.dst_stride,
                        sc.bit_width,
                        &eq_b,
                        &mut profiles,
                        &mut unit_base,
                    );
                    (sc.count, BlockStreamPlan::StridedCopy { src, dst })
                }
                BlockKind::StridedZero(idx) => {
                    let sz = &wiring.strided_zeros[idx];
                    let eq_b = eq_table(r_b);
                    let side = Self::build_strided_side_plan(
                        sz.start_bit,
                        sz.stride,
                        sz.bit_width,
                        &eq_b,
                        &mut profiles,
                        &mut unit_base,
                    );
                    (sz.count, BlockStreamPlan::StridedZero { side })
                }
                BlockKind::FixedWordSlice(idx) => {
                    let pid = Self::push_profile(&mut profiles, eq_r6.unwrap());
                    (wiring.fixed_word_slices[idx].values.len(), BlockStreamPlan::FixedWordSlice { slice_idx: idx, pid })
                }
            };
            let stream_idx = streams.len();
            streams.push(BlockStream { hi_scale: blk.hi_scale, ek, plan });
            let mut off = 0usize;
            while off < count {
                let end = (off + WIRING_PIECE).min(count);
                pieces.push(WeightPiece { block_idx: stream_idx, start: off, end });
                off = end;
            }
        }
        Self { wiring, ch, profiles, unit_base, subword_pids, streams, pieces }
    }

    fn visit_strided_side(
        side: &StridedSidePlan,
        unit_base: Option<usize>,
        cur: usize,
        e_chunk: &[BinExt],
        f: &mut impl FnMut(usize, usize, BinExt),
    ) {
        match side {
            StridedSidePlan::WordAligned { start_word, word_stride, chunks } => {
                for &(dw, pid) in chunks {
                    let base = start_word + dw;
                    for (j, &e) in e_chunk.iter().enumerate() {
                        f(base + (cur + j) * word_stride, pid, e);
                    }
                }
            }
            StridedSidePlan::BitGeneral { start_bit, stride, bit_width, eq_b } => {
                let ub = unit_base.expect("unit profiles registered");
                for (j, &e) in e_chunk.iter().enumerate() {
                    let base = start_bit + (cur + j) * stride;
                    for b in 0..*bit_width {
                        let pos = base + b;
                        f(pos >> 6, ub + (pos & 63), e * eq_b[b]);
                    }
                }
            }
        }
    }
}

impl crate::bit_stream::WordWeights for WiringWeights<'_> {
    fn profiles(&self) -> &[[BinExt; 64]] {
        &self.profiles
    }

    fn pieces(&self) -> usize {
        if self.ch.legacy_e.is_some() {
            self.wiring.legacy_count().div_ceil(WIRING_PIECE)
        } else {
            self.pieces.len()
        }
    }

    fn visit(&self, piece: usize, mut f: impl FnMut(usize, usize, BinExt)) {
        const CHUNK: usize = 64;
        if let Some(e_legacy) = &self.ch.legacy_e {
            let eq = self.wiring.equal.len();
            let range = crate::bit_stream::piece_range(piece, WIRING_PIECE, self.wiring.legacy_count());
            let mut e_buf = [BinExt::ZERO; CHUNK];
            let mut cur = range.start;
            while cur < range.end {
                let take = CHUNK.min(range.end - cur);
                e_legacy.fill_range(cur, &mut e_buf[..take]);
                for k in 0..take {
                    let i = cur + k;
                    let e = e_buf[k];
                    if i < eq {
                        let (p, q) = self.wiring.equal[i];
                        f(p >> 6, p & 63, e);
                        f(q >> 6, q & 63, e);
                    } else {
                        let p = self.wiring.fixed[i - eq].0;
                        f(p >> 6, p & 63, e);
                    }
                }
                cur += take;
            }
            return;
        }

        let wp = &self.pieces[piece];
        let st = &self.streams[wp.block_idx];
        let mut raw_buf = [BinExt::ZERO; CHUNK];
        let mut e_buf = [BinExt::ZERO; CHUNK];
        let mut cur = wp.start;
        while cur < wp.end {
            let take = CHUNK.min(wp.end - cur);
            st.ek.fill_range(cur, &mut raw_buf[..take]);
            scale_slice(st.hi_scale, &raw_buf[..take], &mut e_buf[..take]);
            match &st.plan {
                BlockStreamPlan::LegacyEqual => {
                    let ub = self.unit_base.unwrap();
                    for j in 0..take {
                        let (p, q) = self.wiring.equal[cur + j];
                        let e = e_buf[j];
                        f(p >> 6, ub + (p & 63), e);
                        f(q >> 6, ub + (q & 63), e);
                    }
                }
                BlockStreamPlan::LegacyFixed => {
                    let ub = self.unit_base.unwrap();
                    for j in 0..take {
                        let p = self.wiring.fixed[cur + j].0;
                        f(p >> 6, ub + (p & 63), e_buf[j]);
                    }
                }
                BlockStreamPlan::WordCopies { pid } => {
                    let pid = *pid;
                    for j in 0..take {
                        f(self.wiring.word_copies[cur + j].0, pid, e_buf[j]);
                    }
                    for j in 0..take {
                        f(self.wiring.word_copies[cur + j].1, pid, e_buf[j]);
                    }
                }
                BlockStreamPlan::FixedWords { pid } => {
                    let pid = *pid;
                    for j in 0..take {
                        f(self.wiring.fixed_words[cur + j].0, pid, e_buf[j]);
                    }
                }
                BlockStreamPlan::SubwordCopies => {
                    for j in 0..take {
                        let (p, q, len) = self.wiring.subword_copies[cur + j];
                        let e = e_buf[j];
                        let (p0, p1) = self.subword_pids[(p & 63) * 65 + len as usize];
                        f(p >> 6, p0, e);
                        if p1 != usize::MAX {
                            f((p >> 6) + 1, p1, e);
                        }
                        let (q0, q1) = self.subword_pids[(q & 63) * 65 + len as usize];
                        f(q >> 6, q0, e);
                        if q1 != usize::MAX {
                            f((q >> 6) + 1, q1, e);
                        }
                    }
                }
                BlockStreamPlan::SubwordFixed => {
                    for j in 0..take {
                        let (p, _, len) = self.wiring.subword_fixed[cur + j];
                        let e = e_buf[j];
                        let (p0, p1) = self.subword_pids[(p & 63) * 65 + len as usize];
                        f(p >> 6, p0, e);
                        if p1 != usize::MAX {
                            f((p >> 6) + 1, p1, e);
                        }
                    }
                }
                BlockStreamPlan::StridedCopy { src, dst } => {
                    Self::visit_strided_side(src, self.unit_base, cur, &e_buf[..take], &mut f);
                    Self::visit_strided_side(dst, self.unit_base, cur, &e_buf[..take], &mut f);
                }
                BlockStreamPlan::StridedZero { side } => {
                    Self::visit_strided_side(side, self.unit_base, cur, &e_buf[..take], &mut f);
                }
                BlockStreamPlan::FixedWordSlice { slice_idx, pid } => {
                    let fs = &self.wiring.fixed_word_slices[*slice_idx];
                    let w0 = fs.start_bit >> 6;
                    let pid = *pid;
                    for j in 0..take {
                        f(w0 + (cur + j) * fs.stride_words, pid, e_buf[j]);
                    }
                }
            }
            cur += take;
        }
    }
}

impl WiringZk<'_> {
    fn vars(layout: &Layout) -> usize {
        layout.bit_vars() + 1
    }
}

impl crate::zk::ZkCoProver for WiringZk<'_> {
    type Proof = WiringZkProof;
    type Error = WiringError;

    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>> {
        vec![vec![2; Self::vars(layout)]]
    }

    fn prove_zk(
        &self,
        table: &crate::zk::ZkBits<'_>,
        masks: &[dsig_binfield::zk_sumcheck::Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<crate::zk::ZkProved<WiringZkProof>, WiringError> {
        let n = Self::vars(table.layout);
        let [mask] = masks else { return Err(WiringError::Shape) };
        t.absorb_small(LABEL, b"zk");
        let e = self.0.weights(table.layout, t)?;
        let target = self.0.target(&e);
        let data = table.data_words;
        let bits = crate::bit_stream::PackedBits::with_tail(data, data.len(), table.blind_prefix, 2 * data.len());
        let mut oracle = crate::bit_stream::WordStreamOracle::new(bits, WiringWeights::new(self.0, &e));
        let (sumcheck, rho) = dsig_binfield::zk_sumcheck::prove(target, &mut oracle, &vec![2; n], mask, LABEL_ROUND, t);
        let value = oracle.final_m();
        t.absorb_ext(LABEL_VALUE, &[value]);
        let queries = vec![dsig_binfield::zk_sumcheck::MaskQueries { point: rho.clone(), evals: sumcheck.mask_evals.clone() }];
        let claim = crate::zk::ZkClaim { point: rho, value, blind: crate::zk::Blinding::Table };
        Ok((WiringZkProof { sumcheck, value }, vec![claim], queries))
    }
}

impl crate::zk::ZkCoVerifier for WiringZk<'_> {
    type Proof = WiringZkProof;
    type Error = WiringError;

    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>> {
        vec![vec![2; Self::vars(layout)]]
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &WiringZkProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<crate::zk::ZkClaim>, Vec<dsig_binfield::zk_sumcheck::MaskQueries>), WiringError> {
        let n = Self::vars(layout);
        t.absorb_small(LABEL, b"zk");
        let e = self.0.weights(layout, t)?;
        let target = self.0.target(&e);
        let (rho, f_final, q) =
            dsig_binfield::zk_sumcheck::verify(target, &proof.sumcheck, &vec![2; n], LABEL_ROUND, t).ok_or(WiringError::Shape)?;
        t.absorb_ext(LABEL_VALUE, &[proof.value]);
        let w = self.0.eval_weight_at_rho(&e, &rho);
        if f_final != w * proof.value {
            return Err(WiringError::Final);
        }
        let claim = crate::zk::ZkClaim { point: rho, value: proof.value, blind: crate::zk::Blinding::Table };
        Ok((vec![claim], vec![q]))
    }
}

#[cfg(test)]
mod codec_tests {
    use super::codec::{Reader, Writer};
    use dsig_binfield::BinExt;

    #[test]
    fn rounds_are_read_back_exactly() {
        let rounds = vec![vec![BinExt::ONE, BinExt::basis(7)], vec![BinExt::basis(300), BinExt::ZERO]];
        let mut w = Writer::default();
        w.rounds(&rounds);
        w.rounds(&[]);
        let bytes = w.0;
        assert_eq!(bytes.len(), 8 + 4 * 40 + 8);
        let mut r = Reader(&bytes);
        assert_eq!(r.rounds(), Some(rounds));
        assert_eq!(r.rounds(), Some(Vec::new()));
        assert_eq!(r.finish(), Some(()));
        // Zero rounds of nonzero width, rounds of zero width, and a count past the end are refused.
        for bad in [[0u32, 2], [3, 0], [u32::MAX, u32::MAX]] {
            let b: Vec<u8> = bad.iter().flat_map(|x| x.to_le_bytes()).collect();
            assert_eq!(Reader(&b).rounds(), None, "{bad:?}");
        }
        assert_eq!(Reader(&[1, 2]).finish(), None);
    }
}

#[cfg(test)]
mod word_wiring_tests {
    use super::*;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    #[test]
    fn word_wiring_multi_segment_copy_constants_codec_and_tamper_rejection() {
        let layout = Layout::new(&[("seg_a", 10), ("seg_b", 11), ("seg_c", 9)]).unwrap();
        let mut rng = XofRng::from_seed([0x71; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();

        let ra = layout.word_range(layout.id("seg_a").unwrap());
        let rb = layout.word_range(layout.id("seg_b").unwrap());
        let rc = layout.word_range(layout.id("seg_c").unwrap());

        let mut ww = WordWiring::new();
        // Copy a 5-word run (`BinExt` limbs) from `seg_a` to `seg_b`, plus individual word copies.
        for i in 0..5 {
            words[rb.start + 8 + i] = words[ra.start + 3 + i];
        }
        ww.equal_word_run(ra.start + 3, rb.start + 8, 5);

        words[rc.start + 7] = words[rb.start + 19];
        ww.equal_word(rb.start + 19, rc.start + 7);

        // Fix several public constant 64-bit words (including 0, u64::MAX, and arbitrary patterns).
        let fixed_vals = [0u64, u64::MAX, 0xDEAD_BEEF_CAFE_BABEu64, 0x0123_4567_89AB_CDEFu64];
        for (idx, &val) in fixed_vals.iter().enumerate() {
            words[rc.start + idx] = val;
        }
        ww.fix_words(rc.start, &fixed_vals);

        let bits_view = Bits { layout: &layout, words: &words };
        assert!(ww.holds(&bits_view));

        let mut tp = BinTranscript::new(b"test-word-wiring");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"ww", &mut tp).unwrap();
        let proof = sp.run(&ww, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        // Codec roundtrip and exact byte-length enforcement.
        let encoded = proof.to_bytes();
        assert_eq!(encoded.len(), proof.wire_len());
        let decoded = WordWiringProof::from_bytes(&encoded).expect("valid WordWiringProof");
        assert_eq!(decoded, proof);
        assert!(WordWiringProof::from_bytes(&encoded[..encoded.len() - 1]).is_none());
        assert!(WordWiringProof::from_bytes(&[encoded.as_slice(), &[0]].concat()).is_none());

        let mut tv = BinTranscript::new(b"test-word-wiring");
        let mut sv =
            SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"ww", &mut tv).unwrap();
        sv.run(&ww, &decoded, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        // 1-bit tamper in a copied word must fail with `WiringError::Final`.
        let mut bad_copy = words.clone();
        bad_copy[rb.start + 10] ^= 1u64 << 43;
        assert!(!ww.holds(&Bits { layout: &layout, words: &bad_copy }));
        let mut tp_bad = BinTranscript::new(b"test-word-wiring-bad-copy");
        let mut sp_bad =
            SlabProver::commit(layout.clone(), bad_copy, BinTarget::Classical128, b"ww", &mut tp_bad).unwrap();
        let bad_proof = sp_bad.run(&ww, &mut rng, &mut tp_bad).unwrap();
        let bad_open = sp_bad.open(&mut tp_bad).unwrap();
        let mut tv_bad = BinTranscript::new(b"test-word-wiring-bad-copy");
        let mut sv_bad =
            SlabVerifier::new(layout.clone(), &bad_open.commitment, BinTarget::Classical128, b"ww", &mut tv_bad)
                .unwrap();
        assert_eq!(sv_bad.run(&ww, &bad_proof, &mut tv_bad), Err(SlabError::Coprocessor(WiringError::Final)));

        // 1-bit tamper in a fixed constant word must also fail with `WiringError::Final`.
        let mut bad_const = words.clone();
        bad_const[rc.start + 2] ^= 1u64 << 0;
        let mut tp_bad2 = BinTranscript::new(b"test-word-wiring-bad-const");
        let mut sp_bad2 =
            SlabProver::commit(layout.clone(), bad_const, BinTarget::Classical128, b"ww", &mut tp_bad2).unwrap();
        let bad_proof2 = sp_bad2.run(&ww, &mut rng, &mut tp_bad2).unwrap();
        let bad_open2 = sp_bad2.open(&mut tp_bad2).unwrap();
        let mut tv_bad2 = BinTranscript::new(b"test-word-wiring-bad-const");
        let mut sv_bad2 =
            SlabVerifier::new(layout.clone(), &bad_open2.commitment, BinTarget::Classical128, b"ww", &mut tv_bad2)
                .unwrap();
        assert_eq!(sv_bad2.run(&ww, &bad_proof2, &mut tv_bad2), Err(SlabError::Coprocessor(WiringError::Final)));

        // Out-of-bounds word index rejected with `WiringError::Position`.
        let mut oob = WordWiring::new();
        oob.equal_word(0, layout.words());
        let mut tp_oob = BinTranscript::new(b"test-word-wiring-oob");
        let mut sp_oob = SlabProver::commit(layout, words, BinTarget::Classical128, b"ww", &mut tp_oob).unwrap();
        assert_eq!(sp_oob.run(&oob, &mut rng, &mut tp_oob), Err(SlabError::Coprocessor(WiringError::Position)));
    }
}

#[cfg(test)]
mod compact_wiring_tests {
    use super::*;
    use crate::slab::{SlabProver, SlabVerifier};
    use crate::zk::{ZkBits, ZkCoProver, ZkCoVerifier};
    use dsig_binfield::poly::mle_eval_bits;
    use dsig_binfield::zk_sumcheck::Char2Mask;
    use dsig_binfield::{BinTarget, GF2_64};

    fn rand_ext(rng: &mut XofRng) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    fn set_bit(words: &mut [u64], pos: usize, bit: bool) {
        if bit {
            words[pos >> 6] |= 1u64 << (pos & 63);
        } else {
            words[pos >> 6] &= !(1u64 << (pos & 63));
        }
    }

    fn get_bit(words: &[u64], pos: usize) -> bool {
        ((words[pos >> 6] >> (pos & 63)) & 1) == 1
    }

    /// Build a rich compact [`Wiring`] exercising every descriptor kind, stride parity, boundary
    /// crossing, and non-power-of-two count, plus a satisfying table.
    pub(super) fn rich_fixture_for_blocks() -> (Layout, Wiring, Vec<u64>, Vec<usize>) {
        rich_fixture()
    }

    fn rich_fixture() -> (Layout, Wiring, Vec<u64>, Vec<usize>) {
        let layout = Layout::new(&[("a", 12), ("b", 12), ("c", 13)]).unwrap();
        let mut rng = XofRng::from_seed([0x99; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        let (sa, sb, sc) = (layout.id("a").unwrap(), layout.id("b").unwrap(), layout.id("c").unwrap());
        let (ra, rb, rc) = (layout.word_range(sa), layout.word_range(sb), layout.word_range(sc));
        let mut w = Wiring::default();
        let mut tamper_bits = Vec::new();

        // 1. Legacy single bit copy and single bit fix.
        let p_eq = layout.position(sa, 7);
        let q_eq = layout.position(sb, 19);
        let bit_eq = get_bit(&words, p_eq);
        set_bit(&mut words, q_eq, bit_eq);
        w.equal(p_eq, q_eq);
        tamper_bits.push(q_eq);

        let p_fx = layout.position(sb, 33);
        w.fix(p_fx, get_bit(&words, p_fx));
        tamper_bits.push(p_fx);

        // 2. Single aligned 64-bit word copy (`word_copies`) and constant (`fixed_words`).
        words[rb.start + 1] = words[ra.start + 1];
        w.equal_run((ra.start + 1) << 6, (rb.start + 1) << 6, 64);
        tamper_bits.push(((rb.start + 1) << 6) + 51);

        words[rc.start + 1] = 0xCAFE_BABE_1234_5678;
        w.fix_word((rc.start + 1) << 6, 0xCAFE_BABE_1234_5678, 64);
        tamper_bits.push(((rc.start + 1) << 6) + 12);

        // 3. Unaligned 64-bit copy crossing word boundary (`subword_copies`) and partial fixed word (`subword_fixed`).
        let p_sub = ((ra.start + 2) << 6) + 2;
        let q_sub = ((rb.start + 2) << 6) + 59;
        for b in 0..64 {
            let bit = get_bit(&words, p_sub + b);
            set_bit(&mut words, q_sub + b, bit);
        }
        w.equal_run(p_sub, q_sub, 64);
        tamper_bits.push(q_sub + 6);

        let p_sub_fx = ((rc.start + 2) << 6) + 50;
        let sub_val = 0x1A_55AAu64;
        for b in 0..21 {
            set_bit(&mut words, p_sub_fx + b, ((sub_val >> b) & 1) == 1);
        }
        w.fix_word(p_sub_fx, sub_val, 21);
        tamper_bits.push(p_sub_fx + 18);

        // 4. Contiguous word slice (`count = 7`, non-power-of-two).
        for k in 0..7 {
            words[rb.start + 8 + k] = words[ra.start + 8 + k];
        }
        w.equal_word_slice((ra.start + 8) << 6, (rb.start + 8) << 6, 7);
        tamper_bits.push(((rb.start + 11) << 6) + 63);

        // 5. Strided aligned word copy with odd src_stride=3 words, even dst_stride=4 words, count=5.
        for k in 0..5 {
            words[rb.start + 20 + k * 4] = words[ra.start + 20 + k * 3];
        }
        w.equal_strided((ra.start + 20) << 6, 3 << 6, (rb.start + 20) << 6, 4 << 6, 5, 64);
        tamper_bits.push(((rb.start + 20 + 12) << 6) + 3);

        // 6. Strided unaligned copy (`bit_width = 13`, odd word stride + non-word stride fallback).
        for k in 0..4 {
            let sp = ((ra.start + 40) << 6) + k * 128 + 5;
            let dp = ((rb.start + 40) << 6) + k * 256 + 57;
            for b in 0..13 {
                let bit = get_bit(&words, sp + b);
                set_bit(&mut words, dp + b, bit);
            }
        }
        w.equal_strided(((ra.start + 40) << 6) + 5, 128, ((rb.start + 40) << 6) + 57, 256, 4, 13);
        tamper_bits.push(((rb.start + 40) << 6) + 2 * 256 + 65);

        // 6b. Non-word-multiple stride (`stride = 19`, `bit_width = 9`, `count = 3`).
        for k in 0..3 {
            let sp = ((ra.start + 56) << 6) + k * 19;
            let dp = ((rb.start + 56) << 6) + k * 23;
            for b in 0..9 {
                let bit = get_bit(&words, sp + b);
                set_bit(&mut words, dp + b, bit);
            }
        }
        w.equal_strided((ra.start + 56) << 6, 19, (rb.start + 56) << 6, 23, 3, 9);
        tamper_bits.push(((rb.start + 56) << 6) + 23 + 4);

        // 7. Strided zero block with `bit_width = 132` (`> 64`, unaligned offset 130, stride 1024 like IntMul).
        for k in 0..3 {
            let sp = ((rc.start + 32) << 6) + k * 1024 + 130;
            for b in 0..132 {
                set_bit(&mut words, sp + b, false);
            }
        }
        w.fix_zero_strided(((rc.start + 32) << 6) + 130, 1024, 3, 132);
        tamper_bits.push(((rc.start + 32) << 6) + 1024 + 130 + 99);

        // 8. Strided constant word slice (`stride_words = 3`, `count = 5`, non-power-of-two).
        let consts = vec![0u64, u64::MAX, 0x0123_4567_89AB_CDEF, 0xFEDC_BA98_7654_3210, 0x5555_AAAA_3333_CCCC];
        for (k, &v) in consts.iter().enumerate() {
            words[rc.start + 8 + k * 3] = v;
        }
        w.fix_word_slice((rc.start + 8) << 6, 3, consts);
        tamper_bits.push(((rc.start + 8 + 9) << 6) + 27);

        assert!(w.holds(&Bits { layout: &layout, words: &words }));
        (layout, w, words, tamper_bits)
    }

    #[test]
    fn compact_sublinear_weight_eval_matches_scattered_mle_exact() {
        let (layout, w, _words, _) = rich_fixture();
        let mut t = BinTranscript::new(b"compact-exact-test");
        let ch = w.weights(&layout, &mut t).unwrap();
        let mut rng = XofRng::from_seed([0x33; 32]);
        let n = layout.bit_vars();
        let mut flat_w = vec![BinExt::ZERO; 1 << n];
        w.for_each_weight(&ch, |pos, e| flat_w[pos] ^= e);

        // Test both transparent (`rho.len() = n`) and ZK (`rho.len() = n + 1`) evaluation points.
        for extra in [0usize, 1] {
            let rho: Vec<BinExt> = (0..n + extra).map(|_| rand_ext(&mut rng)).collect();
            let got = w.eval_weight_at_rho(&ch, &rho);
            let mut want = BinExt::ZERO;
            let eq_rho = eq_table(&rho[..n]);
            let top = if extra == 1 { BinExt::ONE ^ rho[n] } else { BinExt::ONE };
            for (pos, &val) in flat_w.iter().enumerate() {
                if val != BinExt::ZERO {
                    want ^= val * eq_rho[pos];
                }
            }
            want *= top;
            assert_eq!(got, want, "extra={extra} mismatch between sublinear eval and scattered W~");
        }
    }

    #[test]
    fn compact_wiring_transparent_and_zk_prove_verify_and_reject_every_tamper() {
        let (layout, w, words, tamper_bits) = rich_fixture();
        let mut rng = XofRng::from_seed([0xA5; 32]);

        // Transparent mode roundtrip.
        let mut tp = BinTranscript::new(b"compact-transparent");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"cw", &mut tp).unwrap();
        let proof = sp.run(&w, &mut rng, &mut tp).unwrap();
        let open = sp.open(&mut tp).unwrap();
        let mut tv = BinTranscript::new(b"compact-transparent");
        let mut sv = SlabVerifier::new(layout.clone(), &open.commitment, BinTarget::Classical128, b"cw", &mut tv).unwrap();
        sv.run(&w, &proof, &mut tv).unwrap();
        sv.finish(&open, &mut tv).unwrap();

        // Zero-knowledge mode roundtrip (directly via `WiringZk` + exact table MLE check).
        let blind: Vec<u64> = (0..32).map(|_| rng.next_u64()).collect();
        let n_zk = layout.bit_vars() + 1;
        let run_zk = |data: &[u64], rng: &mut XofRng| -> Result<(), WiringError> {
            let zbits = ZkBits::new(&layout, data, &blind);
            let mask = Char2Mask::random(&vec![2; n_zk], || rand_ext(rng));
            let wzk = WiringZk(&w);
            let mut tp = BinTranscript::new(b"compact-zk");
            let (zk_proof, claims_p, _) = wzk.prove_zk(&zbits, &[mask], rng, &mut tp)?;
            let mut tv = BinTranscript::new(b"compact-zk");
            let (claims_v, _) = wzk.verify_zk(&layout, &zk_proof, &mut tv)?;
            assert_eq!(claims_p, claims_v);
            // Verify the returned claim actually matches the table's MLE at `rho`.
            let rho = &claims_v[0].point;
            let mut full = data.to_vec();
            full.resize(2 * layout.words(), 0);
            full[layout.words()..layout.words() + blind.len()].copy_from_slice(&blind);
            assert_eq!(claims_v[0].value, mle_eval_bits(&full, rho));
            Ok(())
        };
        run_zk(&words, &mut rng).unwrap();

        // Every single descriptor kind catches a 1-bit tamper in both `holds` and `WiringZk::verify_zk`.
        for (idx, &bit_pos) in tamper_bits.iter().enumerate() {
            let mut bad = words.clone();
            let flipped = !get_bit(&bad, bit_pos);
            set_bit(&mut bad, bit_pos, flipped);
            assert!(!w.holds(&Bits { layout: &layout, words: &bad }), "tamper {idx} undetected by holds()");
            assert_eq!(run_zk(&bad, &mut rng), Err(WiringError::Final), "tamper {idx} undetected by WiringZk");
        }

        // Out-of-bounds and overflow checks.
        let size = 1usize << layout.bit_vars();
        let mut oob1 = Wiring::default();
        oob1.equal_strided(0, 64, size - 64, 64, 2, 64);
        assert!(matches!(oob1.weights(&layout, &mut BinTranscript::new(b"oob")), Err(WiringError::Position)));

        let mut oob2 = Wiring::default();
        oob2.fix_zero_strided(size - 10, 64, 1, 11);
        assert!(matches!(oob2.weights(&layout, &mut BinTranscript::new(b"oob")), Err(WiringError::Position)));

        let mut oob3 = Wiring::default();
        oob3.equal_strided(0, usize::MAX, 0, 64, 3, 64);
        assert!(matches!(oob3.weights(&layout, &mut BinTranscript::new(b"oob")), Err(WiringError::Position)));
    }
}

#[cfg(test)]
mod block_wiring_tests {
    use super::*;
    use crate::slab::{SlabOpening, SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    const TARGET: BinTarget = BinTarget::Classical128;

    fn prove(layout: &Layout, words: &[u64], w: &Wiring) -> (WiringProof, SlabOpening) {
        let mut t = BinTranscript::new(b"block-wiring");
        let mut p = SlabProver::commit(layout.clone(), words.to_vec(), TARGET, b"", &mut t).unwrap();
        let proof = p.run(w, &mut XofRng::from_seed([3; 32]), &mut t).unwrap();
        (proof, p.open(&mut t).unwrap())
    }

    fn verify(layout: &Layout, w: &Wiring, proof: &WiringProof, opening: &SlabOpening) -> Result<(), String> {
        let mut t = BinTranscript::new(b"block-wiring");
        let mut v = SlabVerifier::new(layout.clone(), &opening.commitment, TARGET, b"", &mut t).unwrap();
        v.run(w, proof, &mut t).map_err(|e| format!("{e:?}"))?;
        v.finish(&opening, &mut t).map_err(|e| format!("{e:?}"))
    }

    #[test]
    fn the_cover_partitions_the_table_into_aligned_blocks() {
        for segs in [
            vec![("a", 12), ("b", 12), ("c", 13)],
            vec![("a", 6)],
            vec![("big", 14), ("x", 7), ("y", 9), ("z", 6)],
            vec![("a", 10), ("b", 6), ("c", 6), ("d", 11)],
        ] {
            let layout = Layout::new(&segs).unwrap();
            let c = cover(&layout);
            let mut pos = 0usize;
            for &(off, vars) in &c {
                assert_eq!(off, pos, "contiguous");
                assert_eq!(off & ((1 << vars) - 1), 0, "aligned");
                assert!(vars >= 6, "whole words");
                pos += 1 << vars;
            }
            assert_eq!(pos, 1 << layout.bit_vars(), "covers the table");
            for s in layout.segments() {
                assert!(c.contains(&(s.offset, s.vars)), "every segment is a block");
            }
        }
    }

    #[test]
    fn the_verifier_touches_exactly_the_blocks_the_weights_land_in() {
        let (layout, w, _, _) = super::compact_wiring_tests::rich_fixture_for_blocks();
        let c = cover(&layout);
        let touched = w.touched_blocks(&c);
        let ch = w.weights(&layout, &mut BinTranscript::new(b"touch")).unwrap();
        let mut hit = vec![false; c.len()];
        w.for_each_weight(&ch, |pos, _| hit[block_of(&c, pos)] = true);
        assert_eq!(touched, hit);
        assert!(touched.iter().filter(|&&x| x).count() >= 3, "the fixture spans several blocks");
    }

    #[test]
    fn moving_or_dropping_a_block_share_is_rejected() {
        let (layout, w, words, _) = super::compact_wiring_tests::rich_fixture_for_blocks();
        let (proof, opening) = prove(&layout, &words, &w);
        verify(&layout, &w, &proof, &opening).unwrap();
        assert!(proof.parts.len() >= 2);
        assert_eq!(WiringProof::from_bytes(&proof.to_bytes()).unwrap(), proof);
        assert_eq!(proof.to_bytes().len(), proof.wire_len());
        assert!(WiringProof::from_bytes(&proof.to_bytes()[1..]).is_none());

        // Shift some of one block's share to another: the total still matches the target.
        let mut bad = proof.clone();
        let delta = BinExt::basis(5);
        bad.parts[0].sum ^= delta;
        bad.parts[1].sum ^= delta;
        assert!(verify(&layout, &w, &bad, &opening).is_err());
        // Drop a block.
        let mut bad = proof.clone();
        bad.parts.pop();
        assert!(verify(&layout, &w, &bad, &opening).unwrap_err().contains("Shape"));
        // A block's sumcheck with a round too few.
        let mut bad = proof;
        bad.parts[0].rounds.pop();
        assert!(verify(&layout, &w, &bad, &opening).unwrap_err().contains("Shape"));
    }

    #[test]
    fn every_tamper_is_rejected_in_the_transparent_mode() {
        let (layout, w, words, tamper_bits) = super::compact_wiring_tests::rich_fixture_for_blocks();
        for (idx, &bit) in tamper_bits.iter().enumerate() {
            let mut bad = words.clone();
            bad[bit >> 6] ^= 1 << (bit & 63);
            let (proof, opening) = prove(&layout, &bad, &w);
            assert!(verify(&layout, &w, &proof, &opening).is_err(), "tamper {idx}");
        }
    }

    #[test]
    fn constraints_in_the_gaps_between_segments_are_enforced() {
        // Segments of 2^10 and 2^6 bits leave gap blocks between and after them.
        let layout = Layout::new(&[("a", 10), ("b", 6)]).unwrap();
        let c = cover(&layout);
        let gap = *c.iter().find(|&&(off, vars)| !layout.segments().iter().any(|s| (s.offset, s.vars) == (off, vars))).unwrap();
        let mut rng = XofRng::from_seed([8; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();
        let a = layout.word_range(layout.id("a").unwrap()).start;
        let g = gap.0 >> 6;
        words[g] = words[a + 3];
        let mut w = Wiring::default();
        w.equal_run((a + 3) << 6, g << 6, 64);
        w.fix_word((g + 1) << 6, words[g + 1], 64);
        let (proof, opening) = prove(&layout, &words, &w);
        verify(&layout, &w, &proof, &opening).unwrap();
        for bit in [(g << 6) + 17, ((g + 1) << 6) + 40] {
            let mut bad = words.clone();
            bad[bit >> 6] ^= 1 << (bit & 63);
            let (proof, opening) = prove(&layout, &bad, &w);
            assert!(verify(&layout, &w, &proof, &opening).is_err(), "gap bit {bit}");
        }
        // An empty wiring touches no block and leaves no claim (a slab needs another coprocessor's
        // claims to open: `BinPcs` refuses an empty claim list).
        let empty = Wiring::default();
        let bits = Bits { layout: &layout, words: &words };
        let (proof, claims) = empty.prove(&bits, &mut XofRng::from_seed([1; 32]), &mut BinTranscript::new(b"e")).unwrap();
        assert!(proof.parts.is_empty() && claims.is_empty());
        assert_eq!(empty.verify(&layout, &proof, &mut BinTranscript::new(b"e")), Ok(Vec::new()));
    }
}
