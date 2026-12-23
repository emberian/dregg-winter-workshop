//! Sublinear-verifier (`O(log B)`) structured coprocessors for self-contracting `SpineStep` IVC:
//!
//! 1. [`eq_shifted_range`]: exact `O(L)` 4-state carry/bound DP evaluating
//!    `sum_{t = 0 .. count - 1} eq(r, base_r + t) * eq(rho, base_rho + t)` for arbitrary
//!    `(base_r, base_rho, count)` over `GF(2^320)`.
//! 2. [`RowSimdBinExtCo`]: row-major multi-region `GF(2^320)` multiplication & zero-gate Frobenius
//!    coprocessor supporting same-lane, shifted-lane (`lane + delta`), binary-tree (`2*lane + off`),
//!    and broadcast (`Fixed(lane)`) references, with canonical `[320..512)` zero-tail enforcement
//!    and `O(num_rules * log B)` verifier work completely independent of `B`.
//! 3. [`StructuredWordCo`]: row-major multi-region 64-bit bitwise-AND + shift coprocessor supporting
//!    the same `LaneRef` family directly on `S_KECCAK` and auxiliary word segments with `O(num_rules * log B)`
//!    verifier work.
//! 4. [`StructuredLinkCo`]: rank-1 collapsed cross-segment word-equality & public-constant pinning
//!    coprocessor enforcing `O(10^5)` aligned word copies in one `bit_vars`-round sumcheck with
//!    `O(sum |word_pairs| + log count)` verifier work.

use dsig_binfield::ext::{pair_products_c02, scale_slice};
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{encode_round_evals, verify_rounds};
use dsig_slab::binext_mul::{SLOT_BIT_VARS, SLOT_WORD_STRIDE, apply_frob, tilde_beta_frob};
use dsig_binfield::wire::{Reader, Writer};
use dsig_slab::word_ops::ShiftOp;
use dsig_slab::{Bits, Claim, CoProver, CoVerifier, Layout, SegId};

const BIT_VARS: usize = 6;
const BINEXT_BITS: usize = 320;

// ------------------------------------------------------------------------------------------------
// O(L) exact shifted-range and binary-tree multilinear kernels
// ------------------------------------------------------------------------------------------------

/// Evaluate `sum_{t = 0 .. count - 1} eq(r, base_r + t) * eq(rho, base_rho + t)` in `O(L)` field ops
/// where `r.len() == L` and `rho.len() == L`, assuming `base_r + count <= 2^L` and `base_rho + count <= 2^L`.
///
/// Exact 4-state DP over LSB-to-MSB bit `u = 0..L`:
/// - `carry in {0, 1}`: carry out of `(x + delta_lo) mod 2^u` where `delta = (base_rho - base_r) mod 2^L`;
/// - `ge_lo in {0, 1}`: whether `x_lo >= base_r_lo`;
/// - `lt_hi in {0, 1}`: whether `x_lo < (base_r + count)_lo` (for `hi < 2^L`).
pub fn eq_shifted_range(r: &[BinExt], rho: &[BinExt], base_r: usize, base_rho: usize, count: usize) -> BinExt {
    let l = r.len();
    assert_eq!(rho.len(), l);
    if count == 0 {
        return BinExt::ZERO;
    }
    let lim = 1usize << l;
    assert!(base_r.checked_add(count).is_some_and(|e| e <= lim));
    assert!(base_rho.checked_add(count).is_some_and(|e| e <= lim));
    if l == 0 {
        return BinExt::ONE;
    }

    // Fast path: full cube with zero shift.
    if base_r == 0 && base_rho == 0 && count == lim {
        return eq_eval(r, rho);
    }

    let end_r = base_r + count; // 1 ..= 2^l
    let delta = base_rho.wrapping_sub(base_r) & (lim - 1);
    let end_is_full = end_r == lim;

    // State index: `(carry << 2) | (ge_lo << 1) | lt_hi`, 8 states total.
    // Initially before bit 0: carry = 0, ge_lo = 1 (0 >= 0), lt_hi = 0 (strict `<` requires a differing bit,
    // or if `end_is_full` we treat `lt_hi` as always satisfied = 1).
    let mut dp = [BinExt::ZERO; 8];
    dp[(0 << 2) | (1 << 1) | usize::from(end_is_full)] = BinExt::ONE;

    for u in 0..l {
        let ru = r[u];
        let r0 = BinExt::ONE ^ ru;
        let r1 = ru;
        let rhou = rho[u];
        let h0 = BinExt::ONE ^ rhou;
        let h1 = rhou;

        let d_bit = (delta >> u) & 1;
        let lo_bit = (base_r >> u) & 1;
        let hi_bit = if end_is_full { 1 } else { (end_r >> u) & 1 };

        // Precompute the 4 products `eq1(r[u], xb) * eq1(rho[u], yb)`.
        let p00 = r0 * h0;
        let p01 = r0 * h1;
        let p10 = r1 * h0;
        let p11 = r1 * h1;
        let pair = [[p00, p01], [p10, p11]];

        let mut next = [BinExt::ZERO; 8];
        for state in 0..8usize {
            let val = dp[state];
            if val == BinExt::ZERO {
                continue;
            }
            let carry = (state >> 2) & 1;
            let ge_lo = (state >> 1) & 1;
            let lt_hi = state & 1;

            for xb in 0..2usize {
                let sum = xb + d_bit + carry;
                let yb = sum & 1;
                let n_carry = sum >> 1;

                let n_ge_lo = if xb > lo_bit {
                    1
                } else if xb < lo_bit {
                    0
                } else {
                    ge_lo
                };
                let n_lt_hi = if end_is_full {
                    1
                } else if xb < hi_bit {
                    1
                } else if xb > hi_bit {
                    0
                } else {
                    lt_hi
                };

                let n_state = (n_carry << 2) | (n_ge_lo << 1) | n_lt_hi;
                next[n_state] ^= val * pair[xb][yb];
            }
        }
        dp = next;
    }

    // Notice `(x + delta) mod 2^l == base_rho + (x - base_r)` for every `x in [base_r, end_r)`,
    // regardless of whether `x + delta` wrapped modulo `2^l` (when `base_rho < base_r`, wrapping
    // carries `carry == 1` out of bit `l-1`, which is exact modular subtraction!).
    dp[(0 << 2) | (1 << 1) | 1] ^ dp[(1 << 2) | (1 << 1) | 1]
}

/// Evaluate `sum_{t = 0 .. count - 1} eq(r, base_r + t) * eq(rho, base_rho + 2 * t)` in `O(L)` field ops
/// (binary-tree child indexing `2 * lane + offset`).
pub fn eq_child_range(r: &[BinExt], rho: &[BinExt], base_r: usize, base_rho: usize, count: usize) -> BinExt {
    let l = r.len();
    assert_eq!(rho.len(), l);
    if count == 0 {
        return BinExt::ZERO;
    }
    assert!(l >= 1);
    let parity = base_rho & 1;
    let rho0 = if parity == 1 { rho[0] } else { BinExt::ONE ^ rho[0] };
    // High `l - 1` bits of `base_rho + 2 * t` are `(base_rho >> 1) + t`!
    // We split `r` across MSB `r[l - 1]` if `base_r + count` spans `2^{l-1}`.
    let half = 1usize << (l - 1);
    assert!((base_rho >> 1) + count <= half, "child range fits in rho");
    let end_r = base_r + count;
    let mut acc = BinExt::ZERO;
    if base_r < half {
        let lo_cnt = end_r.min(half) - base_r;
        let f = (BinExt::ONE ^ r[l - 1]) * rho0;
        acc ^= f * eq_shifted_range(&r[..l - 1], &rho[1..], base_r, base_rho >> 1, lo_cnt);
    }
    if end_r > half {
        let hi_start = base_r.max(half);
        let hi_cnt = end_r - hi_start;
        let t_off = hi_start - base_r;
        let f = r[l - 1] * rho0;
        acc ^= f * eq_shifted_range(&r[..l - 1], &rho[1..], hi_start - half, (base_rho >> 1) + t_off, hi_cnt);
    }
    acc
}

/// Evaluate `sum_{t = 0 .. count - 1} eq(r, base_r + t) * eq(rho, base_rho + 4 * t)` in `O(L)` field ops
/// (4-way stride child indexing `4 * lane + offset`).
pub fn eq_stride4_range(r: &[BinExt], rho: &[BinExt], base_r: usize, base_rho: usize, count: usize) -> BinExt {
    let l = r.len();
    assert_eq!(rho.len(), l);
    if count == 0 {
        return BinExt::ZERO;
    }
    assert!(l >= 2);
    let rho_lo2 = eq_at_index(&rho[..2], base_rho & 3);
    let quarter = 1usize << (l - 2);
    assert!((base_rho >> 2) + count <= quarter, "stride4 range fits in rho");
    let end_r = base_r + count;
    let mut acc = BinExt::ZERO;
    for q in 0..4usize {
        let q_lo = q * quarter;
        let q_hi = q_lo + quarter;
        if end_r <= q_lo || base_r >= q_hi {
            continue;
        }
        let lo = base_r.max(q_lo);
        let hi = end_r.min(q_hi);
        let f = eq_at_index(&r[l - 2..], q) * rho_lo2;
        acc ^= f * eq_shifted_range(&r[..l - 2], &rho[2..], lo - q_lo, (base_rho >> 2) + (lo - base_r), hi - lo);
    }
    acc
}

/// Evaluate `sum_{l = base_r .. base_r + count - 1} eq(r, l)` in `O(L)` field ops.
pub fn eq_range_sum(r: &[BinExt], base_r: usize, count: usize) -> BinExt {
    let l = r.len();
    if count == 0 {
        return BinExt::ZERO;
    }
    let lim = 1usize << l;
    assert!(base_r + count <= lim);
    if base_r == 0 && count == lim {
        return BinExt::ONE;
    }
    let end_r = base_r + count;
    let end_is_full = end_r == lim;
    let mut dp = [BinExt::ZERO; 4];
    dp[(1 << 1) | usize::from(end_is_full)] = BinExt::ONE;
    for u in 0..l {
        let ru = r[u];
        let r0 = BinExt::ONE ^ ru;
        let lo_bit = (base_r >> u) & 1;
        let hi_bit = if end_is_full { 1 } else { (end_r >> u) & 1 };
        let mut next = [BinExt::ZERO; 4];
        for state in 0..4usize {
            let val = dp[state];
            if val == BinExt::ZERO {
                continue;
            }
            let ge_lo = (state >> 1) & 1;
            let lt_hi = state & 1;
            for (xb, rv) in [(0usize, r0), (1usize, ru)] {
                let n_ge_lo = if xb > lo_bit { 1 } else if xb < lo_bit { 0 } else { ge_lo };
                let n_lt_hi = if end_is_full { 1 } else if xb < hi_bit { 1 } else if xb > hi_bit { 0 } else { lt_hi };
                next[(n_ge_lo << 1) | n_lt_hi] ^= val * rv;
            }
        }
        dp = next;
    }
    dp[(1 << 1) | 1]
}

/// The first `n` entries of `eq_table(point)`. A region's row variables are padded to a registered
/// minimum, so its rows index a prefix of the table: the table of the variables that count the
/// rows, times every higher variable's factor at zero.
pub(crate) fn eq_prefix(point: &[BinExt], n: usize) -> Vec<BinExt> {
    let vars = n.max(1).next_power_of_two().trailing_zeros() as usize;
    assert!(vars <= point.len());
    let mut table = eq_table(&point[..vars]);
    table.truncate(n);
    let rest = point[vars..].iter().fold(BinExt::ONE, |acc, &r| acc * (BinExt::ONE ^ r));
    if rest != BinExt::ONE {
        let mut scaled = vec![BinExt::ZERO; n];
        scale_slice(rest, &table, &mut scaled);
        table = scaled;
    }
    table
}

/// `eq(point, index)` for the indices a region's terms read: the whole table when the terms
/// are many against its size, one product chain per read otherwise.
pub(crate) struct EqReads<'a> {
    point: &'a [BinExt],
    table: Option<Vec<BinExt>>,
}

impl<'a> EqReads<'a> {
    pub(crate) fn new(point: &'a [BinExt], reads: usize) -> Self {
        let vars = point.len();
        let table = (vars <= 14 && (1usize << vars) <= 2 * vars.max(1) * reads).then(|| eq_table(point));
        Self { point, table }
    }

    #[inline]
    pub(crate) fn get(&self, index: usize) -> BinExt {
        match &self.table {
            Some(table) => table[index],
            None => eq_at_index(self.point, index),
        }
    }
}

/// The lane weights of one region at one point. The rows of a region share few
/// (reference, first lane, lane count) triples, so each is evaluated once.
pub(crate) struct LaneWeights<'a> {
    r_lane: &'a [BinExt],
    rho_lane: &'a [BinExt],
    seen: Vec<((LaneRef, usize, usize), BinExt)>,
    last: usize,
}

impl<'a> LaneWeights<'a> {
    pub(crate) fn new(r_lane: &'a [BinExt], rho_lane: &'a [BinExt]) -> Self {
        Self { r_lane, rho_lane, seen: Vec::new(), last: 0 }
    }

    /// [`LaneRef::eval_weight`] of `lane_ref` over `start..start + count`.
    pub(crate) fn get(&mut self, lane_ref: LaneRef, start: usize, count: usize) -> BinExt {
        let key = (lane_ref, start, count);
        if let Some(&(k, v)) = self.seen.get(self.last) {
            if k == key {
                return v;
            }
        }
        if let Some(i) = self.seen.iter().position(|&(k, _)| k == key) {
            self.last = i;
            return self.seen[i].1;
        }
        let v = lane_ref.eval_weight(self.r_lane, self.rho_lane, start, count);
        self.last = self.seen.len();
        self.seen.push((key, v));
        v
    }
}

/// [`eq_range_sum`] of one point over the ranges of a region's rows, each range evaluated once.
pub(crate) struct RangeSums<'a> {
    r_lane: &'a [BinExt],
    seen: Vec<((usize, usize), BinExt)>,
    last: usize,
}

impl<'a> RangeSums<'a> {
    pub(crate) fn new(r_lane: &'a [BinExt]) -> Self {
        Self { r_lane, seen: Vec::new(), last: 0 }
    }

    pub(crate) fn get(&mut self, start: usize, count: usize) -> BinExt {
        let key = (start, count);
        if let Some(&(k, v)) = self.seen.get(self.last) {
            if k == key {
                return v;
            }
        }
        if let Some(i) = self.seen.iter().position(|&(k, _)| k == key) {
            self.last = i;
            return self.seen[i].1;
        }
        let v = eq_range_sum(self.r_lane, start, count);
        self.last = self.seen.len();
        self.seen.push((key, v));
        v
    }
}

/// Lane addressing mode for a structured term inside a SIMD region of `2^lane_vars` lanes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LaneRef {
    /// Same lane `l`.
    Same,
    /// Shifted lane `(l as isize + delta) as usize` (must stay in `0..2^lane_vars` for all active `l`).
    Shift(i32),
    /// Binary-tree child lane `2 * l + offset` (`(2 * l as isize + offset as isize)` must stay in bounds for active `l`).
    Child(i32),
    /// 4-way stride child lane `4 * l + offset` (`(4 * l as isize + offset as isize)` must stay in bounds for active `l`).
    Stride4(i32),
    /// Broadcast constant lane `fixed_lane` (e.g. shared challenge in lane `0`).
    Fixed(u32),
}

impl LaneRef {
    #[inline]
    pub fn resolve(self, lane: usize) -> usize {
        match self {
            LaneRef::Same => lane,
            LaneRef::Shift(d) => (lane as isize + d as isize) as usize,
            LaneRef::Child(off) => ((lane << 1) as isize + off as isize) as usize,
            LaneRef::Stride4(off) => ((lane << 2) as isize + off as isize) as usize,
            LaneRef::Fixed(fl) => fl as usize,
        }
    }

    /// Evaluate `sum_{l = start .. start + count - 1} eq(r_lane, l) * eq(rho_lane, self.resolve(l))` in `O(L)`.
    pub fn eval_weight(self, r_lane: &[BinExt], rho_lane: &[BinExt], start: usize, count: usize) -> BinExt {
        match self {
            LaneRef::Same => eq_shifted_range(r_lane, rho_lane, start, start, count),
            LaneRef::Shift(d) => {
                let dst = (start as isize + d as isize) as usize;
                eq_shifted_range(r_lane, rho_lane, start, dst, count)
            }
            LaneRef::Child(off) => {
                let dst = ((start << 1) as isize + off as isize) as usize;
                eq_child_range(r_lane, rho_lane, start, dst, count)
            }
            LaneRef::Stride4(off) => {
                let dst = ((start << 2) as isize + off as isize) as usize;
                eq_stride4_range(r_lane, rho_lane, start, dst, count)
            }
            LaneRef::Fixed(fl) => eq_range_sum(r_lane, start, count) * eq_at_index(rho_lane, fl as usize),
        }
    }

    fn append_bytes(self, out: &mut Vec<u8>) {
        match self {
            LaneRef::Same => out.push(0),
            LaneRef::Shift(d) => {
                out.push(1);
                out.extend_from_slice(&d.to_le_bytes());
            }
            LaneRef::Child(off) => {
                out.push(2);
                out.extend_from_slice(&off.to_le_bytes());
            }
            LaneRef::Stride4(off) => {
                out.push(4);
                out.extend_from_slice(&off.to_le_bytes());
            }
            LaneRef::Fixed(fl) => {
                out.push(3);
                out.extend_from_slice(&fl.to_le_bytes());
            }
        }
    }
}

// ------------------------------------------------------------------------------------------------
// Shared quadratic sumcheck helpers
// ------------------------------------------------------------------------------------------------

#[inline]
pub(crate) fn quad_next_claim(claim: BinExt, [c0, c2]: [BinExt; 2], r: BinExt) -> BinExt {
    c0 ^ (r * ((claim ^ c2) ^ (c2 * r)))
}

pub(crate) fn prove_quad_bits(
    mut w: Vec<BinExt>,
    seg_words: &[u64],
    label: &[u8],
    t: &mut BinTranscript,
) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let size = w.len();
    assert!(size >= 64 && size.is_power_of_two() && seg_words.len() == (size >> 6));
    let vars = size.trailing_zeros() as usize;
    let half = size / 2;
    let mut rounds = Vec::with_capacity(vars);
    let mut point = Vec::with_capacity(vars);

    let (mut c0, mut c2) = (BinExt::ZERO, BinExt::ZERO);
    for (w_idx, &word) in seg_words.iter().enumerate() {
        if word == 0 {
            continue;
        }
        let base_pair = w_idx << 5;
        for p in 0..32usize {
            let bits = (word >> (p << 1)) & 3;
            if bits == 0 {
                continue;
            }
            let k = base_pair | p;
            let (w0, w1) = (w[2 * k], w[2 * k + 1]);
            if (bits & 1) != 0 {
                c0 ^= w0;
            }
            if bits == 1 || bits == 2 {
                c2 ^= w0 ^ w1;
            }
        }
    }
    let msg0 = [c0, c2];
    t.absorb_ext(label, &msg0);
    let r0 = t.challenge_ext();
    rounds.push(msg0);
    point.push(r0);

    let fold_bit = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
    let mut m = Vec::with_capacity(half);
    for &word in seg_words {
        for p in 0..32usize {
            m.push(fold_bit[((word >> (p << 1)) & 3) as usize]);
        }
    }
    w = fold(&w, r0);

    for _ in 1..vars {
        let msg = if w.len() >= 1 << 12 {
            dsig_field::sumcheck::quadratic_message(&w, &m)
        } else {
            pair_products_c02(&w, &m)
        };
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (rounds, point, m[0])
}

pub(crate) fn verify_quad_inner(
    mut claim: BinExt,
    rounds: &[[BinExt; 2]],
    expected_vars: usize,
    label: &[u8],
    t: &mut BinTranscript,
) -> Option<(Vec<BinExt>, BinExt)> {
    if rounds.len() != expected_vars {
        return None;
    }
    let mut point = Vec::with_capacity(expected_vars);
    for &msg in rounds {
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        claim = quad_next_claim(claim, msg, r);
        point.push(r);
    }
    Some((point, claim))
}

pub(crate) fn write_quad_rounds(w: &mut Writer, rounds: &[[BinExt; 2]]) {
    w.count(rounds.len());
    for pair in rounds {
        w.exts(pair);
    }
}

pub(crate) fn read_quad_rounds(r: &mut Reader<'_>) -> Option<Vec<[BinExt; 2]>> {
    let count = r.count()?;
    let elems = r.exts(count.checked_mul(2)?)?;
    Some(elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect())
}

#[inline(always)]
pub(crate) fn eq3_array(r: &[BinExt]) -> [BinExt; 8] {
    let (a0, b0, c0) = (BinExt::ONE ^ r[0], BinExt::ONE ^ r[1], BinExt::ONE ^ r[2]);
    let c0b0 = c0 * b0;
    let c0b1 = c0 ^ c0b0;
    let c1b0 = b0 ^ c0b0;
    let c1b1 = BinExt::ONE ^ c0 ^ b0 ^ c0b0;
    let e0 = c0b0 * a0;
    let e2 = c0b1 * a0;
    let e4 = c1b0 * a0;
    let e6 = c1b1 * a0;
    [e0, c0b0 ^ e0, e2, c0b1 ^ e2, e4, c1b0 ^ e4, e6, c1b1 ^ e6]
}

/// Expand `coeff * beta(b)^{2^frob}` (`b in 0..320`) into `slot_dst[0..320]`.
pub(crate) fn expand_binext_frob_weights(slot_dst: &mut [BinExt], frob: u16, coeff: BinExt) {
    if coeff == BinExt::ZERO {
        return;
    }
    let f = (frob as usize) % BINEXT_BITS;
    let mut x_cur = GF2_64(2);
    for _ in 0..(f & 63) {
        x_cur = x_cur.square();
    }
    let mut y_cur = BinExt::Y;
    for _ in 0..f {
        y_cur = y_cur.square();
    }
    let mut yp = [BinExt::ONE; 5];
    for k in 1..5 {
        yp[k] = yp[k - 1] * y_cur;
    }
    let mut xp = [GF2_64::ONE; 64];
    for j in 1..64 {
        xp[j] = xp[j - 1] * x_cur;
    }
    for k in 0..5 {
        let yc = coeff * yp[k];
        let base = k << 6;
        for j in 0..64 {
            slot_dst[base | j] ^= yc.mul_gf64(xp[j]);
        }
    }
}

/// Expand `coeff * (X^j)^{2^frob}` (`j in 0..64`) into `word_dst[0..64]` for a packed `GF2_64` sub-word.
pub(crate) fn expand_gf64_frob_weights(word_dst: &mut [BinExt], frob: u16, coeff: BinExt) {
    if coeff == BinExt::ZERO {
        return;
    }
    let f = (frob as usize) % 64;
    let mut x_cur = GF2_64(2);
    for _ in 0..f {
        x_cur = x_cur.square();
    }
    let mut xp = GF2_64::ONE;
    for slot in word_dst.iter_mut().take(64) {
        *slot ^= coeff.mul_gf64(xp);
        xp *= x_cur;
    }
}

/// Closed-form `O(6)` evaluation of `sum_{j=0..63} (X^j)^{2^frob} * eq(rho_6, j)`.
pub fn tilde_beta_gf64(frob: u16, rho_6: &[BinExt]) -> BinExt {
    assert_eq!(rho_6.len(), 6);
    let f = (frob as usize) % 64;
    let mut x_cur = GF2_64(2);
    for _ in 0..f {
        x_cur = x_cur.square();
    }
    let mut acc = BinExt::ONE;
    let mut x_pow = x_cur;
    for &r in rho_6 {
        let term = (BinExt::ONE ^ r) ^ r.mul_gf64(x_pow);
        acc *= term;
        x_pow = x_pow.square();
    }
    acc
}

// ------------------------------------------------------------------------------------------------
// 1. RowSimdBinExtCo: Row-Major Multi-Region Structured GF(2^320) Coprocessor
// ------------------------------------------------------------------------------------------------

pub const LABEL_SBE_BIND: &[u8] = b"dsig-recursion/row-binext/v1";
pub const LABEL_SBE_OUTER: &[u8] = b"dsig-recursion/row-binext/outer";
pub const LABEL_SBE_FINALS: &[u8] = b"dsig-recursion/row-binext/finals";
pub const LABEL_SBE_INNER: &[u8] = b"dsig-recursion/row-binext/inner";
pub const LABEL_SBE_VAL: &[u8] = b"dsig-recursion/row-binext/val";

/// One structured term referencing `(lane_ref(lane), slot)` under zero-gate Frobenius `x^{2^frob}`.
/// When `gf64_word == Some(w)` (`w in 0..8`), reads word `w` of the 512-bit slot as a `GF2_64`
/// element embedded into `BinExt` (packing 8 `GF2_64` elements per 512-bit slot with zero bloat!).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct RowBinExtTerm {
    pub slot: u32,
    pub frob: u16,
    pub lane_ref: LaneRef,
    pub gf64_word: Option<u8>,
}

impl RowBinExtTerm {
    pub const fn same(slot: u32) -> Self {
        Self { slot, frob: 0, lane_ref: LaneRef::Same, gf64_word: None }
    }
    pub const fn same_frob(slot: u32, frob: u16) -> Self {
        Self { slot, frob: frob % (BINEXT_BITS as u16), lane_ref: LaneRef::Same, gf64_word: None }
    }
    pub const fn same_gf64(slot: u32, word: u8) -> Self {
        Self { slot, frob: 0, lane_ref: LaneRef::Same, gf64_word: Some(word) }
    }
    pub const fn shifted(slot: u32, frob: u16, delta: i32) -> Self {
        Self { slot, frob: frob % (BINEXT_BITS as u16), lane_ref: LaneRef::Shift(delta), gf64_word: None }
    }
    pub const fn shifted_gf64(slot: u32, word: u8, delta: i32) -> Self {
        Self { slot, frob: 0, lane_ref: LaneRef::Shift(delta), gf64_word: Some(word) }
    }
    pub const fn fixed(slot: u32, frob: u16, fixed_lane: u32) -> Self {
        Self { slot, frob: frob % (BINEXT_BITS as u16), lane_ref: LaneRef::Fixed(fixed_lane), gf64_word: None }
    }
    pub const fn child(slot: u32, frob: u16, off: i32) -> Self {
        Self { slot, frob: frob % (BINEXT_BITS as u16), lane_ref: LaneRef::Child(off), gf64_word: None }
    }
}

/// Affine form `constant ^ sum_t X_{t.lane_ref(l), t.slot}^{2^{t.frob}}`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RowBinExtLin {
    pub terms: Vec<RowBinExtTerm>,
    pub constant: BinExt,
}

impl RowBinExtLin {
    pub fn zero() -> Self {
        Self { terms: Vec::new(), constant: BinExt::ZERO }
    }
    pub fn constant(c: BinExt) -> Self {
        Self { terms: Vec::new(), constant: c }
    }
    pub fn same(slot: u32) -> Self {
        Self { terms: vec![RowBinExtTerm::same(slot)], constant: BinExt::ZERO }
    }
    pub fn with_term(mut self, t: RowBinExtTerm) -> Self {
        self.terms.push(t);
        self
    }
    pub fn with_same(self, slot: u32) -> Self {
        self.with_term(RowBinExtTerm::same(slot))
    }
    pub fn with_const(mut self, c: BinExt) -> Self {
        self.constant ^= c;
        self
    }
    pub fn xor_with(&self, other: &Self) -> Self {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        terms.extend_from_slice(&self.terms);
        terms.extend_from_slice(&other.terms);
        let mut out = Self { terms, constant: self.constant ^ other.constant };
        out.canonicalize();
        out
    }
    pub fn canonicalize(&mut self) {
        for t in &mut self.terms {
            t.frob %= BINEXT_BITS as u16;
        }
        self.terms.sort_unstable();
        let mut compact = Vec::with_capacity(self.terms.len());
        let mut i = 0;
        while i < self.terms.len() {
            if i + 1 < self.terms.len() && self.terms[i] == self.terms[i + 1] {
                i += 2;
            } else {
                compact.push(self.terms[i]);
                i += 1;
            }
        }
        self.terms = compact;
    }
}

/// One structured row enforcing `A_i(l) * B_i(l) ^ C_i(l) == 0` for `l in active_start .. active_start + active_count`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowBinExtRow {
    pub active_start: usize,
    pub active_count: usize,
    pub a: RowBinExtLin,
    pub b: RowBinExtLin,
    pub c: RowBinExtLin,
}

/// Cross-segment `B` mask operand for a [`StructWordRow`]: for active lane `l in active_start..active_start+active_count`,
/// reads word `word_idx` of lane `lane_base + (l - active_start)` from `seg`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CrossSegMask {
    pub seg: SegId,
    pub lane_vars: usize,
    pub word_vars: usize,
    pub word_idx: u32,
    pub lane_base: usize,
    pub op: ShiftOp,
}

/// One row-major SIMD `BinExt` region of `2^lane_vars` lanes x `2^slot_vars` 512-bit slots.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowBinExtRegion {
    pub seg: SegId,
    pub lane_vars: usize,
    pub slot_vars: usize,
    /// Bitmask of slots (`s < 64`) holding packed `8 x GF2_64` words (words `5..8` are NOT zeroed on those slots).
    pub packed_gf64_slots: u64,
    /// Minimum `row_vars` ceiling (fixes outer sumcheck round count independently of final row count).
    pub min_row_vars: usize,
    /// Optional lane range `[tail_lane_start, tail_lane_end.min(num_lanes()))` over which canonical
    /// zero-tail bits `320..512` are enforced (default `0..usize::MAX` covers the whole segment).
    pub tail_lane_start: usize,
    pub tail_lane_end: usize,
    pub rows: Vec<RowBinExtRow>,
}

impl RowBinExtRegion {
    pub fn new(seg: SegId, lane_vars: usize, slot_vars: usize) -> Self {
        Self {
            seg,
            lane_vars,
            slot_vars,
            packed_gf64_slots: 0,
            min_row_vars: 0,
            tail_lane_start: 0,
            tail_lane_end: usize::MAX,
            rows: Vec::new(),
        }
    }

    /// Effective half-open lane range `[start, end)` checked for canonical zero-tail bits `320..512`.
    #[inline]
    pub fn tail_lane_range(&self) -> (usize, usize) {
        let n = self.num_lanes();
        (self.tail_lane_start.min(n), self.tail_lane_end.min(n))
    }

    pub fn is_packed_gf64_slot(&self, slot: usize) -> bool {
        slot < 64 && ((self.packed_gf64_slots >> slot) & 1) == 1
    }

    pub fn num_lanes(&self) -> usize {
        1usize << self.lane_vars
    }

    pub fn num_slots(&self) -> usize {
        1usize << self.slot_vars
    }

    pub fn row_vars(&self) -> usize {
        (self.rows.len().max(1).next_power_of_two().trailing_zeros() as usize).max(self.min_row_vars)
    }

    pub fn segment_vars(&self) -> usize {
        SLOT_BIT_VARS + self.slot_vars + self.lane_vars
    }

    pub fn outer_vars(&self) -> usize {
        self.row_vars() + self.lane_vars
    }

    pub fn push_mul(&mut self, active_start: usize, active_count: usize, mut a: RowBinExtLin, mut b: RowBinExtLin, mut c: RowBinExtLin) {
        a.canonicalize();
        b.canonicalize();
        c.canonicalize();
        self.rows.push(RowBinExtRow { active_start, active_count, a, b, c });
    }

    pub fn push_lin(&mut self, active_start: usize, active_count: usize, c: RowBinExtLin) {
        self.push_mul(active_start, active_count, RowBinExtLin::zero(), RowBinExtLin::zero(), c);
    }

    /// Global word index of limb `limb in 0..8` of `(lane, slot)` in `table.words`.
    pub fn word_index(&self, layout: &Layout, lane: usize, slot: usize, limb: usize) -> usize {
        assert!(lane < self.num_lanes() && slot < self.num_slots() && limb < SLOT_WORD_STRIDE);
        let slot_stride = self.num_slots() * SLOT_WORD_STRIDE;
        layout.word_range(self.seg).start + lane * slot_stride + slot * SLOT_WORD_STRIDE + limb
    }

    /// Write `val` into `(lane, slot)` of `seg_words` (`words 0..5 = val`, `words 5..8 = 0`).
    #[inline]
    pub fn write_slot(seg_words: &mut [u64], slot_vars: usize, lane: usize, slot: usize, val: BinExt) {
        let base = ((lane << slot_vars) | slot) * SLOT_WORD_STRIDE;
        for k in 0..5 {
            seg_words[base + k] = val.0[k].0;
        }
        seg_words[base + 5] = 0;
        seg_words[base + 6] = 0;
        seg_words[base + 7] = 0;
    }

    /// Read `BinExt` from `(lane, slot)` of `seg_words`.
    #[inline]
    pub fn read_slot(seg_words: &[u64], slot_vars: usize, lane: usize, slot: usize) -> BinExt {
        let base = ((lane << slot_vars) | slot) * SLOT_WORD_STRIDE;
        BinExt(core::array::from_fn(|k| GF2_64(seg_words[base + k])))
    }

    pub(crate) fn validate(&self, layout: &Layout) -> Result<(), StructuredError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.segment_vars()) {
            return Err(StructuredError::Segment);
        }
        let n_lanes = self.num_lanes();
        let n_slots = self.num_slots();
        if self.tail_lane_start > self.tail_lane_end.min(n_lanes) {
            return Err(StructuredError::Segment);
        }
        for row in &self.rows {
            if row.active_start.checked_add(row.active_count).is_none_or(|e| e > n_lanes) {
                return Err(StructuredError::Segment);
            }
            for lin in [&row.a, &row.b, &row.c] {
                for &t in &lin.terms {
                    if (t.slot as usize) >= n_slots || (t.frob as usize) >= BINEXT_BITS {
                        return Err(StructuredError::Segment);
                    }
                    if let Some(w) = t.gf64_word {
                        if (w as usize) >= SLOT_WORD_STRIDE {
                            return Err(StructuredError::Segment);
                        }
                    }
                    if row.active_count > 0 {
                        let first = row.active_start;
                        let last = row.active_start + row.active_count - 1;
                        let check_l = |l: usize| -> Result<(), StructuredError> {
                            match t.lane_ref {
                                LaneRef::Same => Ok(()),
                                LaneRef::Shift(d) => {
                                    let v = l as isize + d as isize;
                                    if v >= 0 && (v as usize) < n_lanes { Ok(()) } else { Err(StructuredError::Segment) }
                                }
                                LaneRef::Child(off) => {
                                    let v = (l << 1) as isize + off as isize;
                                    if v >= 0 && (v as usize) < n_lanes { Ok(()) } else { Err(StructuredError::Segment) }
                                }
                                LaneRef::Stride4(off) => {
                                    let v = (l << 2) as isize + off as isize;
                                    if v >= 0 && (v as usize) < n_lanes { Ok(()) } else { Err(StructuredError::Segment) }
                                }
                                LaneRef::Fixed(fl) => {
                                    if (fl as usize) < n_lanes { Ok(()) } else { Err(StructuredError::Segment) }
                                }
                            }
                        };
                        check_l(first)?;
                        check_l(last)?;
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn eval_lin_words(lin: &RowBinExtLin, seg_words: &[u64], slot_vars: usize, lane: usize) -> BinExt {
        let mut acc = lin.constant;
        for &t in &lin.terms {
            let l = t.lane_ref.resolve(lane);
            let base = ((l << slot_vars) | (t.slot as usize)) * SLOT_WORD_STRIDE;
            let v = match t.gf64_word {
                None => BinExt(core::array::from_fn(|k| GF2_64(seg_words[base + k]))),
                Some(w) => BinExt::from_gf64(GF2_64(seg_words[base + w as usize])),
            };
            acc ^= apply_frob(v, t.frob);
        }
        acc
    }

    /// Check all rows and zero-tail words on `seg_words`.
    pub fn check_witness(&self, seg_words: &[u64]) -> Result<(), (usize, usize)> {
        let n_lanes = self.num_lanes();
        let n_slots = self.num_slots();
        let total_slots = n_lanes * n_slots;
        if self.tail_lane_start > self.tail_lane_end.min(n_lanes) {
            return Err((0, 0));
        }
        if seg_words.len() < total_slots * SLOT_WORD_STRIDE {
            return Err((0, 0));
        }
        let (t_start, t_end) = self.tail_lane_range();
        for l in t_start..t_end {
            for s in 0..n_slots {
                if self.is_packed_gf64_slot(s) {
                    continue;
                }
                let base = ((l << self.slot_vars) | s) * SLOT_WORD_STRIDE;
                if seg_words[base + 5] != 0 || seg_words[base + 6] != 0 || seg_words[base + 7] != 0 {
                    return Err((l, self.rows.len() + s));
                }
            }
        }
        for (ri, row) in self.rows.iter().enumerate() {
            for l in row.active_start..row.active_start + row.active_count {
                let va = Self::eval_lin_words(&row.a, seg_words, self.slot_vars, l);
                let vb = Self::eval_lin_words(&row.b, seg_words, self.slot_vars, l);
                let vc = Self::eval_lin_words(&row.c, seg_words, self.slot_vars, l);
                if (va * vb) ^ vc != BinExt::ZERO {
                    return Err((l, ri));
                }
            }
        }
        Ok(())
    }

    /// Every `(lane, row)` whose row equation fails (the zero tails are [`Self::check_witness`]'s).
    pub fn violations(&self, seg_words: &[u64]) -> Vec<(usize, usize)> {
        let mut out = Vec::new();
        for (ri, row) in self.rows.iter().enumerate() {
            for l in row.active_start..row.active_start + row.active_count {
                let va = Self::eval_lin_words(&row.a, seg_words, self.slot_vars, l);
                let vb = Self::eval_lin_words(&row.b, seg_words, self.slot_vars, l);
                let vc = Self::eval_lin_words(&row.c, seg_words, self.slot_vars, l);
                if (va * vb) ^ vc != BinExt::ZERO {
                    out.push((l, ri));
                }
            }
        }
        out
    }

    pub(crate) fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        let (t_start, t_end) = self.tail_lane_range();
        for x in [self.seg.0, self.lane_vars, self.slot_vars, self.min_row_vars, t_start, t_end, self.rows.len()] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        out.extend_from_slice(&self.packed_gf64_slots.to_le_bytes());
        for row in &self.rows {
            out.extend_from_slice(&(row.active_start as u64).to_le_bytes());
            out.extend_from_slice(&(row.active_count as u64).to_le_bytes());
            for lin in [&row.a, &row.b, &row.c] {
                out.extend_from_slice(&lin.constant.to_bytes());
                out.extend_from_slice(&(lin.terms.len() as u64).to_le_bytes());
                for &t in &lin.terms {
                    out.extend_from_slice(&t.slot.to_le_bytes());
                    out.extend_from_slice(&t.frob.to_le_bytes());
                    out.push(t.gf64_word.map_or(0xFF, |w| w));
                    t.lane_ref.append_bytes(out);
                }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StructuredError {
    Segment,
    ProofShape,
    OuterFinal,
    InnerFinal { region: usize },
    LinkFinal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RowSimdBinExtProof {
    pub outer: Vec<Vec<BinExt>>,
    pub finals: Vec<[BinExt; 3]>,
    pub inners: Vec<Vec<[BinExt; 2]>>,
    pub seg_vals: Vec<BinExt>,
}

impl RowSimdBinExtProof {
    pub fn byte_len(&self) -> usize {
        let outer_e: usize = self.outer.iter().map(Vec::len).sum();
        let inner_r: usize = self.inners.iter().map(Vec::len).sum();
        BIN_EXT_BYTES * (outer_e + 4 * self.finals.len() + 2 * inner_r)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.rounds(&self.outer);
        w.count(self.finals.len());
        for fin in &self.finals {
            w.exts(fin);
        }
        for inner in &self.inners {
            write_quad_rounds(&mut w, inner);
        }
        w.exts(&self.seg_vals);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let outer = r.rounds()?;
        let k = r.count()?;
        if k == 0 || k > 64 {
            return None;
        }
        let flat = r.exts(k.checked_mul(3)?)?;
        let finals: Vec<[BinExt; 3]> = flat.chunks_exact(3).map(|c| [c[0], c[1], c[2]]).collect();
        let mut inners = Vec::with_capacity(k);
        for _ in 0..k {
            inners.push(read_quad_rounds(&mut r)?);
        }
        let seg_vals = r.exts(k)?;
        r.finish()?;
        Some(Self { outer, finals, inners, seg_vals })
    }
}

/// Multi-region row-major structured `GF(2^320)` coprocessor with `O(num_rules * log B)` verifier.
#[derive(Clone, Debug)]
pub struct RowSimdBinExtCo {
    pub regions: Vec<RowBinExtRegion>,
    digest: [u8; 32],
}

impl RowSimdBinExtCo {
    pub fn new(layout: &Layout, regions: Vec<RowBinExtRegion>) -> Result<Self, StructuredError> {
        if regions.is_empty() {
            return Err(StructuredError::Segment);
        }
        let mut buf = b"dsig-recursion/row-binext-sys/v1".to_vec();
        buf.extend_from_slice(&(regions.len() as u64).to_le_bytes());
        for reg in &regions {
            reg.validate(layout)?;
            reg.append_digest_bytes(&mut buf);
        }
        let mut digest = [0u8; 32];
        dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
        Ok(Self { regions, digest })
    }

    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }

    pub fn max_outer_vars(&self) -> usize {
        self.regions.iter().map(RowBinExtRegion::outer_vars).max().unwrap_or(0)
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), StructuredError> {
        for reg in &self.regions {
            reg.validate(layout)?;
        }
        t.absorb_digest32(LABEL_SBE_BIND, &self.digest);
        let w_max = self.max_outer_vars();
        let tau = t.challenge_exts(w_max);
        let alpha = t.challenge_ext();
        let mut alpha_pow = Vec::with_capacity(self.regions.len());
        let mut cur = BinExt::ONE;
        for _ in 0..self.regions.len() {
            alpha_pow.push(cur);
            cur *= alpha;
        }
        Ok((tau, alpha_pow))
    }

    /// Evaluate region `m`'s exact analytical inner weight `W_m~(rho_bit, rho_slot, rho_lane)` in
    /// `O(|terms_m| * lane_vars_m + slot_vars_m)`.
    pub fn eval_region_weight(
        reg: &RowBinExtRegion,
        r_i: &[BinExt],
        r_lane: &[BinExt],
        tau_tail_bit: &[BinExt],
        tau_tail_slot: &[BinExt],
        tau_tail_lane: &[BinExt],
        rho: &[BinExt],
        gamma: BinExt,
    ) -> BinExt {
        let g2 = gamma.square();
        let g3 = g2 * gamma;
        let rho_bit = &rho[..SLOT_BIT_VARS];
        let rho_slot = &rho[SLOT_BIT_VARS..SLOT_BIT_VARS + reg.slot_vars];
        let rho_lane = &rho[SLOT_BIT_VARS + reg.slot_vars..];

        let eq_r_i = eq_prefix(r_i, reg.rows.len());
        let reads = reg.rows.iter().map(|row| row.a.terms.len() + row.b.terms.len() + row.c.terms.len()).sum();
        let eq_rho_slot = EqReads::new(rho_slot, reads);
        let get_eq_rho_slot = |slot: usize| -> BinExt { eq_rho_slot.get(slot) };
        let mut lanes = LaneWeights::new(r_lane, rho_lane);
        let eq_rho_k = eq3_array(&rho_bit[6..9]);

        let mut beta_cache: [Option<BinExt>; BINEXT_BITS] = [None; BINEXT_BITS];
        let mut get_beta = |frob: u16| -> BinExt {
            let f = (frob as usize) % BINEXT_BITS;
            if let Some(v) = beta_cache[f] {
                v
            } else {
                let v = tilde_beta_frob(f as u16, rho_bit);
                beta_cache[f] = Some(v);
                v
            }
        };
        let mut gf64_cache: [Option<BinExt>; 64] = [None; 64];
        let mut get_gf64 = |frob: u16| -> BinExt {
            let f = (frob as usize) % 64;
            if let Some(v) = gf64_cache[f] {
                v
            } else {
                let v = tilde_beta_gf64(f as u16, &rho_bit[..6]);
                gf64_cache[f] = Some(v);
                v
            }
        };

        let mut alg_acc = BinExt::ZERO;
        for (i, row) in reg.rows.iter().enumerate() {
            if row.active_count == 0 {
                continue;
            }
            let ei = eq_r_i[i];
            let coeffs = [ei, ei * gamma, ei * g2];
            for (side, lin) in [&row.a, &row.b, &row.c].iter().enumerate() {
                let c = coeffs[side];
                for &term in &lin.terms {
                    let lw = lanes.get(term.lane_ref, row.active_start, row.active_count);
                    let bw = match term.gf64_word {
                        None => get_beta(term.frob),
                        Some(w) => eq_rho_k[w as usize] * get_gf64(term.frob),
                    };
                    alg_acc ^= c * lw * get_eq_rho_slot(term.slot as usize) * bw;
                }
            }
        }

        // O(slot_vars + lane_vars) closed-form tail weight on bits `320..512` (`k in 5..8`).
        let low6_dot = (0..6).fold(BinExt::ONE, |acc, u| acc * (BinExt::ONE ^ tau_tail_bit[u] ^ rho_bit[u]));
        let eq_tau_k = eq3_array(&tau_tail_bit[6..9]);
        let high3_dot = (eq_tau_k[5] * eq_rho_k[5]) ^ (eq_tau_k[6] * eq_rho_k[6]) ^ (eq_tau_k[7] * eq_rho_k[7]);
        let slot_tail_dot = if reg.packed_gf64_slots == 0 {
            eq_eval(tau_tail_slot, rho_slot)
        } else {
            // Subtract only the packed `GF2_64` slots (`< 64`) from the full `eq_eval(tau_tail_slot, rho_slot)`
            // so this stays `O(slot_vars)` even when `slot_vars > 14`!
            let mut dot = eq_eval(tau_tail_slot, rho_slot);
            let mut mask = reg.packed_gf64_slots;
            let n_slots = reg.num_slots();
            while mask != 0 {
                let s = mask.trailing_zeros() as usize;
                mask &= mask - 1;
                if s < n_slots {
                    dot ^= eq_at_index(tau_tail_slot, s) * get_eq_rho_slot(s);
                }
            }
            dot
        };
        let (t_start, t_end) = reg.tail_lane_range();
        let t_cnt = t_end.saturating_sub(t_start);
        let lane_tail_dot = if t_start == 0 && t_cnt == reg.num_lanes() {
            eq_eval(tau_tail_lane, rho_lane)
        } else {
            eq_shifted_range(tau_tail_lane, rho_lane, t_start, t_start, t_cnt)
        };
        let tail_acc = g3 * slot_tail_dot * lane_tail_dot * low6_dot * high3_dot;
        alg_acc ^ tail_acc
    }

    /// Evaluate region `m`'s exact public constant sum in `O(num_rows_m * lane_vars_m)`.
    pub fn eval_region_const_sum(reg: &RowBinExtRegion, r_i: &[BinExt], r_lane: &[BinExt], gamma: BinExt) -> BinExt {
        let g2 = gamma.square();
        let eq_r_i = eq_prefix(r_i, reg.rows.len());
        let mut ranges = RangeSums::new(r_lane);
        let mut acc = BinExt::ZERO;
        for (i, row) in reg.rows.iter().enumerate() {
            if row.active_count == 0 {
                continue;
            }
            let rc = row.a.constant ^ (gamma * row.b.constant) ^ (g2 * row.c.constant);
            if rc != BinExt::ZERO {
                let lsum = ranges.get(row.active_start, row.active_count);
                acc ^= (eq_r_i[i] * lsum) * rc;
            }
        }
        acc
    }
}

impl CoProver for RowSimdBinExtCo {
    type Proof = RowSimdBinExtProof;
    type Error = StructuredError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(RowSimdBinExtProof, Vec<Claim>), StructuredError> {
        let (tau, alpha_pow) = self.bind(table.layout, t)?;
        let w_max = self.max_outer_vars();
        let k_reg = self.regions.len();

        let mut suf_tau0 = vec![BinExt::ONE; w_max + 1];
        for q in (0..w_max).rev() {
            suf_tau0[q] = suf_tau0[q + 1] * (BinExt::ONE ^ tau[q]);
        }
        let mut e_tbl = eq_table(&tau);

        // Materialize `(a_m, b_m, c_m)` of exact size `2^{w_m}` per region (zero padding to `2^w_max`!).
        let mut active: Vec<(usize, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>)> = Vec::with_capacity(k_reg);
        for reg in &self.regions {
            let rv = reg.row_vars();
            let lv = reg.lane_vars;
            let wm = rv + lv;
            let seg_words = table.segment(reg.seg);
            let size = 1usize << wm;
            let mut a = vec![BinExt::ZERO; size];
            let mut b = vec![BinExt::ZERO; size];
            let mut c = vec![BinExt::ZERO; size];
            for (i, row) in reg.rows.iter().enumerate() {
                for l in row.active_start..row.active_start + row.active_count {
                    let idx = (l << rv) | i;
                    a[idx] = RowBinExtRegion::eval_lin_words(&row.a, seg_words, reg.slot_vars, l);
                    b[idx] = RowBinExtRegion::eval_lin_words(&row.b, seg_words, reg.slot_vars, l);
                    c[idx] = RowBinExtRegion::eval_lin_words(&row.c, seg_words, reg.slot_vars, l);
                }
            }
            active.push((wm, a, b, c));
        }

        let x2 = BinExt::domain_node(2);
        let x3 = BinExt::domain_node(3);
        let mut outer = Vec::with_capacity(w_max);
        let mut r_outer = Vec::with_capacity(w_max);
        let mut finals = vec![[BinExt::ZERO; 3]; k_reg];
        let mut eq_pref = BinExt::ONE;
        let mut finished_pref = BinExt::ZERO;

        for round_idx in 0..w_max {
            // Check any region with `wm == round_idx` (possible only if `wm == 0` at `round_idx == 0`).
            for m in 0..k_reg {
                if active[m].0 == round_idx && !active[m].1.is_empty() {
                    let va = active[m].1[0];
                    let vb = active[m].2[0];
                    let vc = active[m].3[0];
                    finals[m] = [va, vb, vc];
                    finished_pref ^= alpha_pow[m] * eq_pref * ((va * vb) ^ vc);
                    active[m].1.clear();
                    active[m].2.clear();
                    active[m].3.clear();
                }
            }

            let (mut s0, mut s1, mut s2, mut s3) = if finished_pref == BinExt::ZERO {
                (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO)
            } else {
                let scale = finished_pref * suf_tau0[round_idx + 1];
                let one_plus_tau = BinExt::ONE ^ tau[round_idx];
                (
                    scale * one_plus_tau,
                    BinExt::ZERO,
                    scale * (one_plus_tau ^ x2) * (BinExt::ONE ^ x2),
                    scale * (one_plus_tau ^ x3) * (BinExt::ONE ^ x3),
                )
            };

            for (m, (_, a, b, c)) in active.iter().enumerate() {
                if a.is_empty() {
                    continue;
                }
                let half = a.len() / 2;
                let (mut m0, mut m1, mut m2, mut m3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                for k in 0..half {
                    let (e0, e1) = (e_tbl[2 * k], e_tbl[2 * k + 1]);
                    let (a0, a1) = (a[2 * k], a[2 * k + 1]);
                    let (b0, b1) = (b[2 * k], b[2 * k + 1]);
                    let (c0, c1) = (c[2 * k], c[2 * k + 1]);
                    m0 ^= e0 * ((a0 * b0) ^ c0);
                    m1 ^= e1 * ((a1 * b1) ^ c1);
                    let (de, da, db, dc) = (e0 ^ e1, a0 ^ a1, b0 ^ b1, c0 ^ c1);
                    m2 ^= (e0 ^ (x2 * de)) * (((a0 ^ (x2 * da)) * (b0 ^ (x2 * db))) ^ (c0 ^ (x2 * dc)));
                    m3 ^= (e0 ^ (x3 * de)) * (((a0 ^ (x3 * da)) * (b0 ^ (x3 * db))) ^ (c0 ^ (x3 * dc)));
                }
                let am = alpha_pow[m];
                s0 ^= am * m0;
                s1 ^= am * m1;
                s2 ^= am * m2;
                s3 ^= am * m3;
            }

            let msg = encode_round_evals(&[s0, s1, s2, s3]);
            t.absorb_ext(LABEL_SBE_OUTER, &msg);
            let r = t.challenge_ext();
            outer.push(msg);
            r_outer.push(r);

            let eq_step = BinExt::ONE ^ tau[round_idx] ^ r;
            finished_pref *= eq_step * (BinExt::ONE ^ r);
            eq_pref *= eq_step;
            e_tbl = fold(&e_tbl, r);

            for (m, (wm, a, b, c)) in active.iter_mut().enumerate() {
                if a.is_empty() {
                    continue;
                }
                *a = fold(a, r);
                *b = fold(b, r);
                *c = fold(c, r);
                if *wm == round_idx + 1 {
                    let (va, vb, vc) = (a[0], b[0], c[0]);
                    finals[m] = [va, vb, vc];
                    finished_pref ^= alpha_pow[m] * eq_pref * ((va * vb) ^ vc);
                    a.clear();
                    b.clear();
                    c.clear();
                }
            }
        }
        // Handle `w_max == 0` edge case.
        if w_max == 0 {
            for m in 0..k_reg {
                finals[m] = [active[m].1[0], active[m].2[0], active[m].3[0]];
            }
        }

        for fin in &finals {
            t.absorb_ext(LABEL_SBE_FINALS, fin);
        }

        let mut inners = Vec::with_capacity(k_reg);
        let mut seg_vals = Vec::with_capacity(k_reg);
        let mut claims = Vec::with_capacity(k_reg);

        for reg in &self.regions {
            let gamma = t.challenge_ext();
            let tau_tail_bit = t.challenge_exts(SLOT_BIT_VARS);
            let tau_tail_slot = t.challenge_exts(reg.slot_vars);
            let tau_tail_lane = t.challenge_exts(reg.lane_vars);

            let rv = reg.row_vars();
            let r_i = &r_outer[..rv];
            let r_lane = &r_outer[rv..rv + reg.lane_vars];
            let eq_r_i = eq_prefix(r_i, reg.rows.len());
            let eq_r_lane = eq_table(r_lane);

            let g2 = gamma.square();
            let g3 = g2 * gamma;
            let n_lanes = reg.num_lanes();
            let n_slots = reg.num_slots();
            let seg_bits = 1usize << reg.segment_vars();
            let mut w_tbl = vec![BinExt::ZERO; seg_bits];

            // Coalesce `(dst_lane, slot, frob)` coefficients before expanding into 320 bits (or 64 bits for `gf64_word`).
            let mut slot_id = vec![BinExt::ZERO; n_lanes * n_slots];
            let mut frob_acc: Vec<(usize, u16, BinExt)> = Vec::new();
            let mut gf64_acc: Vec<(usize, u8, u16, BinExt)> = Vec::new();
            let mut ranges = RangeSums::new(r_lane);
            for (i, row) in reg.rows.iter().enumerate() {
                let ei = eq_r_i[i];
                if ei == BinExt::ZERO || row.active_count == 0 {
                    continue;
                }
                let side_g = [BinExt::ONE, gamma, g2];
                for (side, lin) in [&row.a, &row.b, &row.c].iter().enumerate() {
                    if lin.terms.is_empty() {
                        continue;
                    }
                    let eg = ei * side_g[side];
                    for &term in &lin.terms {
                        match term.lane_ref {
                            LaneRef::Fixed(fl) => {
                                let coeff = eg * ranges.get(row.active_start, row.active_count);
                                let dst = ((fl as usize) << reg.slot_vars) | (term.slot as usize);
                                match term.gf64_word {
                                    None if term.frob == 0 => slot_id[dst] ^= coeff,
                                    None => frob_acc.push((dst, term.frob, coeff)),
                                    Some(w) => gf64_acc.push((dst, w, term.frob % 64, coeff)),
                                }
                            }
                            _ => {
                                for l in row.active_start..row.active_start + row.active_count {
                                    let coeff = eg * eq_r_lane[l];
                                    let dst_l = term.lane_ref.resolve(l);
                                    let dst = (dst_l << reg.slot_vars) | (term.slot as usize);
                                    match term.gf64_word {
                                        None if term.frob == 0 => slot_id[dst] ^= coeff,
                                        None => frob_acc.push((dst, term.frob, coeff)),
                                        Some(w) => gf64_acc.push((dst, w, term.frob % 64, coeff)),
                                    }
                                }
                            }
                        }
                    }
                }
            }

            for (dst, &coeff) in slot_id.iter().enumerate() {
                if coeff != BinExt::ZERO {
                    let off = dst << SLOT_BIT_VARS;
                    expand_binext_frob_weights(&mut w_tbl[off..off + BINEXT_BITS], 0, coeff);
                }
            }
            if !frob_acc.is_empty() {
                frob_acc.sort_unstable_by_key(|&(d, f, _)| (d, f));
                let mut idx = 0;
                while idx < frob_acc.len() {
                    let (dst, f, mut coeff) = frob_acc[idx];
                    idx += 1;
                    while idx < frob_acc.len() && frob_acc[idx].0 == dst && frob_acc[idx].1 == f {
                        coeff ^= frob_acc[idx].2;
                        idx += 1;
                    }
                    if coeff != BinExt::ZERO {
                        let off = dst << SLOT_BIT_VARS;
                        expand_binext_frob_weights(&mut w_tbl[off..off + BINEXT_BITS], f, coeff);
                    }
                }
            }
            if !gf64_acc.is_empty() {
                gf64_acc.sort_unstable_by_key(|&(d, w, f, _)| (d, w, f));
                let mut idx = 0;
                while idx < gf64_acc.len() {
                    let (dst, w, f, mut coeff) = gf64_acc[idx];
                    idx += 1;
                    while idx < gf64_acc.len()
                        && gf64_acc[idx].0 == dst
                        && gf64_acc[idx].1 == w
                        && gf64_acc[idx].2 == f
                    {
                        coeff ^= gf64_acc[idx].3;
                        idx += 1;
                    }
                    if coeff != BinExt::ZERO {
                        let off = (dst << SLOT_BIT_VARS) | ((w as usize) << BIT_VARS);
                        expand_gf64_frob_weights(&mut w_tbl[off..off + 64], f, coeff);
                    }
                }
            }

            // Canonical tail zeroing on bits `320..512` scaled by `g3` (skipping `packed_gf64_slots`).
            let eq_tb = eq_table(&tau_tail_bit);
            let eq_ts = eq_table(&tau_tail_slot);
            let eq_tl = eq_table(&tau_tail_lane);
            let (t_start, t_end) = reg.tail_lane_range();
            for l in t_start..t_end {
                let gl = g3 * eq_tl[l];
                for s in 0..n_slots {
                    if reg.is_packed_gf64_slot(s) {
                        continue;
                    }
                    let es = gl * eq_ts[s];
                    if es == BinExt::ZERO {
                        continue;
                    }
                    let off = ((l << reg.slot_vars) | s) << SLOT_BIT_VARS;
                    for b in BINEXT_BITS..(1usize << SLOT_BIT_VARS) {
                        w_tbl[off | b] ^= es * eq_tb[b];
                    }
                }
            }

            let seg_words = table.segment(reg.seg);
            let (inner, rho, seg_val) = prove_quad_bits(w_tbl, seg_words, LABEL_SBE_INNER, t);
            t.absorb_ext(LABEL_SBE_VAL, &[seg_val]);
            inners.push(inner);
            seg_vals.push(seg_val);
            claims.push((table.layout.lift(reg.seg, &rho), seg_val));
        }

        Ok((RowSimdBinExtProof { outer, finals, inners, seg_vals }, claims))
    }
}

impl CoVerifier for RowSimdBinExtCo {
    type Proof = RowSimdBinExtProof;
    type Error = StructuredError;

    fn verify(
        &self,
        layout: &Layout,
        proof: &RowSimdBinExtProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, StructuredError> {
        let (tau, alpha_pow) = self.bind(layout, t)?;
        let w_max = self.max_outer_vars();
        let k_reg = self.regions.len();
        if proof.finals.len() != k_reg || proof.inners.len() != k_reg || proof.seg_vals.len() != k_reg {
            return Err(StructuredError::ProofShape);
        }

        let (r_outer, f_outer) = verify_rounds(t, LABEL_SBE_OUTER, BinExt::ZERO, &proof.outer, w_max, 3)
            .ok_or(StructuredError::ProofShape)?;
        for fin in &proof.finals {
            t.absorb_ext(LABEL_SBE_FINALS, fin);
        }

        let eq_all = eq_eval(&tau, &r_outer);
        let mut expected_outer = BinExt::ZERO;
        for (m, reg) in self.regions.iter().enumerate() {
            let wm = reg.outer_vars();
            let mut chi = BinExt::ONE;
            for q in wm..w_max {
                chi *= BinExt::ONE ^ r_outer[q];
            }
            let [va, vb, vc] = proof.finals[m];
            expected_outer ^= alpha_pow[m] * eq_all * chi * ((va * vb) ^ vc);
        }
        if f_outer != expected_outer {
            return Err(StructuredError::OuterFinal);
        }

        let mut claims = Vec::with_capacity(k_reg);
        for (m, reg) in self.regions.iter().enumerate() {
            let gamma = t.challenge_ext();
            let tau_tail_bit = t.challenge_exts(SLOT_BIT_VARS);
            let tau_tail_slot = t.challenge_exts(reg.slot_vars);
            let tau_tail_lane = t.challenge_exts(reg.lane_vars);

            let rv = reg.row_vars();
            let r_i = &r_outer[..rv];
            let r_lane = &r_outer[rv..rv + reg.lane_vars];
            let const_sum = Self::eval_region_const_sum(reg, r_i, r_lane, gamma);
            let [va, vb, vc] = proof.finals[m];
            let g2 = gamma.square();
            let target = va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum;

            let (rho, f_inner) = verify_quad_inner(target, &proof.inners[m], reg.segment_vars(), LABEL_SBE_INNER, t)
                .ok_or(StructuredError::ProofShape)?;
            t.absorb_ext(LABEL_SBE_VAL, &[proof.seg_vals[m]]);

            let w_rho = Self::eval_region_weight(
                reg,
                r_i,
                r_lane,
                &tau_tail_bit,
                &tau_tail_slot,
                &tau_tail_lane,
                &rho,
                gamma,
            );
            if f_inner != w_rho * proof.seg_vals[m] {
                return Err(StructuredError::InnerFinal { region: m });
            }
            claims.push((layout.lift(reg.seg, &rho), proof.seg_vals[m]));
        }
        Ok(claims)
    }
}

// ------------------------------------------------------------------------------------------------
// 2. StructuredWordCo: Row-Major Multi-Region Structured 64-Bit Word Coprocessor
// ------------------------------------------------------------------------------------------------

pub const LABEL_SW_BIND: &[u8] = b"dsig-recursion/struct-word/v1";
pub const LABEL_SW_OUTER: &[u8] = b"dsig-recursion/struct-word/outer";
pub const LABEL_SW_FINALS: &[u8] = b"dsig-recursion/struct-word/finals";
pub const LABEL_SW_INNER: &[u8] = b"dsig-recursion/struct-word/inner";
pub const LABEL_SW_VAL: &[u8] = b"dsig-recursion/struct-word/val";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct StructWordTerm {
    pub word_idx: u32,
    pub op: ShiftOp,
    pub lane_ref: LaneRef,
}

impl StructWordTerm {
    pub const fn same(word_idx: u32, op: ShiftOp) -> Self {
        Self { word_idx, op, lane_ref: LaneRef::Same }
    }
    pub const fn shifted(word_idx: u32, op: ShiftOp, delta: i32) -> Self {
        Self { word_idx, op, lane_ref: LaneRef::Shift(delta) }
    }
    pub const fn child(word_idx: u32, op: ShiftOp, off: i32) -> Self {
        Self { word_idx, op, lane_ref: LaneRef::Child(off) }
    }
    pub const fn fixed(word_idx: u32, op: ShiftOp, fl: u32) -> Self {
        Self { word_idx, op, lane_ref: LaneRef::Fixed(fl) }
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StructWordLin {
    pub terms: Vec<StructWordTerm>,
    pub constant: u64,
}

impl StructWordLin {
    pub fn zero() -> Self {
        Self { terms: Vec::new(), constant: 0 }
    }
    pub fn from_const(c: u64) -> Self {
        Self { terms: Vec::new(), constant: c }
    }
    pub fn same(w: u32) -> Self {
        Self { terms: vec![StructWordTerm::same(w, ShiftOp::Id)], constant: 0 }
    }
    pub fn with_term(mut self, t: StructWordTerm) -> Self {
        self.terms.push(t);
        self
    }
    pub fn with_const(mut self, c: u64) -> Self {
        self.constant ^= c;
        self
    }
    pub fn xor_with(&self, other: &Self) -> Self {
        let mut terms = Vec::with_capacity(self.terms.len() + other.terms.len());
        terms.extend_from_slice(&self.terms);
        terms.extend_from_slice(&other.terms);
        let mut out = Self { terms, constant: self.constant ^ other.constant };
        out.canonicalize();
        out
    }
    pub fn canonicalize(&mut self) {
        self.terms.sort_unstable();
        let mut compact = Vec::with_capacity(self.terms.len());
        let mut i = 0;
        while i < self.terms.len() {
            if i + 1 < self.terms.len() && self.terms[i] == self.terms[i + 1] {
                i += 2;
            } else {
                compact.push(self.terms[i]);
                i += 1;
            }
        }
        self.terms = compact;
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructWordRow {
    pub active_start: usize,
    pub active_count: usize,
    pub a: StructWordLin,
    pub b: StructWordLin,
    /// Optional cross-segment single-word `B` operand XORed with `b.constant` (used by Merkle muxes).
    pub b_cross: Option<CrossSegMask>,
    pub c: StructWordLin,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructWordRegion {
    pub seg: SegId,
    pub lane_vars: usize,
    pub word_vars: usize,
    /// Minimum `row_vars` ceiling (fixes outer sumcheck round count independently of final row count).
    pub min_row_vars: usize,
    pub rows: Vec<StructWordRow>,
}

impl StructWordRegion {
    pub fn new(seg: SegId, lane_vars: usize, word_vars: usize) -> Self {
        Self { seg, lane_vars, word_vars, min_row_vars: 0, rows: Vec::new() }
    }

    pub fn num_lanes(&self) -> usize {
        1usize << self.lane_vars
    }

    pub fn words_per_lane(&self) -> usize {
        1usize << self.word_vars
    }

    pub fn row_vars(&self) -> usize {
        (self.rows.len().max(1).next_power_of_two().trailing_zeros() as usize).max(self.min_row_vars)
    }

    pub fn segment_vars(&self) -> usize {
        BIT_VARS + self.word_vars + self.lane_vars
    }

    pub fn outer_vars(&self) -> usize {
        BIT_VARS + self.row_vars() + self.lane_vars
    }

    pub fn push_and(
        &mut self,
        active_start: usize,
        active_count: usize,
        mut a: StructWordLin,
        mut b: StructWordLin,
        mut c: StructWordLin,
    ) {
        a.canonicalize();
        b.canonicalize();
        c.canonicalize();
        self.rows.push(StructWordRow { active_start, active_count, a, b, b_cross: None, c });
    }

    pub fn push_cross_and(
        &mut self,
        active_start: usize,
        active_count: usize,
        mut a: StructWordLin,
        b_cross: CrossSegMask,
        b_const: u64,
        mut c: StructWordLin,
    ) {
        a.canonicalize();
        c.canonicalize();
        self.rows.push(StructWordRow {
            active_start,
            active_count,
            a,
            b: StructWordLin::from_const(b_const),
            b_cross: Some(b_cross),
            c,
        });
    }

    pub fn push_xor(&mut self, active_start: usize, active_count: usize, c: StructWordLin) {
        self.push_and(active_start, active_count, StructWordLin::zero(), StructWordLin::zero(), c);
    }

    pub(crate) fn eval_lin(lin: &StructWordLin, seg_words: &[u64], word_vars: usize, lane: usize) -> u64 {
        let mut acc = lin.constant;
        for &t in &lin.terms {
            let l = t.lane_ref.resolve(lane);
            acc ^= t.op.apply(seg_words[(l << word_vars) | (t.word_idx as usize)]);
        }
        acc
    }

    pub fn check_witness_table(&self, table: &Bits<'_>) -> Result<(), (usize, usize)> {
        let seg_words = table.segment(self.seg);
        if seg_words.len() < (1usize << (self.word_vars + self.lane_vars)) {
            return Err((0, 0));
        }
        for (ri, row) in self.rows.iter().enumerate() {
            for l in row.active_start..row.active_start + row.active_count {
                let va = Self::eval_lin(&row.a, seg_words, self.word_vars, l);
                let mut vb = Self::eval_lin(&row.b, seg_words, self.word_vars, l);
                if let Some(bc) = row.b_cross {
                    let b_sw = table.segment(bc.seg);
                    let bl = bc.lane_base + (l - row.active_start);
                    vb ^= bc.op.apply(b_sw[(bl << bc.word_vars) | (bc.word_idx as usize)]);
                }
                let vc = Self::eval_lin(&row.c, seg_words, self.word_vars, l);
                if (va & vb) ^ vc != 0 {
                    return Err((l, ri));
                }
            }
        }
        Ok(())
    }

    pub fn check_witness(&self, seg_words: &[u64]) -> Result<(), (usize, usize)> {
        if seg_words.len() < (1usize << (self.word_vars + self.lane_vars)) {
            return Err((0, 0));
        }
        for (ri, row) in self.rows.iter().enumerate() {
            if row.b_cross.is_some() {
                continue;
            }
            for l in row.active_start..row.active_start + row.active_count {
                let va = Self::eval_lin(&row.a, seg_words, self.word_vars, l);
                let vb = Self::eval_lin(&row.b, seg_words, self.word_vars, l);
                let vc = Self::eval_lin(&row.c, seg_words, self.word_vars, l);
                if (va & vb) ^ vc != 0 {
                    return Err((l, ri));
                }
            }
        }
        Ok(())
    }

    pub(crate) fn validate(&self, layout: &Layout) -> Result<(), StructuredError> {
        if layout.segments().get(self.seg.0).is_none_or(|s| s.vars != self.segment_vars()) {
            return Err(StructuredError::Segment);
        }
        let n_lanes = self.num_lanes();
        let n_words = self.words_per_lane();
        for row in &self.rows {
            if row.active_start.checked_add(row.active_count).is_none_or(|e| e > n_lanes) {
                return Err(StructuredError::Segment);
            }
            if let Some(bc) = row.b_cross {
                let bc_vars = BIT_VARS + bc.word_vars + bc.lane_vars;
                if layout.segments().get(bc.seg.0).is_none_or(|s| s.vars != bc_vars)
                    || (bc.word_idx as usize) >= (1usize << bc.word_vars)
                    || bc.lane_base.checked_add(row.active_count).is_none_or(|e| e > (1usize << bc.lane_vars))
                {
                    return Err(StructuredError::Segment);
                }
            }
            for lin in [&row.a, &row.b, &row.c] {
                for &t in &lin.terms {
                    if (t.word_idx as usize) >= n_words {
                        return Err(StructuredError::Segment);
                    }
                    if row.active_count > 0 {
                        for l in [row.active_start, row.active_start + row.active_count - 1] {
                            match t.lane_ref {
                                LaneRef::Same => {}
                                LaneRef::Shift(d) => {
                                    let v = l as isize + d as isize;
                                    if v < 0 || (v as usize) >= n_lanes {
                                        return Err(StructuredError::Segment);
                                    }
                                }
                                LaneRef::Child(off) => {
                                    let v = (l << 1) as isize + off as isize;
                                    if v < 0 || (v as usize) >= n_lanes {
                                        return Err(StructuredError::Segment);
                                    }
                                }
                                LaneRef::Stride4(off) => {
                                    let v = (l << 2) as isize + off as isize;
                                    if v < 0 || (v as usize) >= n_lanes {
                                        return Err(StructuredError::Segment);
                                    }
                                }
                                LaneRef::Fixed(fl) => {
                                    if (fl as usize) >= n_lanes {
                                        return Err(StructuredError::Segment);
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(())
    }

    pub(crate) fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        for x in [self.seg.0, self.lane_vars, self.word_vars, self.min_row_vars, self.rows.len()] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        for row in &self.rows {
            out.extend_from_slice(&(row.active_start as u64).to_le_bytes());
            out.extend_from_slice(&(row.active_count as u64).to_le_bytes());
            match row.b_cross {
                None => out.push(0),
                Some(bc) => {
                    out.push(1);
                    for x in [bc.seg.0, bc.lane_vars, bc.word_vars, bc.word_idx as usize, bc.lane_base] {
                        out.extend_from_slice(&(x as u64).to_le_bytes());
                    }
                    out.extend_from_slice(&bc.op.pack().to_le_bytes());
                }
            }
            for lin in [&row.a, &row.b, &row.c] {
                out.extend_from_slice(&lin.constant.to_le_bytes());
                out.extend_from_slice(&(lin.terms.len() as u64).to_le_bytes());
                for &t in &lin.terms {
                    out.extend_from_slice(&t.word_idx.to_le_bytes());
                    out.extend_from_slice(&t.op.pack().to_le_bytes());
                    t.lane_ref.append_bytes(out);
                }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructuredWordProof {
    pub outer: Vec<Vec<BinExt>>,
    pub finals: Vec<[BinExt; 3]>,
    pub inners: Vec<Vec<[BinExt; 2]>>,
    pub seg_vals: Vec<BinExt>,
}

impl StructuredWordProof {
    pub fn byte_len(&self) -> usize {
        let outer_e: usize = self.outer.iter().map(Vec::len).sum();
        let inner_r: usize = self.inners.iter().map(Vec::len).sum();
        BIN_EXT_BYTES * (outer_e + 4 * self.finals.len() + 2 * inner_r)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.rounds(&self.outer);
        w.count(self.finals.len());
        for fin in &self.finals {
            w.exts(fin);
        }
        for inner in &self.inners {
            write_quad_rounds(&mut w, inner);
        }
        w.exts(&self.seg_vals);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let outer = r.rounds()?;
        let k = r.count()?;
        if k == 0 || k > 64 {
            return None;
        }
        let flat = r.exts(k.checked_mul(3)?)?;
        let finals: Vec<[BinExt; 3]> = flat.chunks_exact(3).map(|c| [c[0], c[1], c[2]]).collect();
        let mut inners = Vec::with_capacity(k);
        for _ in 0..k {
            inners.push(read_quad_rounds(&mut r)?);
        }
        let seg_vals = r.exts(k)?;
        r.finish()?;
        Some(Self { outer, finals, inners, seg_vals })
    }
}

pub(crate) fn shift_bilinear(op: ShiftOp, eq_r_j: &[BinExt], eq_rho_j: &[BinExt]) -> BinExt {
    let mut acc = BinExt::ZERO;
    for dst in 0..64 {
        if let Some(src) = op.src_bit(dst) {
            acc ^= eq_r_j[dst] * eq_rho_j[src];
        }
    }
    acc
}

pub(crate) fn const_bit_sum(c: u64, eq_r_j: &[BinExt]) -> BinExt {
    let mut x = c;
    let mut acc = BinExt::ZERO;
    while x != 0 {
        let j = x.trailing_zeros() as usize;
        acc ^= eq_r_j[j];
        x &= x - 1;
    }
    acc
}

#[derive(Clone, Debug)]
pub struct StructuredWordCo {
    pub regions: Vec<StructWordRegion>,
    digest: [u8; 32],
}

impl StructuredWordCo {
    pub fn new(layout: &Layout, regions: Vec<StructWordRegion>) -> Result<Self, StructuredError> {
        if regions.is_empty() {
            return Err(StructuredError::Segment);
        }
        let mut buf = b"dsig-recursion/struct-word-sys/v1".to_vec();
        buf.extend_from_slice(&(regions.len() as u64).to_le_bytes());
        for reg in &regions {
            reg.validate(layout)?;
            reg.append_digest_bytes(&mut buf);
        }
        let mut digest = [0u8; 32];
        dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
        Ok(Self { regions, digest })
    }

    pub fn digest(&self) -> [u8; 32] {
        self.digest
    }

    pub fn max_outer_vars(&self) -> usize {
        self.regions.iter().map(StructWordRegion::outer_vars).max().unwrap_or(BIT_VARS)
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), StructuredError> {
        for reg in &self.regions {
            reg.validate(layout)?;
        }
        t.absorb_digest32(LABEL_SW_BIND, &self.digest);
        let w_max = self.max_outer_vars();
        let tau = t.challenge_exts(w_max);
        let alpha = t.challenge_ext();
        let mut alpha_pow = Vec::with_capacity(self.regions.len());
        let mut cur = BinExt::ONE;
        for _ in 0..self.regions.len() {
            alpha_pow.push(cur);
            cur *= alpha;
        }
        Ok((tau, alpha_pow))
    }

    pub fn eval_region_const_sum(
        reg: &StructWordRegion,
        eq_r_j: &[BinExt],
        r_i: &[BinExt],
        r_lane: &[BinExt],
        gamma: BinExt,
    ) -> BinExt {
        let g2 = gamma.square();
        let eq_r_i = eq_prefix(r_i, reg.rows.len());
        let mut ranges = RangeSums::new(r_lane);
        let mut acc = BinExt::ZERO;
        for (i, row) in reg.rows.iter().enumerate() {
            if row.active_count == 0 {
                continue;
            }
            let (ca, cb, cc) = (row.a.constant, row.b.constant, row.c.constant);
            if (ca | cb | cc) == 0 {
                continue;
            }
            let row_const = const_bit_sum(ca, eq_r_j) ^ (gamma * const_bit_sum(cb, eq_r_j)) ^ (g2 * const_bit_sum(cc, eq_r_j));
            if row_const != BinExt::ZERO {
                let lsum = ranges.get(row.active_start, row.active_count);
                acc ^= (eq_r_i[i] * lsum) * row_const;
            }
        }
        acc
    }

    pub fn eval_region_weight(
        reg: &StructWordRegion,
        eq_r_j: &[BinExt],
        r_i: &[BinExt],
        r_lane: &[BinExt],
        rho: &[BinExt],
        gamma: BinExt,
    ) -> BinExt {
        let g2 = gamma.square();
        let rho_j = &rho[..BIT_VARS];
        let rho_w = &rho[BIT_VARS..BIT_VARS + reg.word_vars];
        let rho_lane = &rho[BIT_VARS + reg.word_vars..];

        let eq_r_i = eq_prefix(r_i, reg.rows.len());
        let eq_rho_j = eq_table(rho_j);
        let reads = reg.rows.iter().map(|row| row.a.terms.len() + row.b.terms.len() + row.c.terms.len()).sum();
        let eq_rho_w = EqReads::new(rho_w, reads);
        let get_eq_rho_w = |w: usize| -> BinExt { eq_rho_w.get(w) };
        let mut lanes = LaneWeights::new(r_lane, rho_lane);

        let mut op_cache: Vec<(u32, BinExt)> = Vec::new();
        let mut get_sb = |op: ShiftOp| -> BinExt {
            let key = op.pack();
            for &(k, v) in &op_cache {
                if k == key {
                    return v;
                }
            }
            let v = shift_bilinear(op, eq_r_j, &eq_rho_j);
            op_cache.push((key, v));
            v
        };

        let mut acc = BinExt::ZERO;
        for (i, row) in reg.rows.iter().enumerate() {
            if row.active_count == 0 {
                continue;
            }
            let ei = eq_r_i[i];
            let coeffs = [ei, ei * gamma, ei * g2];
            for (side, lin) in [&row.a, &row.b, &row.c].iter().enumerate() {
                let c = coeffs[side];
                for &term in &lin.terms {
                    let lw = lanes.get(term.lane_ref, row.active_start, row.active_count);
                    acc ^= c * lw * get_eq_rho_w(term.word_idx as usize) * get_sb(term.op);
                }
            }
        }
        acc
    }
}

impl CoProver for StructuredWordCo {
    type Proof = StructuredWordProof;
    type Error = StructuredError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(StructuredWordProof, Vec<Claim>), StructuredError> {
        let (tau, alpha_pow) = self.bind(table.layout, t)?;
        let w_max = self.max_outer_vars();
        let k_reg = self.regions.len();

        let mut suf_tau0 = vec![BinExt::ONE; w_max + 1];
        for q in (0..w_max).rev() {
            suf_tau0[q] = suf_tau0[q + 1] * (BinExt::ONE ^ tau[q]);
        }
        let e_tbl0 = eq_table(&tau);

        // Bit-packed round 0 across all active regions.
        let mut packed: Vec<(usize, Vec<u64>, Vec<u64>, Vec<u64>)> = Vec::with_capacity(k_reg);
        for reg in &self.regions {
            let rv = reg.row_vars();
            let lv = reg.lane_vars;
            let wm = BIT_VARS + rv + lv;
            let n_words = 1usize << (rv + lv);
            let seg_words = table.segment(reg.seg);
            let mut aw = vec![0u64; n_words];
            let mut bw = vec![0u64; n_words];
            let mut cw = vec![0u64; n_words];
            for (i, row) in reg.rows.iter().enumerate() {
                for l in row.active_start..row.active_start + row.active_count {
                    let idx = (l << rv) | i;
                    aw[idx] = StructWordRegion::eval_lin(&row.a, seg_words, reg.word_vars, l);
                    bw[idx] = StructWordRegion::eval_lin(&row.b, seg_words, reg.word_vars, l);
                    cw[idx] = StructWordRegion::eval_lin(&row.c, seg_words, reg.word_vars, l);
                }
            }
            packed.push((wm, aw, bw, cw));
        }

        let x2 = BinExt::domain_node(2);
        let x3 = BinExt::domain_node(3);
        let lin_bit = |b0: usize, b1: usize, x: BinExt| -> BinExt {
            match (b0, b1) {
                (0, 0) => BinExt::ZERO,
                (1, 1) => BinExt::ONE,
                (0, 1) => x,
                _ => BinExt::ONE ^ x,
            }
        };
        let mut lut2 = [BinExt::ZERO; 64];
        let mut lut3 = [BinExt::ZERO; 64];
        for mask in 0..64usize {
            let (a0, a1) = (mask & 1, (mask >> 1) & 1);
            let (b0, b1) = ((mask >> 2) & 1, (mask >> 3) & 1);
            let (c0, c1) = ((mask >> 4) & 1, (mask >> 5) & 1);
            lut2[mask] = (lin_bit(a0, a1, x2) * lin_bit(b0, b1, x2)) ^ lin_bit(c0, c1, x2);
            lut3[mask] = (lin_bit(a0, a1, x3) * lin_bit(b0, b1, x3)) ^ lin_bit(c0, c1, x3);
        }

        let (mut s0, mut s1, mut s2, mut s3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
        for (m, (_, aw, bw, cw)) in packed.iter().enumerate() {
            let (mut m0, mut m1, mut m2, mut m3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
            for w_idx in 0..aw.len() {
                let (a, b, c) = (aw[w_idx], bw[w_idx], cw[w_idx]);
                if (a | b | c) == 0 {
                    continue;
                }
                let base_pair = w_idx << 5;
                for p in 0..32usize {
                    let sh = p << 1;
                    let ap = ((a >> sh) & 3) as usize;
                    let bp = ((b >> sh) & 3) as usize;
                    let cp = ((c >> sh) & 3) as usize;
                    let idx = ap | (bp << 2) | (cp << 4);
                    if idx == 0 {
                        continue;
                    }
                    let k = base_pair | p;
                    let (e0, e1) = (e_tbl0[2 * k], e_tbl0[2 * k + 1]);
                    if ((ap & bp ^ cp) & 1) != 0 {
                        m0 ^= e0;
                    }
                    if ((ap & bp ^ cp) & 2) != 0 {
                        m1 ^= e1;
                    }
                    let de = e0 ^ e1;
                    m2 ^= (e0 ^ (x2 * de)) * lut2[idx];
                    m3 ^= (e0 ^ (x3 * de)) * lut3[idx];
                }
            }
            let am = alpha_pow[m];
            s0 ^= am * m0;
            s1 ^= am * m1;
            s2 ^= am * m2;
            s3 ^= am * m3;
        }

        let mut outer = Vec::with_capacity(w_max);
        let mut r_outer = Vec::with_capacity(w_max);
        let msg0 = encode_round_evals(&[s0, s1, s2, s3]);
        t.absorb_ext(LABEL_SW_OUTER, &msg0);
        let r0 = t.challenge_ext();
        outer.push(msg0);
        r_outer.push(r0);

        let fold_pair = [BinExt::ZERO, BinExt::ONE ^ r0, r0, BinExt::ONE];
        let mut e_tbl = fold(&e_tbl0, r0);
        drop(e_tbl0);

        let mut active: Vec<(usize, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>)> = Vec::with_capacity(k_reg);
        for (wm, aw, bw, cw) in packed {
            let half = 1usize << (wm - 1);
            let mut a = vec![BinExt::ZERO; half];
            let mut b = vec![BinExt::ZERO; half];
            let mut c = vec![BinExt::ZERO; half];
            for w_idx in 0..aw.len() {
                let (av, bv, cv) = (aw[w_idx], bw[w_idx], cw[w_idx]);
                if (av | bv | cv) == 0 {
                    continue;
                }
                let base = w_idx << 5;
                for p in 0..32usize {
                    let sh = p << 1;
                    a[base | p] = fold_pair[((av >> sh) & 3) as usize];
                    b[base | p] = fold_pair[((bv >> sh) & 3) as usize];
                    c[base | p] = fold_pair[((cv >> sh) & 3) as usize];
                }
            }
            active.push((wm, a, b, c));
        }

        let mut finals = vec![[BinExt::ZERO; 3]; k_reg];
        let mut eq_pref = BinExt::ONE ^ tau[0] ^ r0;
        let mut finished_pref = BinExt::ZERO;

        for round_idx in 1..w_max {
            let (mut rs0, mut rs1, mut rs2, mut rs3) = if finished_pref == BinExt::ZERO {
                (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO)
            } else {
                let scale = finished_pref * suf_tau0[round_idx + 1];
                let one_plus_tau = BinExt::ONE ^ tau[round_idx];
                (
                    scale * one_plus_tau,
                    BinExt::ZERO,
                    scale * (one_plus_tau ^ x2) * (BinExt::ONE ^ x2),
                    scale * (one_plus_tau ^ x3) * (BinExt::ONE ^ x3),
                )
            };

            for (m, (_, a, b, c)) in active.iter().enumerate() {
                if a.is_empty() {
                    continue;
                }
                let half = a.len() / 2;
                let (mut m0, mut m1, mut m2, mut m3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                for k in 0..half {
                    let (e0, e1) = (e_tbl[2 * k], e_tbl[2 * k + 1]);
                    let (a0, a1) = (a[2 * k], a[2 * k + 1]);
                    let (b0, b1) = (b[2 * k], b[2 * k + 1]);
                    let (c0, c1) = (c[2 * k], c[2 * k + 1]);
                    m0 ^= e0 * ((a0 * b0) ^ c0);
                    m1 ^= e1 * ((a1 * b1) ^ c1);
                    let (de, da, db, dc) = (e0 ^ e1, a0 ^ a1, b0 ^ b1, c0 ^ c1);
                    m2 ^= (e0 ^ (x2 * de)) * (((a0 ^ (x2 * da)) * (b0 ^ (x2 * db))) ^ (c0 ^ (x2 * dc)));
                    m3 ^= (e0 ^ (x3 * de)) * (((a0 ^ (x3 * da)) * (b0 ^ (x3 * db))) ^ (c0 ^ (x3 * dc)));
                }
                let am = alpha_pow[m];
                rs0 ^= am * m0;
                rs1 ^= am * m1;
                rs2 ^= am * m2;
                rs3 ^= am * m3;
            }

            let msg = encode_round_evals(&[rs0, rs1, rs2, rs3]);
            t.absorb_ext(LABEL_SW_OUTER, &msg);
            let r = t.challenge_ext();
            outer.push(msg);
            r_outer.push(r);

            let eq_step = BinExt::ONE ^ tau[round_idx] ^ r;
            finished_pref *= eq_step * (BinExt::ONE ^ r);
            eq_pref *= eq_step;
            e_tbl = fold(&e_tbl, r);

            for (m, (wm, a, b, c)) in active.iter_mut().enumerate() {
                if a.is_empty() {
                    continue;
                }
                *a = fold(a, r);
                *b = fold(b, r);
                *c = fold(c, r);
                if *wm == round_idx + 1 {
                    let (va, vb, vc) = (a[0], b[0], c[0]);
                    finals[m] = [va, vb, vc];
                    finished_pref ^= alpha_pow[m] * eq_pref * ((va * vb) ^ vc);
                    a.clear();
                    b.clear();
                    c.clear();
                }
            }
        }

        for fin in &finals {
            t.absorb_ext(LABEL_SW_FINALS, fin);
        }

        let eq_r_j = eq_table(&r_outer[..BIT_VARS]);
        let mut inners = Vec::with_capacity(k_reg);
        let mut seg_vals = Vec::with_capacity(k_reg);
        let mut claims = Vec::with_capacity(k_reg);

        for reg in &self.regions {
            let gamma = t.challenge_ext();
            let g2 = gamma.square();
            let rv = reg.row_vars();
            let eq_r_i = eq_prefix(&r_outer[BIT_VARS..BIT_VARS + rv], reg.rows.len());
            let r_lane = &r_outer[BIT_VARS + rv..BIT_VARS + rv + reg.lane_vars];
            let eq_r_lane = eq_table(r_lane);

            let mut w_tbl = vec![BinExt::ZERO; 1usize << reg.segment_vars()];
            let mut ranges = RangeSums::new(r_lane);
            for (i, row) in reg.rows.iter().enumerate() {
                let ei = eq_r_i[i];
                if ei == BinExt::ZERO || row.active_count == 0 {
                    continue;
                }
                let side_g = [BinExt::ONE, gamma, g2];
                for (side, lin) in [&row.a, &row.b, &row.c].iter().enumerate() {
                    if lin.terms.is_empty() {
                        continue;
                    }
                    let eg = ei * side_g[side];
                    for &term in &lin.terms {
                        match term.lane_ref {
                            LaneRef::Fixed(fl) => {
                                let coeff = eg * ranges.get(row.active_start, row.active_count);
                                let base = (((fl as usize) << reg.word_vars) | (term.word_idx as usize)) << BIT_VARS;
                                for dst_bit in 0..64 {
                                    if let Some(src_bit) = term.op.src_bit(dst_bit) {
                                        w_tbl[base | src_bit] ^= coeff * eq_r_j[dst_bit];
                                    }
                                }
                            }
                            _ => {
                                for l in row.active_start..row.active_start + row.active_count {
                                    let coeff = eg * eq_r_lane[l];
                                    let dst_l = term.lane_ref.resolve(l);
                                    let base = ((dst_l << reg.word_vars) | (term.word_idx as usize)) << BIT_VARS;
                                    for dst_bit in 0..64 {
                                        if let Some(src_bit) = term.op.src_bit(dst_bit) {
                                            w_tbl[base | src_bit] ^= coeff * eq_r_j[dst_bit];
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            let seg_words = table.segment(reg.seg);
            let (inner, rho, seg_val) = prove_quad_bits(w_tbl, seg_words, LABEL_SW_INNER, t);
            t.absorb_ext(LABEL_SW_VAL, &[seg_val]);
            inners.push(inner);
            seg_vals.push(seg_val);
            claims.push((table.layout.lift(reg.seg, &rho), seg_val));
        }

        Ok((StructuredWordProof { outer, finals, inners, seg_vals }, claims))
    }
}

impl CoVerifier for StructuredWordCo {
    type Proof = StructuredWordProof;
    type Error = StructuredError;

    fn verify(
        &self,
        layout: &Layout,
        proof: &StructuredWordProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, StructuredError> {
        let (tau, alpha_pow) = self.bind(layout, t)?;
        let w_max = self.max_outer_vars();
        let k_reg = self.regions.len();
        if proof.finals.len() != k_reg || proof.inners.len() != k_reg || proof.seg_vals.len() != k_reg {
            return Err(StructuredError::ProofShape);
        }

        let (r_outer, f_outer) = verify_rounds(t, LABEL_SW_OUTER, BinExt::ZERO, &proof.outer, w_max, 3)
            .ok_or(StructuredError::ProofShape)?;
        for fin in &proof.finals {
            t.absorb_ext(LABEL_SW_FINALS, fin);
        }

        let eq_all = eq_eval(&tau, &r_outer);
        let mut expected_outer = BinExt::ZERO;
        for (m, reg) in self.regions.iter().enumerate() {
            let wm = reg.outer_vars();
            let mut chi = BinExt::ONE;
            for q in wm..w_max {
                chi *= BinExt::ONE ^ r_outer[q];
            }
            let [va, vb, vc] = proof.finals[m];
            expected_outer ^= alpha_pow[m] * eq_all * chi * ((va * vb) ^ vc);
        }
        if f_outer != expected_outer {
            return Err(StructuredError::OuterFinal);
        }

        let eq_r_j = eq_table(&r_outer[..BIT_VARS]);
        let mut claims = Vec::with_capacity(k_reg);
        for (m, reg) in self.regions.iter().enumerate() {
            let gamma = t.challenge_ext();
            let rv = reg.row_vars();
            let r_i = &r_outer[BIT_VARS..BIT_VARS + rv];
            let r_lane = &r_outer[BIT_VARS + rv..BIT_VARS + rv + reg.lane_vars];

            let const_sum = Self::eval_region_const_sum(reg, &eq_r_j, r_i, r_lane, gamma);
            let [va, vb, vc] = proof.finals[m];
            let g2 = gamma.square();
            let target = va ^ (gamma * vb) ^ (g2 * vc) ^ const_sum;

            let (rho, f_inner) = verify_quad_inner(target, &proof.inners[m], reg.segment_vars(), LABEL_SW_INNER, t)
                .ok_or(StructuredError::ProofShape)?;
            t.absorb_ext(LABEL_SW_VAL, &[proof.seg_vals[m]]);

            let w_rho = Self::eval_region_weight(reg, &eq_r_j, r_i, r_lane, &rho, gamma);
            if f_inner != w_rho * proof.seg_vals[m] {
                return Err(StructuredError::InnerFinal { region: m });
            }
            claims.push((layout.lift(reg.seg, &rho), proof.seg_vals[m]));
        }
        Ok(claims)
    }
}

// ------------------------------------------------------------------------------------------------
// 3. StructuredLinkCo: Rank-1 Shifted Cross-Segment Word-Equality & Constant-Pinning Coprocessor
// ------------------------------------------------------------------------------------------------

pub const LABEL_SL_BIND: &[u8] = b"dsig-recursion/struct-link/v1";
pub const LABEL_SL_ROUND: &[u8] = b"dsig-recursion/struct-link/round";
pub const LABEL_SL_VAL: &[u8] = b"dsig-recursion/struct-link/val";

/// One structured cross-segment word-equality rule:
/// for every `l in 0..count` and every `(sw, dw)` in `word_pairs`:
///   `seg[src_seg][src_word_base + (l << src_stride_log) + sw] == seg[dst_seg][dst_word_base + (l << dst_stride_log) + dw]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkRangeRule {
    pub src_seg: SegId,
    pub src_word_base: usize,
    pub src_stride_log: usize,
    pub dst_seg: SegId,
    pub dst_word_base: usize,
    pub dst_stride_log: usize,
    pub count: usize,
    pub word_pairs: Vec<(usize, usize)>,
}

/// One structured cross-segment 3-way word XOR rule:
/// for every `l in 0..count` and every `(aw, bw, cw)` in `word_triples`:
///   `seg[a_seg][a_base + (l << a_stride_log) + aw] ^ seg[b_seg][b_base + (l << b_stride_log) + bw] == seg[c_seg][c_base + (l << c_stride_log) + cw]`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkTripleRule {
    pub a_seg: SegId,
    pub a_word_base: usize,
    pub a_stride_log: usize,
    pub b_seg: SegId,
    pub b_word_base: usize,
    pub b_stride_log: usize,
    pub c_seg: SegId,
    pub c_word_base: usize,
    pub c_stride_log: usize,
    pub count: usize,
    pub word_triples: Vec<(usize, usize, usize)>,
}

/// Evaluate `sum_{l = 0..count-1} eq(tau_l, l) * eq(rho_hi, base_global + (l << stride_log))` in `O(word_vars)`.
pub(crate) fn eval_strided_word_sum(
    tau_l: &[BinExt],
    rho_hi: &[BinExt],
    base_global: usize,
    stride_log: usize,
    count: usize,
) -> BinExt {
    if count == 0 {
        return BinExt::ZERO;
    }
    let low_mask = (1usize << stride_log) - 1;
    let low_eq = eq_at_index(&rho_hi[..stride_log], base_global & low_mask);
    low_eq * strided_block_sum(tau_l, &rho_hi[stride_log..], base_global >> stride_log, count)
}

/// `sum_{l = 0..count-1} eq(tau_l, l) * eq(hi_rho, base_hi + l)`, the shorter point extended by zeros.
fn strided_block_sum(tau_l: &[BinExt], hi_rho: &[BinExt], base_hi: usize, count: usize) -> BinExt {
    let l_len = tau_l.len();
    let hi_len = hi_rho.len();
    if l_len == hi_len {
        eq_shifted_range(tau_l, hi_rho, 0, base_hi, count)
    } else if l_len < hi_len {
        let mut ext_tau = Vec::with_capacity(hi_len);
        ext_tau.extend_from_slice(tau_l);
        ext_tau.resize(hi_len, BinExt::ZERO);
        eq_shifted_range(&ext_tau, hi_rho, 0, base_hi, count)
    } else {
        let mut ext_rho = Vec::with_capacity(l_len);
        ext_rho.extend_from_slice(hi_rho);
        ext_rho.resize(l_len, BinExt::ZERO);
        eq_shifted_range(tau_l, &ext_rho, 0, base_hi, count)
    }
}

/// [`eval_strided_word_sum`] for the word lists of link rules at one point. The words one side
/// of a rule reads mostly lie in one stride block, where their sums differ only by the low
/// equality factor: each side keeps its last block's sum, and the low factors of a stride come
/// from one table.
pub(crate) struct StridedSums<'a> {
    tau_l: &'a [BinExt],
    rho_hi: &'a [BinExt],
    low: Vec<Option<Vec<BinExt>>>,
    last: [Option<((usize, usize, usize), BinExt)>; 3],
}

impl<'a> StridedSums<'a> {
    /// Stride tables above this many variables are not built.
    const TABLE_VARS: usize = 12;

    pub(crate) fn new(tau_l: &'a [BinExt], rho_hi: &'a [BinExt]) -> Self {
        Self { tau_l, rho_hi, low: vec![None; Self::TABLE_VARS + 1], last: [None; 3] }
    }

    /// The sum of `side` (a rule's source, destination or third operand) at `base_global`.
    pub(crate) fn get(&mut self, side: usize, base_global: usize, stride_log: usize, count: usize) -> BinExt {
        if count == 0 {
            return BinExt::ZERO;
        }
        if stride_log > Self::TABLE_VARS {
            return eval_strided_word_sum(self.tau_l, self.rho_hi, base_global, stride_log, count);
        }
        let key = (stride_log, base_global >> stride_log, count);
        let block = match self.last[side] {
            Some((k, v)) if k == key => v,
            _ => {
                let v = strided_block_sum(self.tau_l, &self.rho_hi[stride_log..], key.1, count);
                self.last[side] = Some((key, v));
                v
            }
        };
        let rho_hi = self.rho_hi;
        let low = self.low[stride_log].get_or_insert_with(|| eq_table(&rho_hi[..stride_log]));
        low[base_global & ((1usize << stride_log) - 1)] * block
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructuredLinkProof {
    pub rounds: Vec<[BinExt; 2]>,
    pub value: BinExt,
}

impl StructuredLinkProof {
    pub fn byte_len(&self) -> usize {
        BIN_EXT_BYTES * (2 * self.rounds.len() + 1)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        write_quad_rounds(&mut w, &self.rounds);
        w.ext(self.value);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let rounds = read_quad_rounds(&mut r)?;
        let value = r.ext()?;
        r.finish()?;
        Some(Self { rounds, value })
    }
}

/// Rank-1 collapsed cross-segment word-equality and public-word-pinning coprocessor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StructuredLinkCo {
    pub ranges: Vec<LinkRangeRule>,
    /// Publicly pinned global 64-bit table words `(global_word_idx, expected_u64)`.
    pub fixed_words: Vec<(usize, u64)>,
}

impl StructuredLinkCo {
    pub fn new(ranges: Vec<LinkRangeRule>, fixed_words: Vec<(usize, u64)>) -> Self {
        Self { ranges, fixed_words }
    }

    /// Canonical 32-byte digest of all range rules and fixed words.
    pub fn digest(&self) -> [u8; 32] {
        let mut buf = b"dsig-recursion/struct-link-sys/v1".to_vec();
        buf.extend_from_slice(&(self.ranges.len() as u64).to_le_bytes());
        buf.extend_from_slice(&(self.fixed_words.len() as u64).to_le_bytes());
        for r in &self.ranges {
            for x in [
                r.src_seg.0,
                r.src_word_base,
                r.src_stride_log,
                r.dst_seg.0,
                r.dst_word_base,
                r.dst_stride_log,
                r.count,
                r.word_pairs.len(),
            ] {
                buf.extend_from_slice(&(x as u64).to_le_bytes());
            }
            for &(sw, dw) in &r.word_pairs {
                buf.extend_from_slice(&(sw as u64).to_le_bytes());
                buf.extend_from_slice(&(dw as u64).to_le_bytes());
            }
        }
        for &(wp, c) in &self.fixed_words {
            buf.extend_from_slice(&(wp as u64).to_le_bytes());
            buf.extend_from_slice(&c.to_le_bytes());
        }
        let mut out = [0u8; 32];
        dsig_field::keccak::turboshake256(&buf, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut out);
        out
    }

    pub fn holds(&self, table: &Bits<'_>) -> bool {
        let nw = table.layout.words();
        for r in &self.ranges {
            let sr = table.layout.word_range(r.src_seg);
            let dr = table.layout.word_range(r.dst_seg);
            for l in 0..r.count {
                for &(sw, dw) in &r.word_pairs {
                    let s_idx = sr.start + r.src_word_base + (l << r.src_stride_log) + sw;
                    let d_idx = dr.start + r.dst_word_base + (l << r.dst_stride_log) + dw;
                    if s_idx >= sr.end || d_idx >= dr.end || table.words[s_idx] != table.words[d_idx] {
                        return false;
                    }
                }
            }
        }
        self.fixed_words.iter().all(|&(wp, c)| wp < nw && table.words[wp] == c)
    }

    fn challenge_dims(&self) -> (usize, usize, usize, usize) {
        let r_vars = self.ranges.len().max(1).next_power_of_two().trailing_zeros() as usize;
        let l_vars = self.ranges.iter().map(|r| r.count).max().unwrap_or(1).max(1).next_power_of_two().trailing_zeros() as usize;
        let p_vars = self.ranges.iter().map(|r| r.word_pairs.len()).max().unwrap_or(1).max(1).next_power_of_two().trailing_zeros() as usize;
        let f_vars = self.fixed_words.len().max(1).next_power_of_two().trailing_zeros() as usize;
        (r_vars, l_vars, p_vars, f_vars)
    }

    fn validate(&self, layout: &Layout) -> Result<(), StructuredError> {
        let nw = layout.words();
        let table_word_vars = layout.bit_vars() - BIT_VARS;
        for r in &self.ranges {
            if layout.segments().get(r.src_seg.0).is_none() || layout.segments().get(r.dst_seg.0).is_none() {
                return Err(StructuredError::Segment);
            }
            if r.src_stride_log > table_word_vars || r.dst_stride_log > table_word_vars {
                return Err(StructuredError::Segment);
            }
            let sr = layout.word_range(r.src_seg);
            let dr = layout.word_range(r.dst_seg);
            if r.count > 0 {
                let last = r.count - 1;
                let s_span = last.checked_shl(r.src_stride_log as u32).ok_or(StructuredError::Segment)?;
                let d_span = last.checked_shl(r.dst_stride_log as u32).ok_or(StructuredError::Segment)?;
                for &(sw, dw) in &r.word_pairs {
                    let s_end = sr.start.checked_add(r.src_word_base).and_then(|v| v.checked_add(s_span)).and_then(|v| v.checked_add(sw)).ok_or(StructuredError::Segment)?;
                    let d_end = dr.start.checked_add(r.dst_word_base).and_then(|v| v.checked_add(d_span)).and_then(|v| v.checked_add(dw)).ok_or(StructuredError::Segment)?;
                    if s_end >= sr.end || d_end >= dr.end {
                        return Err(StructuredError::Segment);
                    }
                }
            }
        }
        if self.fixed_words.iter().any(|&(wp, _)| wp >= nw) {
            return Err(StructuredError::Segment);
        }
        Ok(())
    }

    fn draw_challenges(
        &self,
        layout: &Layout,
        t: &mut BinTranscript,
    ) -> Result<(Vec<BinExt>, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>, Vec<BinExt>, BinExt), StructuredError> {
        self.validate(layout)?;
        t.absorb_digest32(LABEL_SL_BIND, &self.digest());
        let (r_vars, l_vars, p_vars, f_vars) = self.challenge_dims();
        let tau_b = t.challenge_exts(BIT_VARS);
        let tau_r = t.challenge_exts(r_vars);
        let tau_l = t.challenge_exts(l_vars);
        let tau_p = t.challenge_exts(p_vars);
        let tau_f = t.challenge_exts(f_vars);
        let beta = t.challenge_ext();
        Ok((tau_b, tau_r, tau_l, tau_p, tau_f, beta))
    }

    /// Evaluate `sum_{l = 0..count-1} eq(tau_l, l) * eq(rho_hi, base_global + (l << stride_log))` in `O(word_vars)`.
    fn eval_strided_word_sum(
        tau_l: &[BinExt],
        rho_hi: &[BinExt],
        base_global: usize,
        stride_log: usize,
        count: usize,
    ) -> BinExt {
        eval_strided_word_sum(tau_l, rho_hi, base_global, stride_log, count)
    }
}

impl CoProver for StructuredLinkCo {
    type Proof = StructuredLinkProof;
    type Error = StructuredError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(StructuredLinkProof, Vec<Claim>), StructuredError> {
        let n = table.layout.bit_vars();
        let num_words = table.layout.words();
        let (tau_b, tau_r, tau_l, tau_p, tau_f, beta) = self.draw_challenges(table.layout, t)?;
        let eq_tb = eq_table(&tau_b);
        let eq_tr = eq_table(&tau_r);
        let eq_tl = eq_table(&tau_l);
        let eq_tp = eq_table(&tau_p);
        let eq_tf = eq_table(&tau_f);

        let mut target = BinExt::ZERO;
        let mut w_word = vec![BinExt::ZERO; num_words];
        for (ri, r) in self.ranges.iter().enumerate() {
            let er = eq_tr[ri];
            if er == BinExt::ZERO || r.count == 0 {
                continue;
            }
            let s_start = table.layout.word_range(r.src_seg).start + r.src_word_base;
            let d_start = table.layout.word_range(r.dst_seg).start + r.dst_word_base;
            for l in 0..r.count {
                let erl = er * eq_tl[l];
                let s_off = s_start + (l << r.src_stride_log);
                let d_off = d_start + (l << r.dst_stride_log);
                for (pi, &(sw, dw)) in r.word_pairs.iter().enumerate() {
                    let wt = erl * eq_tp[pi];
                    w_word[s_off + sw] ^= wt;
                    w_word[d_off + dw] ^= wt;
                }
            }
        }

        let mut bit_acc = [BinExt::ZERO; 64];
        for (fi, &(wp, mut c)) in self.fixed_words.iter().enumerate() {
            let wt = beta * eq_tf[fi];
            w_word[wp] ^= wt;
            while c != 0 {
                let b = c.trailing_zeros() as usize;
                bit_acc[b] ^= wt;
                c &= c - 1;
            }
        }
        for b in 0..64 {
            target ^= eq_tb[b] * bit_acc[b];
        }

        // Exact WordWiring 6-round bit-within-word + (n - 6)-round word sumcheck!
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
        let mut cur_eq_b = eq_tb;
        let mut _claim = target;
        for _ in 0..BIT_VARS {
            let msg = pair_products_c02(&cur_eq_b, &s_bits);
            t.absorb_ext(LABEL_SL_ROUND, &msg);
            let r = t.challenge_ext();
            _claim = quad_next_claim(_claim, msg, r);
            rounds.push(msg);
            point.push(r);
            cur_eq_b = fold(&cur_eq_b, r);
            s_bits = fold(&s_bits, r);
        }
        let eq_lo_scale = cur_eq_b[0];

        let eq6: [BinExt; 64] = eq_table(&point[..BIT_VARS]).try_into().unwrap();
        for ww in &mut w_word {
            if *ww != BinExt::ZERO {
                *ww *= eq_lo_scale;
            }
        }

        let start = dsig_slab::quad::RoundStart::of(t);
        let (_, value) = dsig_slab::quad::c02_rounds_on_words(w_word, &table.words[..num_words], &eq6, start, |msg| {
            t.absorb_ext(LABEL_SL_ROUND, &msg);
            let r = t.challenge_ext();
            _claim = quad_next_claim(_claim, msg, r);
            rounds.push(msg);
            point.push(r);
            r
        });
        t.absorb_ext(LABEL_SL_VAL, &[value]);
        Ok((StructuredLinkProof { rounds, value }, vec![(point, value)]))
    }
}

impl CoVerifier for StructuredLinkCo {
    type Proof = StructuredLinkProof;
    type Error = StructuredError;

    fn verify(
        &self,
        layout: &Layout,
        proof: &StructuredLinkProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, StructuredError> {
        let n = layout.bit_vars();
        let (tau_b, tau_r, tau_l, tau_p, tau_f, beta) = self.draw_challenges(layout, t)?;
        let eq_tb = eq_table(&tau_b);
        let eq_tr = eq_table(&tau_r);
        let eq_tp = eq_table(&tau_p);
        let eq_tf = eq_table(&tau_f);

        let mut bit_acc = [BinExt::ZERO; 64];
        for (fi, &(_, mut c)) in self.fixed_words.iter().enumerate() {
            let wt = beta * eq_tf[fi];
            while c != 0 {
                let b = c.trailing_zeros() as usize;
                bit_acc[b] ^= wt;
                c &= c - 1;
            }
        }
        let target = (0..64).fold(BinExt::ZERO, |acc, b| acc ^ (eq_tb[b] * bit_acc[b]));

        let (point, claim) =
            verify_quad_inner(target, &proof.rounds, n, LABEL_SL_ROUND, t).ok_or(StructuredError::ProofShape)?;
        t.absorb_ext(LABEL_SL_VAL, &[proof.value]);

        let rho_lo = &point[..BIT_VARS];
        let rho_hi = &point[BIT_VARS..];
        let eq_lo = eq_eval(&tau_b, rho_lo);

        let mut w_sum = BinExt::ZERO;
        for (ri, r) in self.ranges.iter().enumerate() {
            let er = eq_tr[ri];
            if er == BinExt::ZERO || r.count == 0 {
                continue;
            }
            let s_start = layout.word_range(r.src_seg).start + r.src_word_base;
            let d_start = layout.word_range(r.dst_seg).start + r.dst_word_base;
            for (pi, &(sw, dw)) in r.word_pairs.iter().enumerate() {
                let s_w = Self::eval_strided_word_sum(&tau_l, rho_hi, s_start + sw, r.src_stride_log, r.count);
                let d_w = Self::eval_strided_word_sum(&tau_l, rho_hi, d_start + dw, r.dst_stride_log, r.count);
                w_sum ^= (er * eq_tp[pi]) * (s_w ^ d_w);
            }
        }
        for (fi, &(wp, _)) in self.fixed_words.iter().enumerate() {
            w_sum ^= (beta * eq_tf[fi]) * eq_at_index(rho_hi, wp);
        }

        if claim != (eq_lo * w_sum) * proof.value {
            return Err(StructuredError::LinkFinal);
        }
        Ok(vec![(point, proof.value)])
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTarget;
    use dsig_field::rng::SplitMix64;
    use dsig_slab::{SlabProver, SlabVerifier};

    /// The evaluator's tables and kept sums against the functions they stand for, at random
    /// points and at points with zero and one coordinates, read in an order that revisits keys.
    #[test]
    fn evaluator_tables_and_kept_sums_match_direct_evaluation() {
        let mut rng = SplitMix64::new(0x51ab_0c0f);
        let mut ext = |mode: u64| match mode % 7 {
            5 => BinExt::ZERO,
            6 => BinExt::ONE,
            _ => BinExt([(); 5].map(|_| GF2_64(rng.next_u64()))),
        };
        for vars in 0..=9usize {
            for mode in [0u64, 5, 6, 3] {
                let point: Vec<BinExt> = (0..vars).map(|i| ext(mode + i as u64 * (mode != 0) as u64)).collect();
                let full = eq_table(&point);
                for n in [0, 1, 2, 3, 5, (1 << vars) / 2 + 1, 1 << vars] {
                    if n <= 1 << vars {
                        assert_eq!(eq_prefix(&point, n), full[..n], "vars {vars} n {n}");
                    }
                }
                for reads in [0, 1, 4, 1000] {
                    let eq = EqReads::new(&point, reads);
                    for index in [0, (1 << vars) / 3, (1 << vars) - 1] {
                        assert_eq!(eq.get(index), full[index]);
                    }
                }
            }
        }

        let lane_vars = 6usize;
        let r: Vec<BinExt> = (0..lane_vars).map(|_| ext(0)).collect();
        let rho: Vec<BinExt> = (0..lane_vars).map(|i| ext(i as u64)).collect();
        let keys = [
            (LaneRef::Same, 3, 40),
            (LaneRef::Shift(2), 3, 40),
            (LaneRef::Shift(-3), 3, 40),
            (LaneRef::Same, 0, 64),
            (LaneRef::Fixed(9), 3, 40),
            (LaneRef::Child(1), 2, 20),
            (LaneRef::Stride4(3), 1, 12),
            (LaneRef::Same, 3, 41),
        ];
        let mut lanes = LaneWeights::new(&r, &rho);
        let mut ranges = RangeSums::new(&r);
        for round in 0..3 {
            for (i, &(lane_ref, start, count)) in keys.iter().enumerate() {
                for _ in 0..1 + (i + round) % 2 {
                    assert_eq!(lanes.get(lane_ref, start, count), lane_ref.eval_weight(&r, &rho, start, count));
                    assert_eq!(ranges.get(start, count), eq_range_sum(&r, start, count));
                }
            }
        }

        for (tau_vars, rho_vars) in [(4usize, 12usize), (12, 12), (14, 9)] {
            let tau: Vec<BinExt> = (0..tau_vars).map(|_| ext(0)).collect();
            let rho: Vec<BinExt> = (0..rho_vars).map(|i| ext(i as u64 + 1)).collect();
            let mut sums = StridedSums::new(&tau, &rho);
            for stride in [0usize, 1, 3, 5] {
                if stride > rho_vars {
                    continue;
                }
                let hi = 1usize << (rho_vars - stride).min(tau_vars);
                for count in [0, 1, 2, hi / 3 + 1] {
                    for block in [0, 1, hi / 2] {
                        if block + count > 1 << (rho_vars - stride) || count > 1 << tau_vars {
                            continue;
                        }
                        for word in [0, 1, (1 << stride) - 1] {
                            let base = (block << stride) | word;
                            for side in [0, 1, 2, 0] {
                                assert_eq!(
                                    sums.get(side, base, stride, count),
                                    eval_strided_word_sum(&tau, &rho, base, stride, count),
                                    "tau {tau_vars} rho {rho_vars} stride {stride} count {count} base {base}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }

    /// Every range of every small lane count (empty, partial, unaligned, full), asked for twice in
    /// two orders, is the sum of the dense `eq` table's entries and the value of [`eq_range_sum`].
    #[test]
    fn range_sums_match_the_dense_table_on_every_range() {
        let mut rng = SplitMix64::new(0x5241_4e47);
        for lane_vars in 0..=5usize {
            let r: Vec<BinExt> = (0..lane_vars).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
            let dense = eq_table(&r);
            let lanes = 1usize << lane_vars;
            let keys: Vec<(usize, usize)> = (0..=lanes).flat_map(|s| (0..=lanes - s).map(move |c| (s, c))).collect();
            let mut ranges = RangeSums::new(&r);
            for &(start, count) in keys.iter().chain(keys.iter().rev()) {
                let want = dense[start..start + count].iter().fold(BinExt::ZERO, |acc, &e| acc ^ e);
                assert_eq!(ranges.get(start, count), want, "lane_vars {lane_vars} start {start} count {count}");
                assert_eq!(eq_range_sum(&r, start, count), want, "lane_vars {lane_vars} start {start} count {count}");
            }
        }
    }

    #[test]
    fn shifted_and_child_eq_kernels_match_dense_sums() {
        let mut rng = SplitMix64::new(4242);
        let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        for l in 1..=6usize {
            let n = 1usize << l;
            let r: Vec<BinExt> = (0..l).map(|_| ext()).collect();
            let rho: Vec<BinExt> = (0..l).map(|_| ext()).collect();
            let er = eq_table(&r);
            let erho = eq_table(&rho);

            for &(br, brho, cnt) in &[
                (0, 0, n),
                (0, 1, n - 1),
                (1, 0, n - 1),
                (0, 0, (n * 3) / 4),
                (n / 3, n / 5, n / 2),
                (n - 1, 0, 1),
            ] {
                if br + cnt <= n && brho + cnt <= n {
                    let want = (0..cnt).fold(BinExt::ZERO, |acc, t| acc ^ (er[br + t] * erho[brho + t]));
                    let got = eq_shifted_range(&r, &rho, br, brho, cnt);
                    assert_eq!(got, want, "shifted l={l} br={br} brho={brho} cnt={cnt}");
                    let want_sum = (br..br + cnt).fold(BinExt::ZERO, |acc, i| acc ^ er[i]);
                    assert_eq!(eq_range_sum(&r, br, cnt), want_sum, "range_sum l={l} br={br} cnt={cnt}");
                }
            }

            // Binary-tree child kernel
            let half = n / 2;
            for &(br, brho, cnt) in &[(0, 0, half), (0, 1, half), (1, 2, half.saturating_sub(1)), (0, 2, half.saturating_sub(1))] {
                if cnt > 0 && br + cnt <= n && brho + 2 * (cnt - 1) < n {
                    let want = (0..cnt).fold(BinExt::ZERO, |acc, t| acc ^ (er[br + t] * erho[brho + 2 * t]));
                    let got = eq_child_range(&r, &rho, br, brho, cnt);
                    assert_eq!(got, want, "child l={l} br={br} brho={brho} cnt={cnt}");
                }
            }
        }
    }

    #[test]
    fn structured_binext_word_and_link_coprocessors_round_trip_and_reject_tamper() {
        let mut rng = SplitMix64::new(1337);
        let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        // Layout:
        // - `alg`: 8 lanes (lane_vars=3) x 4 slots (slot_vars=2) = 14 bits
        // - `wseg`: 16 lanes (lane_vars=4) x 4 words (word_vars=2) = 12 bits
        let layout = Layout::new(&[("alg", 9 + 2 + 3), ("wseg", 6 + 2 + 4)]).unwrap();
        let alg_seg = layout.id("alg").unwrap();
        let w_seg = layout.id("wseg").unwrap();

        // Region: lanes 0..6 compute `slot1 = slot0 * fixed(0, slot3) ^ frob(slot0, 7)`
        // and chain `lane[l].slot1 == lane[l+1].slot0` for `l in 0..5`.
        let mut reg = RowBinExtRegion::new(alg_seg, 3, 2);
        reg.push_mul(
            0,
            6,
            RowBinExtLin::same(0),
            RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(3, 0, 0)),
            RowBinExtLin::same(1).with_term(RowBinExtTerm::same_frob(0, 7)),
        );
        reg.push_lin(
            0,
            5,
            RowBinExtLin::same(1).with_term(RowBinExtTerm::shifted(0, 0, 1)),
        );

        let mut words = vec![0u64; layout.words()];
        let shared = ext();
        let mut cur = ext();
        {
            let seg = &mut words[layout.word_range(alg_seg)];
            RowBinExtRegion::write_slot(seg, 2, 0, 3, shared);
            for l in 0..6 {
                let next = (cur * shared) ^ apply_frob(cur, 7);
                RowBinExtRegion::write_slot(seg, 2, l, 0, cur);
                RowBinExtRegion::write_slot(seg, 2, l, 1, next);
                cur = next;
            }
            assert!(reg.check_witness(seg).is_ok());
        }

        // Word region: lanes 0..8 compute `w1 = (w0 & Rotr64(5)(w0)) ^ 0xAA`, chain `w1[l] == w0[l+1]` for `l in 0..7`,
        // and copy `alg[l].slot0.limb0` into `wseg[l].w2` for `l in 0..6` via StructuredLinkCo!
        let mut wreg = StructWordRegion::new(w_seg, 4, 2);
        wreg.push_and(
            0,
            8,
            StructWordLin::same(0),
            StructWordLin::zero().with_term(StructWordTerm::same(0, ShiftOp::Rotr64(5))),
            StructWordLin::same(1).with_const(0xAA),
        );
        wreg.push_xor(
            0,
            7,
            StructWordLin::same(1).with_term(StructWordTerm::shifted(0, ShiftOp::Id, 1)),
        );
        {
            let mut x = 0x1234_5678_9ABC_DEF0u64;
            let alg_start = layout.word_range(alg_seg).start;
            let w_start = layout.word_range(w_seg).start;
            for l in 0..8 {
                let y = (x & x.rotate_right(5)) ^ 0xAA;
                words[w_start + 4 * l] = x;
                words[w_start + 4 * l + 1] = y;
                if l < 6 {
                    words[w_start + 4 * l + 2] = words[alg_start + 32 * l];
                }
                x = y;
            }
            assert!(wreg.check_witness(&words[layout.word_range(w_seg)]).is_ok());
        }

        let alg_co = RowSimdBinExtCo::new(&layout, vec![reg]).unwrap();
        let word_co = StructuredWordCo::new(&layout, vec![wreg]).unwrap();
        let link_co = StructuredLinkCo::new(
            vec![LinkRangeRule {
                src_seg: alg_seg,
                src_word_base: 0,
                src_stride_log: 5, // 32 words/lane
                dst_seg: w_seg,
                dst_word_base: 2,
                dst_stride_log: 2, // 4 words/lane
                count: 6,
                word_pairs: vec![(0, 0)],
            }],
            vec![(layout.word_range(w_seg).start, 0x1234_5678_9ABC_DEF0u64)],
        );
        assert!(link_co.holds(&Bits { layout: &layout, words: &words }));

        let run = |tbl: Vec<u64>| -> Result<(), ()> {
            let mut xrng = XofRng::from_seed([3; 32]);
            let mut tp = BinTranscript::new(b"struct-test");
            let mut sp = SlabProver::commit(layout.clone(), tbl, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"st", &mut tp).unwrap();
            let p_alg = sp.run(&alg_co, &mut xrng, &mut tp).unwrap();
            let p_w = sp.run(&word_co, &mut xrng, &mut tp).unwrap();
            let p_l = sp.run(&link_co, &mut xrng, &mut tp).unwrap();
            let op = sp.open(&mut tp).unwrap();

            assert_eq!(RowSimdBinExtProof::from_bytes(&p_alg.to_bytes()).unwrap(), p_alg);
            assert_eq!(StructuredWordProof::from_bytes(&p_w.to_bytes()).unwrap(), p_w);
            assert_eq!(StructuredLinkProof::from_bytes(&p_l.to_bytes()).unwrap(), p_l);

            let mut tv = BinTranscript::new(b"struct-test");
            let mut sv = SlabVerifier::new(layout.clone(), &op.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"st", &mut tv).unwrap();
            sv.run(&alg_co, &p_alg, &mut tv).map_err(|_| ())?;
            sv.run(&word_co, &p_w, &mut tv).map_err(|_| ())?;
            sv.run(&link_co, &p_l, &mut tv).map_err(|_| ())?;
            sv.finish(&op, &mut tv).map_err(|_| ())
        };

        assert!(run(words.clone()).is_ok());

        // 1. Tamper BinExt slot tail word 5 (bits 320..512) -> rejected!
        let mut bad_tail = words.clone();
        bad_tail[layout.word_range(alg_seg).start + 5] ^= 1;
        assert!(run(bad_tail).is_err());

        // 2. Tamper BinExt chain lane 3 -> rejected!
        let mut bad_alg = words.clone();
        bad_alg[layout.word_range(alg_seg).start + 32 * 3 + 8] ^= 1;
        assert!(run(bad_alg).is_err());

        // 3. Tamper Word lane 4 -> rejected!
        let mut bad_w = words.clone();
        bad_w[layout.word_range(w_seg).start + 4 * 4 + 1] ^= 1;
        assert!(run(bad_w).is_err());

        // 4. Tamper cross-segment link word -> rejected!
        let mut bad_link = words.clone();
        bad_link[layout.word_range(w_seg).start + 4 * 2 + 2] ^= 1;
        assert!(run(bad_link).is_err());
    }

    #[test]
    fn packed_gf64_word_terms_and_signed_child_round_trip() {
        let mut rng = SplitMix64::new(9091);
        let r_fold = BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        let layout = Layout::new(&[("alg", 9 + 2 + 3)]).unwrap();
        let seg = layout.id("alg").unwrap();
        let mut reg = RowBinExtRegion::new(seg, 3, 2);
        reg.packed_gf64_slots = 1; // slot 0 holds 8 packed GF2_64 words
        reg.push_mul(
            0,
            8,
            RowBinExtLin::zero()
                .with_term(RowBinExtTerm::same_gf64(0, 0))
                .with_term(RowBinExtTerm::same_gf64(0, 7)),
            RowBinExtLin::zero().with_term(RowBinExtTerm::fixed(3, 0, 0)),
            RowBinExtLin::same(1).with_term(RowBinExtTerm::same_gf64(0, 0)),
        );
        reg.push_lin(
            4,
            2,
            RowBinExtLin::same(2).with_term(RowBinExtTerm::child(1, 0, -8)),
        );

        let mut words = vec![0u64; layout.words()];
        {
            let sw = &mut words[layout.word_range(seg)];
            RowBinExtRegion::write_slot(sw, 2, 0, 3, r_fold);
            let mut s1 = [BinExt::ZERO; 8];
            for l in 0..8 {
                let base = (l << 2) * SLOT_WORD_STRIDE;
                for w in 0..8 {
                    sw[base + w] = rng.next_u64();
                }
                let x0 = BinExt::from_gf64(GF2_64(sw[base]));
                let x7 = BinExt::from_gf64(GF2_64(sw[base + 7]));
                s1[l] = x0 ^ (r_fold * (x0 ^ x7));
                RowBinExtRegion::write_slot(sw, 2, l, 1, s1[l]);
            }
            RowBinExtRegion::write_slot(sw, 2, 4, 2, s1[0]);
            RowBinExtRegion::write_slot(sw, 2, 5, 2, s1[2]);
            assert!(reg.check_witness(sw).is_ok());
        }

        let co = RowSimdBinExtCo::new(&layout, vec![reg]).unwrap();
        let run = |tbl: Vec<u64>| -> Result<(), ()> {
            let mut xrng = XofRng::from_seed([9; 32]);
            let mut tp = BinTranscript::new(b"gf64-pack");
            let mut sp = SlabProver::commit(layout.clone(), tbl, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"g", &mut tp).unwrap();
            let p = sp.run(&co, &mut xrng, &mut tp).unwrap();
            let op = sp.open(&mut tp).unwrap();
            let mut tv = BinTranscript::new(b"gf64-pack");
            let mut sv = SlabVerifier::new(layout.clone(), &op.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"g", &mut tv).unwrap();
            sv.run(&co, &p, &mut tv).map_err(|_| ())?;
            sv.finish(&op, &mut tv).map_err(|_| ())
        };
        assert!(run(words.clone()).is_ok());
        let mut bad = words.clone();
        bad[layout.word_range(seg).start + 7] ^= 1;
        assert!(run(bad).is_err());
        let mut bad_tail = words;
        bad_tail[layout.word_range(seg).start + 8 + 5] ^= 1;
        assert!(run(bad_tail).is_err());
    }
}
