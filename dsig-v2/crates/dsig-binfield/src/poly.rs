//! Binary-characteristic multilinear helpers over [`GF2_64`], [`BinExt`], and packed bit-tables.
//!
//! Generic multilinear operations ([`eq_table`], [`eq_eval`], [`fold`], [`mle_eval`],
//! [`interpolate_at`]) are re-exported directly from [`dsig_field::poly`]; this module retains
//! only the packed-bit byte-LUT evaluator, base-to-extension `GF2_64 -> BinExt` folding, and the
//! multiplication-free binary Möbius/zeta transform.

pub use dsig_field::poly::{
    eq_at_index, eq_eval, eq_table, fold, horner, interpolate_at, interpolate_coeffs, mle_eval,
};

use dsig_field::par;

use crate::ext::{BinExt, dot, fold_gf64_slice, mul_add_slice};
use crate::gf64::GF2_64;

/// Fold variable 0 of a `GF2_64` table into `BinExt` at `r`.
pub fn fold_gf64(v: &[GF2_64], r: BinExt) -> Vec<BinExt> {
    let half = v.len() / 2;
    let mut out = vec![BinExt::ZERO; half];
    par::for_each_chunk_mut(&mut out, 1 << 13, |off, chunk| {
        fold_gf64_slice(&v[2 * off..2 * (off + chunk.len())], r, chunk);
    });
    out
}

/// Multilinear extension of a `GF2_64` table at `point`.
pub fn mle_eval_gf64(v: &[GF2_64], point: &[BinExt]) -> BinExt {
    assert_eq!(v.len(), 1 << point.len());
    if point.is_empty() {
        return BinExt::from_gf64(v[0]);
    }
    let mut cur = fold_gf64(v, point[0]);
    for &r in &point[1..] {
        cur = fold(&cur, r);
    }
    cur[0]
}

/// Multilinear extension of a packed `F_2` bit-table (`words` holds `2^point.len()` bits packed
/// little-endian 64 bits per `u64`; for `point.len() < 6`, bits `0 .. (1 << point.len())` of
/// `words[0]` are used).
pub fn mle_eval_bits(words: &[u64], point: &[BinExt]) -> BinExt {
    let n = point.len();
    if n <= 6 {
        let eq = eq_table(point);
        let w = words[0];
        return (0..1usize << n)
            .filter(|&i| (w >> i) & 1 == 1)
            .fold(BinExt::ZERO, |acc, i| acc ^ eq[i]);
    }
    assert_eq!(words.len(), 1 << (n - 6));
    let eq_lo = eq_table(&point[..6]);
    let mut lut = [[BinExt::ZERO; 256]; 8];
    for b in 0..8 {
        for m in 1usize..256 {
            let lsb = m.trailing_zeros() as usize;
            lut[b][m] = lut[b][m & (m - 1)] ^ eq_lo[8 * b + lsb];
        }
    }
    let eq_hi = eq_table(&point[6..]);
    const CHUNK: usize = 64;
    let blocks = words.len().div_ceil(CHUNK);
    par::fold_range(
        blocks,
        32,
        || BinExt::ZERO,
        |acc, blk| {
            let lo = blk * CHUNK;
            let hi = (lo + CHUNK).min(words.len());
            let mut s_buf = [BinExt::ZERO; CHUNK];
            let mut e_buf = [BinExt::ZERO; CHUNK];
            let mut count = 0usize;
            for idx in lo..hi {
                let w = words[idx];
                if w == 0 {
                    continue;
                }
                let bytes = w.to_le_bytes();
                let mut v = lut[0][bytes[0] as usize];
                for b in 1..8 {
                    v ^= lut[b][bytes[b] as usize];
                }
                s_buf[count] = v;
                e_buf[count] = eq_hi[idx];
                count += 1;
            }
            if count == 0 { acc } else { acc ^ dot(&s_buf[..count], &e_buf[..count]) }
        },
        |a, b| a ^ b,
    )
}

fn for_each_block_mut<T: Send>(data: &mut [T], block: usize, min_len: usize, f: impl Fn(&mut [T]) + Sync) {
    par::for_each_aligned_chunk_mut(data, block, min_len.div_ceil(block).max(1), |_, part| f(part));
}

/// In-place binary Möbius (= zeta) transform over `{0, 1}^k`: pure `u64` XORs.
pub fn mobius_gf64(values: &mut [GF2_64]) {
    let n = values.len();
    assert!(n.is_power_of_two());
    let mut half = 1;
    while half < n {
        let step = half << 1;
        for_each_block_mut(values, step, 1 << 14, |chunk| {
            for blk in chunk.chunks_exact_mut(step) {
                let (lo, hi) = blk.split_at_mut(half);
                for (a, b) in lo.iter().zip(hi.iter_mut()) {
                    *b ^= *a;
                }
            }
        });
        half = step;
    }
}

/// In-place binary Möbius / XOR transform over `{0, 1}^k` for `BinExt` (involution over `GF(2)`),
/// parallelized across worker threads.
pub fn xor_transform_ext(values: &mut [BinExt]) {
    let n = values.len();
    assert!(n.is_power_of_two());
    let mut half = 1;
    while half < n {
        let step = half << 1;
        for_each_block_mut(values, step, 1 << 12, |chunk| {
            for blk in chunk.chunks_exact_mut(step) {
                let (lo, hi) = blk.split_at_mut(half);
                for (a, b) in lo.iter().zip(hi.iter_mut()) {
                    *b ^= *a;
                }
            }
        });
        half = step;
    }
}

/// Streaming factored representation of `eq(point, ·)` over `{0, 1}^k` using at most `80 KiB`
/// (`<= 2^10` low + `<= 2^10` mid `BinExt` entries) regardless of `k`.
///
/// Any hypercube index `idx = (block << lo_vars) | low` satisfies
/// `eq(point, idx) = eq_lo[low] * block_scale(block)`, allowing parallel chunked evaluation and
/// accumulation without ever allocating a `2^k` `eq_table`.
pub struct StreamingEq {
    lo_vars: usize,
    mid_vars: usize,
    eq_lo: Vec<BinExt>,
    eq_mid: Vec<BinExt>,
    top: Vec<BinExt>,
}

impl StreamingEq {
    pub fn new(point: &[BinExt]) -> Self {
        let lo_vars = point.len().min(10);
        let mid_vars = (point.len() - lo_vars).min(10);
        let eq_lo = eq_table(&point[..lo_vars]);
        let eq_mid = eq_table(&point[lo_vars..lo_vars + mid_vars]);
        let top = point[lo_vars + mid_vars..].to_vec();
        Self { lo_vars, mid_vars, eq_lo, eq_mid, top }
    }

    #[inline(always)]
    pub fn lo_vars(&self) -> usize {
        self.lo_vars
    }

    #[inline(always)]
    pub fn lo_len(&self) -> usize {
        self.eq_lo.len()
    }

    #[inline(always)]
    pub fn lo_table(&self) -> &[BinExt] {
        &self.eq_lo
    }

    #[inline(always)]
    pub fn total_len(&self) -> usize {
        1usize << (self.lo_vars + self.mid_vars + self.top.len())
    }

    /// High factor `eq(point[lo_vars..], block_idx)` for `block_idx = idx >> lo_vars`.
    #[inline(always)]
    pub fn block_scale(&self, block_idx: usize) -> BinExt {
        if self.top.is_empty() {
            self.eq_mid[block_idx]
        } else {
            let mid_mask = (1usize << self.mid_vars) - 1;
            self.eq_mid[block_idx & mid_mask] * eq_at_index(&self.top, block_idx >> self.mid_vars)
        }
    }

    /// Evaluate `eq(point, idx)` in `O(1)` for `point.len() <= 20` (and `O(point.len() - 20)` above).
    #[inline(always)]
    pub fn eval_at(&self, idx: usize) -> BinExt {
        let lo_mask = self.eq_lo.len() - 1;
        self.eq_lo[idx & lo_mask] * self.block_scale(idx >> self.lo_vars)
    }

    /// Parallel accumulation `dst[i] ^= scale * eq(point, i)` over `dst.len() == 2^point.len()`.
    pub fn accumulate_scaled(&self, dst: &mut [BinExt], scale: BinExt) {
        assert_eq!(dst.len(), self.total_len());
        if scale == BinExt::ZERO {
            return;
        }
        let lo_len = self.eq_lo.len();
        let lo_vars = self.lo_vars;
        par::for_each_aligned_chunk_mut(dst, lo_len, 4, |start, chunk| {
            for (sub_idx, sub) in chunk.chunks_exact_mut(lo_len).enumerate() {
                let blk = (start >> lo_vars) + sub_idx;
                let s = scale * self.block_scale(blk);
                if s == BinExt::ZERO {
                    continue;
                }
                mul_add_slice(s, &self.eq_lo, sub);
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::Field;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn streaming_eq_matches_full_eq_table_across_widths() {
        let mut rng = SplitMix64::new(707);
        for k in [0usize, 1, 5, 10, 11, 14] {
            let pt: Vec<BinExt> = (0..k).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
            let scale = BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
            let full = eq_table(&pt);
            let stream = StreamingEq::new(&pt);
            for (i, &want) in full.iter().enumerate() {
                assert_eq!(stream.eval_at(i), want, "eval_at mismatch at k={k}, i={i}");
            }
            let mut acc = vec![BinExt::ONE; 1 << k];
            stream.accumulate_scaled(&mut acc, scale);
            for (i, &want) in full.iter().enumerate() {
                assert_eq!(acc[i], BinExt::ONE ^ (scale * want), "accumulate mismatch at k={k}, i={i}");
            }
        }
        // Verify top-tier (> 20 vars) spot checks without allocating a 2^23 table.
        let pt23: Vec<BinExt> = (0..23).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let stream23 = StreamingEq::new(&pt23);
        for idx in [0usize, 1, 1023, 1024, (1 << 20) + 77, (1 << 23) - 1] {
            assert_eq!(stream23.eval_at(idx), eq_at_index(&pt23, idx));
        }
    }

    #[test]
    fn eq_eval_in_char2_and_mle_bits_match_direct_sum() {
        let mut rng = SplitMix64::new(505);
        let p1: Vec<BinExt> = (0..10).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let p2: Vec<BinExt> = (0..10).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        assert_eq!(eq_eval(&p1, &p2), mle_eval(&eq_table(&p1), &p2));

        let words: Vec<u64> = (0..16).map(|_| rng.next_u64()).collect();
        let full_eq = eq_table(&p1);
        let direct = (0..1024)
            .filter(|&i| (words[i / 64] >> (i % 64)) & 1 == 1)
            .fold(BinExt::ZERO, |acc, i| acc ^ full_eq[i]);
        assert_eq!(mle_eval_bits(&words, &p1), direct);

        // Generic Lagrange interpolation over characteristic-2 `BinExt` domain nodes.
        let coeffs: Vec<BinExt> = (0..6).map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))).collect();
        let evals: Vec<BinExt> = (0..6).map(|i| horner(&coeffs, BinExt::domain_node(i))).collect();
        let r = BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        assert_eq!(interpolate_at(&evals, r), horner(&coeffs, r));
        assert_eq!(interpolate_coeffs(&evals), coeffs);

        // Self-inverse property of binary Möbius transform.
        let orig: Vec<GF2_64> = (0..256).map(|_| GF2_64(rng.next_u64())).collect();
        let mut cur = orig.clone();
        mobius_gf64(&mut cur);
        mobius_gf64(&mut cur);
        assert_eq!(cur, orig);
    }
}
