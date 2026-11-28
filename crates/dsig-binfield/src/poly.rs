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

use crate::ext::BinExt;
use crate::gf64::GF2_64;

/// Fold variable 0 of a `GF2_64` table into `BinExt` at `r`.
pub fn fold_gf64(v: &[GF2_64], r: BinExt) -> Vec<BinExt> {
    par::map_range(v.len() / 2, 1 << 13, |j| {
        let (lo, hi) = (v[2 * j], v[2 * j + 1]);
        BinExt::from_gf64(lo) ^ r.mul_gf64(lo ^ hi)
    })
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
    par::fold_range(
        words.len(),
        1 << 11,
        || BinExt::ZERO,
        |acc, idx| {
            let w = words[idx];
            if w == 0 {
                return acc;
            }
            let bytes = w.to_le_bytes();
            let mut s = BinExt::ZERO;
            for b in 0..8 {
                s ^= lut[b][bytes[b] as usize];
            }
            acc ^ (s * eq_hi[idx])
        },
        |a, b| a ^ b,
    )
}

fn for_each_block_mut<T: Send>(data: &mut [T], block: usize, min_len: usize, f: impl Fn(&mut [T]) + Sync) {
    let blocks = data.len() / block;
    let per = blocks.div_ceil(par::threads()).max(min_len.div_ceil(block)).max(1);
    if per >= blocks {
        f(data);
        return;
    }
    std::thread::scope(|s| {
        for part in data.chunks_mut(per * block) {
            let f = &f;
            s.spawn(move || f(part));
        }
    });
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

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::Field;
    use dsig_field::rng::SplitMix64;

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
