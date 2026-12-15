//! Ternary Tier 1. Add signed rotations in independent u64 lanes. This
//! module also runs standalone with rustc --edition=2024 -O --test.
extern crate alloc;
use alloc::vec;
use alloc::vec::Vec;

pub(crate) const N: usize = 71;
pub(crate) const P: u64 = (1 << 61) - (1 << 54) + 1;

// 2^61 = 2^54 - 1 (mod P). The accumulator need not be canonical here.
// After folding the maximum is (2^61 - 1) + 7*(2^54 - 1). Even adding
// seven more terms of size P (including the negative of zero) fits exactly.
const fn fold(x: u64) -> u64 {
    let high = x >> 61;
    (x & ((1 << 61) - 1))
        .wrapping_add(high << 54)
        .wrapping_sub(high)
}
const _: () = assert!(fold(u64::MAX) + 7 * P == u64::MAX);

pub(crate) fn accumulate(
    doubled: &[Vec<[u64; 2 * N]>],
    pos: &[u64],
    neg: &[u64],
) -> (Vec<[u64; N]>, usize, usize) {
    let mut sums = vec![[0u64; N]; doubled.len()];
    let mut count = [0usize; 2];
    let mut left = 7;
    for (col, (&positive, &negative)) in pos.iter().zip(neg).enumerate() {
        for (sign, mut bits) in [positive, negative].into_iter().enumerate() {
            count[sign] += bits.count_ones() as usize;
            while bits != 0 {
                let offset = N - bits.trailing_zeros() as usize;
                bits &= bits - 1;
                for (dst, row) in sums.iter_mut().zip(doubled) {
                    // a_double holds canonical coefficients. Wrapping ops
                    // let overflow-checked builds vectorize the bounded sum.
                    let src = &row[col][offset..offset + N];
                    if sign == 0 {
                        for j in 0..N {
                            dst[j] = dst[j].wrapping_add(src[j]);
                        }
                    } else {
                        for j in 0..N {
                            dst[j] = dst[j].wrapping_add(P.wrapping_sub(src[j]));
                        }
                    }
                }
                left -= 1;
                if left == 0 {
                    for row in &mut sums {
                        for value in row {
                            *value = fold(*value);
                        }
                    }
                    left = 7;
                }
            }
        }
    }
    (sums, count[0], count[1])
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Instant;

    fn reference(a: &[Vec<[u64; 2 * N]>], pos: &[u64], neg: &[u64]) -> Vec<[u64; N]> {
        let mut plus = vec![[0u128; N]; a.len()];
        let mut minus = plus.clone();
        for col in 0..pos.len() {
            for (mut mask, dst) in [(pos[col], &mut plus), (neg[col], &mut minus)] {
                while mask != 0 {
                    let start = N - mask.trailing_zeros() as usize;
                    mask &= mask - 1;
                    for r in 0..a.len() {
                        let src = &a[r][col][start..start + N];
                        for j in 0..N {
                            dst[r][j] += src[j] as u128;
                        }
                    }
                }
            }
        }
        plus.iter()
            .zip(minus)
            .map(|(p, n)| {
                core::array::from_fn(|j| {
                    ((p[j] % P as u128) as u64 + P - (n[j] % P as u128) as u64) % P
                })
            })
            .collect()
    }

    #[test]
    fn signed_rotations_match_wide_reference() {
        let mut seed = 0xace1u64;
        let mut draw = || {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            seed
        };
        let a: Vec<Vec<_>> = (0..8)
            .map(|_| {
                (0..1024)
                    .map(|_| {
                        let mut row = [0; 2 * N];
                        for i in 0..N - 1 {
                            row[i] = draw() % P;
                            row[N + i] = row[i];
                        }
                        row
                    })
                    .collect()
            })
            .collect();
        let pos: Vec<_> = (0..1024).map(|_| draw() & draw()).collect();
        let neg: Vec<_> = pos.iter().map(|p| draw() & !p).collect();
        let check = |a: &[Vec<[u64; 2 * N]>], p: &[u64], n: &[u64]| {
            let (raw, adds, subs) = accumulate(a, p, n);
            let out: Vec<_> = raw.iter().map(|row| row.map(|v| v % P)).collect();
            assert_eq!(out, reference(a, p, n));
            assert_eq!(
                [adds, subs],
                [p, n].map(|m| m.iter().map(|x| x.count_ones() as usize).sum())
            );
        };
        check(&a, &pos, &neg);
        for bits in 0..=64 {
            let mask = u64::MAX.checked_shr(64 - bits).unwrap_or(0);
            check(&[vec![[0; 2 * N]; 4]], &[0; 4], &[mask; 4]);
            check(&[vec![[P - 1; 2 * N]; 4]], &[mask; 4], &[0; 4]);
        }
        let start = Instant::now();
        for _ in 0..10 {
            std::hint::black_box(reference(&a, &pos, &neg));
        }
        let wide = start.elapsed();
        let start = Instant::now();
        for _ in 0..10 {
            let (mut sums, _, _) = accumulate(&a, &pos, &neg);
            for row in &mut sums {
                for value in row {
                    *value %= P;
                }
            }
            std::hint::black_box(sums);
        }
        eprintln!(
            "10 row accumulations (8 x 1024) wide {wide:?}, lazy {:?} including reduction",
            start.elapsed()
        );
    }
}
