// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Alternative to Matrix::scan, with the same packed trit planes.
//! VPDPBUSD supports a memory broadcast on the signed operand. Represent
//! x with signed base-256 digits and use unsigned weights (w+128). The
//! difference from xW is 128 * sum(x), common to every output column.
use super::Matrix;

impl Matrix {
    /// One or more complete rows, input and output in row-major order.
    pub fn scan_rows<const D: usize>(&self, x: &[u64], p: u64) -> Vec<u64> {
        assert!(matches!(D, 4 | 8) && p > 0 && (D == 8 || p <= 1 << 32));
        assert!(self.k > 0 && x.len() % self.k == 0);
        assert!(x.iter().all(|&a| a < p));
        #[cfg(target_arch = "x86_64")]
        if p <= (1u64 << (8 * D - 1))
            && is_x86_feature_detected!("avx512vnni")
            && is_x86_feature_detected!("avx512bw")
            && is_x86_feature_detected!("avx512f")
        {
            let mut out = vec![0; x.len() / self.k * self.n];
            let mut rows = x;
            let mut dest = out.as_mut_slice();
            // Keep at most 24 independent accumulators in the 32 ZMMs.
            while !rows.is_empty() {
                let count = match rows.len() / self.k {
                    1 => 1,
                    2 | 4 => 2,
                    _ => 3,
                };
                let (batch, rest) = rows.split_at(count * self.k);
                let (y, tail) = dest.split_at_mut(count * self.n);
                match count {
                    1 => x86::run::<D, 1>(self, batch, p, y),
                    2 => x86::run::<D, 2>(self, batch, p, y),
                    _ => x86::run::<D, 3>(self, batch, p, y),
                }
                rows = rest;
                dest = tail;
            }
            return out;
        }
        x.chunks_exact(self.k)
            .flat_map(|row| self.scan::<D>(row, p))
            .collect()
    }
}

// Write four digits per u32 to match the four consecutive K entries
// encoded together at each SIMD lane. Centering gives |a| <= 2^(8D-2).
// Thus 0x8080..80 + a always fits D bytes, and subtracting 128 from
// each byte (XOR the high bit) yields signed digits with no lost carry.
#[cfg(any(target_arch = "x86_64", test))]
fn digits<const D: usize, const R: usize>(
    x: &[u64],
    k: usize,
    p: u64,
) -> (Vec<[[u32; D]; R]>, [i128; R]) {
    let bias = 0x8080_8080_8080_8080u64 >> (64 - 8 * D);
    let mut data = vec![[[0u32; D]; R]; k / 4];
    let mut corrections = [0i128; R];
    for (r, row) in x.chunks_exact(k).enumerate() {
        let mut sum = 0i128;
        for (group, four) in data.iter_mut().zip(row.chunks_exact(4)) {
            let words: [u64; 4] = std::array::from_fn(|i| {
                let v = four[i];
                let centered = v as i128 - if v > p / 2 { p as i128 } else { 0 };
                sum += centered;
                ((bias as i128 + centered) as u64) ^ bias
            });
            for b in 0..D {
                group[r][b] = u32::from_le_bytes(words.map(|w| (w >> (8 * b)) as u8));
            }
        }
        corrections[r] = 128 * sum;
    }
    (data, corrections)
}

#[cfg(target_arch = "x86_64")]
mod x86 {
    use super::super::Tile;
    use super::{digits, Matrix};
    use dark_pouw::par::par_map;
    use std::arch::x86_64::*;

    pub(super) fn run<const D: usize, const R: usize>(
        matrix: &Matrix,
        x: &[u64],
        p: u64,
        out: &mut [u64],
    ) {
        let (data, correction) = digits::<D, R>(x, matrix.k, p);
        let tiles = par_map(matrix.tiles.len(), |t| {
            // SAFETY: scan_rows gates all required CPU features. Each weight
            // load reads exactly one [i8;16], with no alignment requirement.
            unsafe { dot(&matrix.tiles[t], &data, &correction, p) }
        });
        for (r, row) in out.chunks_exact_mut(matrix.n).enumerate() {
            for (dst, tile) in row.chunks_exact_mut(16).zip(&tiles) {
                dst.copy_from_slice(&tile[r]);
            }
        }
    }

    #[target_feature(enable = "avx512f,avx512bw,avx512vnni")]
    unsafe fn dot<const D: usize, const R: usize>(
        tile: &Tile,
        data: &[[[u32; D]; R]],
        correction: &[i128; R],
        p: u64,
    ) -> [[u64; 16]; R] {
        let mut acc = [[_mm512_setzero_si512(); D]; R];
        let bias = _mm512_set1_epi8(-128);
        for ((sc, blocks), inputs) in tile
            .groups
            .iter()
            .zip(tile.bits.chunks_exact(32))
            .zip(data.chunks_exact(32))
        {
            let m = _mm512_mullo_epi32(
                _mm512_cvtepu8_epi32(unsafe { _mm_loadu_si128(sc.as_ptr().cast()) }),
                _mm512_set1_epi32(0x01010101),
            );
            let plus = _mm512_add_epi8(bias, m);
            let minus = _mm512_sub_epi8(bias, m);
            for (&[pos, neg], group) in blocks.iter().zip(inputs) {
                let w = _mm512_mask_mov_epi8(_mm512_mask_mov_epi8(bias, pos, plus), neg, minus);
                // |acc| <= 17408*255*128 < 2^30, even for extreme digits.
                for r in 0..R {
                    for b in 0..D {
                        acc[r][b] = _mm512_dpbusd_epi32(
                            acc[r][b],
                            w,
                            _mm512_set1_epi32(group[r][b] as i32),
                        );
                    }
                }
            }
        }
        std::array::from_fn(|r| {
            // SAFETY: __m512i has sixteen i32 lanes with no invalid bit patterns.
            let lanes = acc[r].map(|v| unsafe { std::mem::transmute::<__m512i, [i32; 16]>(v) });
            std::array::from_fn(|j| {
                let mut s = 0i128;
                for lane in lanes.iter().rev() {
                    s = 256 * s + lane[j] as i128;
                }
                (s - correction[r]).rem_euclid(p as i128) as u64
            })
        })
    }
}

#[cfg(test)]
mod tests {
    use super::super::{scalar, Columns};
    use super::*;

    fn check<const D: usize>(p: u64) {
        let (k, n) = (256, 32);
        let m = Matrix::new(Columns {
            k,
            n,
            scales: vec![1.; n],
            tr: (0..k * n)
                .map(|i| match i / k {
                    0 => 1,
                    1 => -1,
                    2 => 0,
                    _ => ((i / 31 + i * 17) % 3) as i8 - 1,
                })
                .collect(),
            groups: (0..k * n / 128)
                .map(|i| [127, 127, 127, 127, 0, 1, 91][i % 7])
                .collect(),
        });
        let x: Vec<u64> = (0..5 * k)
            .map(|i| match i / k {
                0 => p - 1,
                1 => p / 2,
                2 => p / 2 + 1,
                3 => [0, 1, 127, 128, 129, 255, 256, 0x7fff, 0x8000, 0x808080][i % 10],
                _ => (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) % p,
            })
            .collect();
        let expected: Vec<_> = x
            .chunks_exact(k)
            .flat_map(|row| m.tiles.iter().flat_map(move |tile| scalar(tile, row, p)))
            .collect();
        for count in 1..=5 {
            assert_eq!(m.scan_rows::<D>(&x[..k * count], p), &expected[..n * count]);
        }
        // Exercise centering and signed digit encoding on machines without VNNI.
        let (packed, correction) = digits::<D, 5>(&x, k, p);
        for r in 0..5 {
            let mut sum = 0i128;
            for i in 0..k {
                let v = packed[i / 4][r].iter().rev().fold(0i128, |acc, word| {
                    acc * 256 + word.to_le_bytes()[i % 4] as i8 as i128
                });
                assert_eq!(v.rem_euclid(p as i128) as u64, x[r * k + i]);
                sum += v;
            }
            assert_eq!(128 * sum, correction[r]);
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn signed_operand_canary() {
        let vnni = is_x86_feature_detected!("avx512vnni")
            && is_x86_feature_detected!("avx512bw")
            && is_x86_feature_detected!("avx512f");
        if std::env::var_os("REQUIRE_VNNI").is_some() {
            assert!(vnni);
        }
        let (k, n) = (128, 16);
        let mut tr = vec![0; k * n];
        tr[0] = 1;
        tr[k] = -1;
        let m = Matrix::new(Columns {
            k,
            n,
            tr,
            scales: vec![1.; n],
            groups: vec![1; n],
        });
        let p = (1 << 58) - 9 * (1 << 28) + 1;
        for a in [1, p - 1] {
            let mut x = vec![0; k];
            x[0] = a;
            assert_eq!(&m.scan_rows::<8>(&x, p)[..2], &[a, p - a]);
        }
    }

    #[test]
    fn balanced_digits_and_variable_row_tails() {
        check::<4>((1 << 31) - 1);
        check::<8>((1 << 58) - 9 * (1 << 28) + 1);
    }
}
