//! Evaluate complete cosets in cache. The high bits of a lookup index select the
//! coset, while the low bits follow the ordinary butterfly permutation.
use super::{GF2_64, fft_pass, par};

type Twiddles = [[GF2_64; 256]; 4];

/// An FFT of 2^m coefficients on 2^d points has 2^(d-m) independent cosets.
/// At layer s an output offset u·2^m + i uses twiddle index
/// u·2^(m-s-1) + (i mod 2^m) / 2^(s+1). The two terms have disjoint
/// bits. The twiddles are affine in those bits, so the contribution of u
/// can be absorbed into the constant term of the first byte table.
///
/// Keep a SIMD run of cosets in a tile, so even the first layer can run
/// the grouped kernel. Only the final tile is written to the large vector.
pub(super) fn transform(coeffs: &[GF2_64], d: usize, luts: &[Twiddles]) -> Vec<GF2_64> {
    let m = coeffs.len().trailing_zeros() as usize;
    let lanes = crate::clmul::additive_fft_group_lanes();
    let bits = m + lanes.trailing_zeros() as usize;
    let size = 1 << bits;
    assert!(m > 3 && bits <= d && d <= 32 && lanes.is_power_of_two());
    let seed: Vec<_> = coeffs.iter().flat_map(|&v| core::iter::repeat_n(v, lanes)).collect();
    par::fill_vec_aligned(1 << d, GF2_64::ZERO, size, 1, |off, part| {
        let mut local = luts[..m].to_vec();
        let mut a = vec![GF2_64::ZERO; size];
        let mut b = vec![GF2_64::ZERO; size];
        for (idx, out) in part.chunks_exact_mut(size).enumerate() {
            let base = off + idx * size;
            for (s, (layer, original)) in local.iter_mut().zip(luts).enumerate() {
                let j = ((base >> (s + 1)) as u32).to_le_bytes();
                let delta = original[0][j[0] as usize] ^ original[0][0]
                    ^ original[1][j[1] as usize] ^ original[2][j[2] as usize] ^ original[3][j[3] as usize];
                for (slot, &v) in layer[0].iter_mut().zip(&original[0]) {
                    *slot = v ^ delta;
                }
            }
            let mut s = m;
            while s > 3 {
                fft_pass(if s == m { &seed } else { &a }, &mut b, 0, bits, s, 3, &local, None);
                core::mem::swap(&mut a, &mut b);
                s -= 3;
            }
            fft_pass(&a, out, 0, bits, s, s, &local, None);
        }
    })
}

#[cfg(test)]
mod tests {
    use super::super::{GF2_64, Subspaces, additive_fft};

    /// Compare every evaluation, including transitions between tiles. Build
    /// the reference using scalar twiddles and the global layer permutation.
    #[test]
    fn tiled_matches_scalar_on_shifted_and_unshifted_domains() {
        for (m, r, offset) in [(11, 5, 0), (12, 5, 1 << 17), (13, 4, 0x8f_12ad), (14, 4, 1 << 18)] {
            let d = m + r;
            let subs = Subspaces::on_coset(d, m, GF2_64(offset));
            let coeffs: Vec<_> = (0..1u64 << m)
                .map(|i| GF2_64(i.wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_right(i as u32)))
                .collect();
            let mut cur: Vec<_> = (0..1 << d).map(|i: usize| coeffs[i >> r]).collect();
            let mut next = cur.clone();
            for s in (0..m).rev() {
                let half = 1 << (d - s - 1);
                for (src, dst) in cur.chunks_exact(2 * half).zip(next.chunks_exact_mut(2 * half)) {
                    for j in 0..half {
                        let v = src[half + j];
                        dst[2 * j] = src[j] ^ (subs.twiddle(s, j) * v);
                        dst[2 * j + 1] = dst[2 * j] ^ v;
                    }
                }
                core::mem::swap(&mut cur, &mut next);
            }
            assert_eq!(additive_fft(&coeffs, d, &subs), cur, "m={m} r={r}");
        }
    }
}
