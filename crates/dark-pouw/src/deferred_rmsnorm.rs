// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Scale-deferred `RMSNorm` across a projection pair, and the exact fused matrix that a single server hop would
//! have to evaluate.
//!
//! `RMSNorm(u) = (u / rms u) * gamma`, the model's rotation `u -> H_1024 (signs * u) / 32` and the next projection
//! are linear except for the scalar `rms u`, so `L (u / r) = L u / r`: [`stage_deferred`] evaluates the linear part
//! on the unnormalized `u = h + y` and divides by `r` afterwards ([`stage_unfused`] is the reference). Both need
//! `u`, hence `y`, before the next projection can start: a client round trip per projection stays unless the
//! server evaluates the product `W_o * (signs, H) * W_next` on the encrypted `a` itself (`DeferredRmsNorm.lean`,
//! `fuse_residual`). [`fused_weight_range`] computes that product exactly over `Z` and reports whether it still
//! fits the `int8` weight range of the PTQ1 pipeline; it does not (see the test), so the second hop is not removed
//! by this identity alone.

/// `sqrt(mean(u^2) + eps)`.
pub fn rms(u: &[f64], eps: f64) -> f64 {
    (u.iter().map(|v| v * v).sum::<f64>() / u.len() as f64 + eps).sqrt()
}

/// `x -> H_block (signs * x) / sqrt(block)` per block, in place (`H` the Sylvester Hadamard matrix).
pub fn rotate(x: &mut [f64], signs: &[i8], block: usize) {
    assert!(block.is_power_of_two() && x.len() % block == 0 && signs.len() == x.len());
    for (v, &s) in x.iter_mut().zip(signs) {
        *v *= s as f64;
    }
    for chunk in x.chunks_exact_mut(block) {
        let mut len = 1;
        while len < block {
            for i in (0..block).step_by(2 * len) {
                for j in i..i + len {
                    let (a, b) = (chunk[j], chunk[j + len]);
                    chunk[j] = a + b;
                    chunk[j + len] = a - b;
                }
            }
            len *= 2;
        }
        let norm = (block as f64).sqrt();
        for v in chunk {
            *v /= norm;
        }
    }
}

/// `v (k) times W (k x n)`.
fn vec_mat(v: &[f64], w: &[f64], n: usize) -> Vec<f64> {
    let mut out = vec![0.0; n];
    for (i, &vi) in v.iter().enumerate() {
        for (o, &wij) in out.iter_mut().zip(&w[i * n..(i + 1) * n]) {
            *o += vi * wij;
        }
    }
    out
}

/// Reference: normalize `u = h + y`, rotate, project.
pub fn stage_unfused(h: &[f64], y: &[f64], gamma: &[f64], signs: &[i8], block: usize, w: &[f64], n: usize, eps: f64) -> Vec<f64> {
    let u: Vec<f64> = h.iter().zip(y).map(|(a, b)| a + b).collect();
    let r = rms(&u, eps);
    let mut z: Vec<f64> = u.iter().zip(gamma).map(|(v, g)| v / r * g).collect();
    rotate(&mut z, signs, block);
    vec_mat(&z, w, n)
}

/// Deferred: rotate and project the unnormalized `gamma * u`, then divide by the scalar `rms u`.
pub fn stage_deferred(h: &[f64], y: &[f64], gamma: &[f64], signs: &[i8], block: usize, w: &[f64], n: usize, eps: f64) -> Vec<f64> {
    let u: Vec<f64> = h.iter().zip(y).map(|(a, b)| a + b).collect();
    let r = rms(&u, eps);
    let mut z: Vec<f64> = u.iter().zip(gamma).map(|(v, g)| v * g).collect();
    rotate(&mut z, signs, block);
    vec_mat(&z, w, n).into_iter().map(|v| v / r).collect()
}

/// Unnormalized integer rotation `x -> H_block (signs * x)` (exact in `i64`).
pub fn rotate_int(x: &mut [i64], signs: &[i8], block: usize) {
    assert!(block.is_power_of_two() && x.len() % block == 0 && signs.len() == x.len());
    for (v, &s) in x.iter_mut().zip(signs) {
        *v *= s as i64;
    }
    for chunk in x.chunks_exact_mut(block) {
        let mut len = 1;
        while len < block {
            for i in (0..block).step_by(2 * len) {
                for j in i..i + len {
                    let (a, b) = (chunk[j], chunk[j + len]);
                    chunk[j] = a + b;
                    chunk[j + len] = a - b;
                }
            }
            len *= 2;
        }
    }
}

/// Entry ranges of the fused matrix `W_o (signs, H) W_next`, exact over `Z`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FusedRange {
    /// `max |W_o (signs, H)|`: the rotated first projection.
    pub max_rotated: u64,
    /// `max |W_o (signs, H) W_next|`.
    pub max_fused: u64,
    /// Both fit `int8` (`|w| <= 127`).
    pub fits_i8: bool,
}

/// `fused = (W_o (signs, H)) W_next` for `W_o` of `k_o x d` and `W_next` of `d x n` (row-major), without `gamma` and
/// without the `1 / sqrt(block)` factor, both of which are scalings. Returns the product and its ranges.
pub fn fused_weight_range(w_o: &[i32], k_o: usize, d: usize, w_next: &[i32], n: usize, signs: &[i8], block: usize) -> (Vec<i64>, FusedRange) {
    assert_eq!(w_o.len(), k_o * d);
    assert_eq!(w_next.len(), d * n);
    let mut rotated = vec![0i64; k_o * d];
    for (r, row) in rotated.chunks_exact_mut(d).enumerate() {
        for (c, v) in row.iter_mut().enumerate() {
            *v = w_o[r * d + c] as i64;
        }
        rotate_int(row, signs, block);
    }
    let mut fused = vec![0i64; k_o * n];
    for r in 0..k_o {
        for (c, &rv) in rotated[r * d..(r + 1) * d].iter().enumerate() {
            for j in 0..n {
                fused[r * n + j] += rv * w_next[c * n + j] as i64;
            }
        }
    }
    let max_rotated = rotated.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    let max_fused = fused.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    (fused, FusedRange { max_rotated, max_fused, fits_i8: max_rotated <= 127 && max_fused <= 127 })
}

/// Client round trips per layer: one per projection, `4` unfused; a fused projection pair removes `2`.
pub fn hops_per_layer(fused_pairs: usize) -> usize {
    4usize.saturating_sub(2 * fused_pairs)
}

#[cfg(test)]
mod tests {
    use super::*;
    use hfhss_benches::SplitMix64;

    fn rand_f(rng: &mut SplitMix64, n: usize) -> Vec<f64> {
        (0..n).map(|_| (rng.next_u64() % 2_000_001) as f64 / 1e6 - 1.0).collect()
    }

    fn rand_signs(rng: &mut SplitMix64, n: usize) -> Vec<i8> {
        (0..n).map(|_| if rng.next_u64() & 1 == 0 { 1 } else { -1 }).collect()
    }

    fn ternary(rng: &mut SplitMix64, n: usize, scale: i32) -> Vec<i32> {
        (0..n).map(|_| (rng.next_u64() % 3) as i32 - 1).map(|v| v * scale).collect()
    }

    #[test]
    fn deferred_equals_unfused_to_machine_precision() {
        let mut rng = SplitMix64::new(5);
        for (d, block, n) in [(16usize, 8usize, 5usize), (1024, 1024, 9), (2048, 1024, 7)] {
            let (h, y, gamma) = (rand_f(&mut rng, d), rand_f(&mut rng, d), rand_f(&mut rng, d));
            let signs = rand_signs(&mut rng, d);
            let w = rand_f(&mut rng, d * n);
            let a = stage_unfused(&h, &y, &gamma, &signs, block, &w, n, 1e-6);
            let b = stage_deferred(&h, &y, &gamma, &signs, block, &w, n, 1e-6);
            let scale = a.iter().fold(0.0f64, |m, v| m.max(v.abs()));
            let err = a.iter().zip(&b).fold(0.0f64, |m, (x, y)| m.max((x - y).abs()));
            assert!(err <= 1e-13 * scale.max(1.0), "d={d}: {err} vs {scale}");
        }
    }

    /// The linear part is exactly homogeneous over `Z`.
    #[test]
    fn integer_rotation_is_exactly_homogeneous_and_linear() {
        let mut rng = SplitMix64::new(7);
        let d = 64;
        let signs = rand_signs(&mut rng, d);
        let u: Vec<i64> = (0..d).map(|_| (rng.next_u64() % 2001) as i64 - 1000).collect();
        let v: Vec<i64> = (0..d).map(|_| (rng.next_u64() % 2001) as i64 - 1000).collect();
        let c = 37i64;
        let (mut cu, mut su, mut sv, mut uv) = (u.iter().map(|x| c * x).collect::<Vec<_>>(), u.clone(), v.clone(), u.iter().zip(&v).map(|(a, b)| a + b).collect::<Vec<_>>());
        rotate_int(&mut cu, &signs, 16);
        rotate_int(&mut su, &signs, 16);
        rotate_int(&mut sv, &signs, 16);
        rotate_int(&mut uv, &signs, 16);
        assert!(cu.iter().zip(&su).all(|(a, b)| *a == c * b));
        assert!(uv.iter().zip(su.iter().zip(&sv)).all(|(a, (b, c))| *a == b + c));
    }

    /// The fused matrix equals the two-stage evaluation exactly, and is far outside `int8`: one server hop for
    /// `o_proj -> rotation -> next` would need a wider weight type than the PTQ1 pipeline has.
    #[test]
    fn fused_matrix_is_exact_and_leaves_int8() {
        let mut rng = SplitMix64::new(11);
        let (k_o, d, n, block) = (48usize, 64usize, 6usize, 16usize);
        let signs = rand_signs(&mut rng, d);
        let w_o = ternary(&mut rng, k_o * d, 12);
        let w_n = ternary(&mut rng, d * n, 12);
        let (fused, range) = fused_weight_range(&w_o, k_o, d, &w_n, n, &signs, block);
        let a: Vec<i64> = (0..k_o).map(|_| (rng.next_u64() % 201) as i64 - 100).collect();
        // two stages
        let mut y = vec![0i64; d];
        for (r, &av) in a.iter().enumerate() {
            for c in 0..d {
                y[c] += av * w_o[r * d + c] as i64;
            }
        }
        rotate_int(&mut y, &signs, block);
        let mut want = vec![0i64; n];
        for (c, &yv) in y.iter().enumerate() {
            for j in 0..n {
                want[j] += yv * w_n[c * n + j] as i64;
            }
        }
        let got: Vec<i64> = (0..n).map(|j| (0..k_o).map(|r| a[r] * fused[r * n + j]).sum()).collect();
        assert_eq!(got, want);
        assert!(!range.fits_i8, "{range:?}");
    }

    #[test]
    fn production_width_fused_range() {
        let mut rng = SplitMix64::new(13);
        let (k_o, d, n) = (64usize, 1024usize, 8usize);
        let signs = rand_signs(&mut rng, d);
        let w_o = ternary(&mut rng, k_o * d, 12);
        let w_n = ternary(&mut rng, d * n, 12);
        let (_f, range) = fused_weight_range(&w_o, k_o, d, &w_n, n, &signs, 1024);
        assert!(range.max_rotated > 127 && range.max_fused > 127 * 127, "{range:?}");
        assert_eq!(hops_per_layer(0), 4);
        assert_eq!(hops_per_layer(1), 2);
    }
}
