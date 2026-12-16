// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Public formation of F_j = sum_b a_b * sum_i w[32*b+i,j] X^(-i).
//! In the coefficient domain this is a bank of short cross-correlations:
//! F_j[t] = sum_{b,i} w[32*b+i,j] a_b[t+i], extending a_b[t+n] = -a_b[t].
//! Compute 32 columns together using unsigned-byte x signed-byte dot products,
//! then fold coefficients directly. The fallback uses natural-order NTT slots.

use super::*;

pub(super) struct Inputs {
    method: Method,
}

enum Method {
    Ntt(Vec<ntt_q_simd::ShoupPoly>),
    #[cfg(target_arch = "x86_64")]
    Dot(Vec<Windows>),
}

impl Inputs {
    pub(super) fn new(
        ntt: &NttQ,
        cfg: &BsgsSubringConfig,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
    ) -> Self {
        let count = w.k.div_ceil(cfg.d_feat);
        let expand = |b| expand_bsgs_a_block(seed, cfg, layer, b);
        #[cfg(target_arch = "x86_64")]
        if cfg.d_feat == 32
            && w.k > 0
            && w.k <= 17_408
            && w.k % 32 == 0
            && w.n % 32 == 0
            && is_x86_feature_detected!("avx512f")
            && is_x86_feature_detected!("avx512vnni")
        {
            return Self {
                method: Method::Dot(par_map(count, |b| windows(&expand(b)))),
            };
        }
        let polys = par_map(count, |b| {
            let mut a = expand(b);
            ntt.fwd(&mut a);
            ntt_q_simd::ShoupPoly::from_canonical(&a)
        });
        Self {
            method: Method::Ntt(polys),
        }
    }

    pub(super) fn correlated(&self) -> bool {
        !matches!(self.method, Method::Ntt(_))
    }

    pub(super) fn columns(
        &self,
        ntt: &NttQ,
        w: &IntWeight,
        c0: usize,
        d_feat: usize,
    ) -> Vec<Vec<u64>> {
        match &self.method {
            Method::Ntt(polys) => reference(ntt, w, c0, d_feat, polys),
            #[cfg(target_arch = "x86_64")]
            Method::Dot(a) => {
                // SAFETY: Inputs::new constructs Dot only with both ISA features.
                assert_eq!(d_feat, 32);
                unsafe { correlate(a, w, c0, ntt.n) }
            }
        }
    }
}

fn reference(
    ntt: &NttQ,
    w: &IntWeight,
    c0: usize,
    d_feat: usize,
    a_hat: &[ntt_q_simd::ShoupPoly],
) -> Vec<Vec<u64>> {
    let n = ntt.n;
    let mut cols = vec![vec![0u64; n]; d_feat.min(w.n - c0)];
    let mut poly = vec![0u64; n];
    for (j, acc) in cols.iter_mut().enumerate() {
        for (b, a) in a_hat.iter().enumerate() {
            poly.fill(0);
            let k0 = b * d_feat;
            for i in 0..d_feat.min(w.k - k0) {
                let v = w.w[(k0 + i) * w.n + c0 + j] as i64;
                if i == 0 {
                    poly[0] = res_small(v);
                } else {
                    poly[n - i] = res_small(-v);
                }
            }
            ntt.fwd(&mut poly);
            ntt_q_simd::pointwise_mul_shoup_acc_lazy(acc, &poly, &a.w, &a.ws62);
        }
        for x in acc {
            *x = red_q(*x);
        }
    }
    cols
}

// One [u32; 8] holds all eight byte planes of four consecutive A coefficients.
// Group starting positions by t mod 4: the eight words needed for a length-32
// window are consecutive. Windows at t and t+4 thus share seven words.
#[cfg(any(test, target_arch = "x86_64"))]
type Windows = Vec<[u32; 8]>;

#[cfg(any(test, target_arch = "x86_64"))]
fn windows(a: &[u64]) -> Windows {
    let n = a.len();
    let stride = n / 4 + 7;
    let mut table = vec![[0; 8]; 4 * stride];
    for (index, planes) in table.iter_mut().enumerate() {
        let t = index / stride + 4 * (index % stride);
        for i in 0..4 {
            let u = t + i;
            let val = if u < n { a[u] } else { negq(a[u - n]) };
            for (dst, digit) in planes.iter_mut().zip(val.to_le_bytes()) {
                *dst |= (digit as u32) << (8 * i);
            }
        }
    }
    table
}

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx512f,avx512vnni")]
unsafe fn correlate(a: &[Windows], w: &IntWeight, c0: usize, n: usize) -> Vec<Vec<u64>> {
    use std::arch::x86_64::*;
    assert!(w.k <= 17_408 && w.k == a.len() * 32 && c0 + 32 <= w.n);
    // Each signed dot-product lane covers at most 17408 * 255 * 128 < 2^30.
    // A 32-column group occupies two vectors per four input coordinates.
    let mut packed = vec![[0i8; 128]; w.k / 4];
    for (k4, dst) in packed.iter_mut().enumerate() {
        for i in 0..4 {
            let base = (4 * k4 + i) * w.n + c0;
            for (j, &v) in w.w[base..base + 32].iter().enumerate() {
                dst[4 * j + i] = v;
            }
        }
    }
    let mut cols = vec![vec![0u64; n]; 32];
    let stride = n / 4 + 7;
    // At K=17408, visit the eight-word sliding windows in order: advancing
    // by four coefficients retains seven of eight words in each bank.
    for step in 0..n {
        let t = if w.k == 17408 {
            step / (n / 4) + 4 * (step % (n / 4))
        } else {
            step
        };
        let offset = (t % 4) * stride + t / 4;
        let mut lo = [_mm512_setzero_si512(); 8];
        let mut hi = [_mm512_setzero_si512(); 8];
        for (b, tile) in a.iter().zip(packed.chunks_exact(8)) {
            for (digits, weights) in b[offset..offset + 8].iter().zip(tile) {
                // SAFETY: each [i8;128] contains two complete vectors. No
                // alignment is required by the unaligned load intrinsics.
                let (left, right) = unsafe {
                    (
                        _mm512_loadu_si512(weights.as_ptr().cast()),
                        _mm512_loadu_si512(weights.as_ptr().add(64).cast()),
                    )
                };
                for d in 0..8 {
                    let x = _mm512_set1_epi32(digits[d] as i32);
                    lo[d] = _mm512_dpbusd_epi32(lo[d], x, left);
                    hi[d] = _mm512_dpbusd_epi32(hi[d], x, right);
                }
            }
        }
        for (half, acc) in [lo, hi].into_iter().enumerate() {
            // SAFETY: a 512-bit register is exactly 16 i32 lanes.
            let lanes = acc.map(|v| unsafe { std::mem::transmute::<__m512i, [i32; 16]>(v) });
            for j in 0..16 {
                // Recombined magnitude <= 17408 * 128 * (q-1) < 2^80.
                let mut value = 0i128;
                for limb in lanes.iter().rev() {
                    value = value * 256 + limb[j] as i128;
                }
                cols[16 * half + j][t] = reduce_i128_q(value);
            }
        }
    }
    cols
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn negacyclic_windows_match_every_offset() {
        let a: Vec<_> = (0..2048u64).map(|i| i * (Q_STREAM / 2048)).collect();
        let packed = windows(&a);
        for t in 0..a.len() {
            let offset = t % 4 * (a.len() / 4 + 7) + t / 4;
            for i in 0..32 {
                let digits = packed[offset + i / 4].map(|x| (x >> (8 * (i % 4))) as u8);
                let index = t + i;
                let expected = if index < a.len() {
                    a[index]
                } else {
                    negq(a[index - a.len()])
                };
                assert_eq!(u64::from_le_bytes(digits), expected);
            }
        }
    }

    #[test]
    fn compile_spectra_equal_sparse_ntt() {
        // Full and partial tiles, nonzero column offset, bounds, both ring sizes.
        // On VNNI hosts the first full-width cases select the vector path.
        for cfg in [
            BsgsSubringConfig::everyday80(),
            BsgsSubringConfig::standard128(),
        ] {
            let ntt = NttQ::for_degree(cfg.n);
            for (k, columns) in [(64, 64), (67, 35), (17408, 32)] {
                let w = IntWeight::from_integers(
                    k,
                    columns,
                    (0..k * columns)
                        .map(|i| match i % 32 {
                            0 => 127,
                            1 => -127,
                            _ => (((i * 73 + i / 47) % 255) as i16 - 127) as i8,
                        })
                        .collect(),
                )
                .unwrap();
                let seed = [0xa5; 32];
                let plan = Inputs::new(&ntt, &cfg, &seed, 13, &w);
                let baseline: Vec<_> = (0..k.div_ceil(32))
                    .map(|b| {
                        let mut a = expand_bsgs_a_block(&seed, &cfg, 13, b);
                        ntt.fwd(&mut a);
                        ntt_q_simd::ShoupPoly::from_canonical(&a)
                    })
                    .collect();
                for c0 in (0..columns).step_by(32) {
                    let mut got = plan.columns(&ntt, &w, c0, 32);
                    if plan.correlated() {
                        for col in &mut got {
                            ntt.fwd(col);
                        }
                    }
                    let expected = reference(&ntt, &w, c0, 32, &baseline);
                    assert_eq!(got, expected);
                }
            }
        }
    }
}
