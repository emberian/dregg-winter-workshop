// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Negacyclic NTT over `Z_Q_STREAM[X] / (X^2048 + 1)`.
//!
//! `Q_STREAM = 1 mod 16384`, so the ring has a primitive `4096`-th root of unity and negacyclic
//! products are computed directly in `Z_Q`.
//!
//! Dispatches to runtime-detected AVX2 (`x86_64`) / NEON (`aarch64`) 62-bit Shoup butterflies
//! (vectorized across all stages including `half == 2` and `half == 1`) and 4-mul Proth-58
//! pointwise kernels, with a portable scalar fallback.

use std::sync::{Arc, OnceLock};

use dark_pouw::stream_reinspire::ntt_q_simd::{
    self, NttQTables,
};

/// Ring degree of the `Everyday80` `StreamReinsPIRe` profile.
pub const RING_N: usize = 2048;

#[inline]
fn tables() -> &'static NttQTables {
    static T: OnceLock<Arc<NttQTables>> = OnceLock::new();
    T.get_or_init(|| NttQTables::for_degree(RING_N))
}

/// Coefficients (natural order) to evaluations (bit-reversed order). `a` must be canonical.
pub fn forward(a: &mut [u64]) {
    assert_eq!(a.len(), RING_N);
    ntt_q_simd::forward_bitrev(a, tables());
}

/// Inverse of [`forward`].
pub fn inverse(a: &mut [u64]) {
    assert_eq!(a.len(), RING_N);
    ntt_q_simd::inverse_bitrev_scaled(a, tables());
}

pub fn transformed(p: &[u64]) -> Vec<u64> {
    let mut v = p.to_vec();
    forward(&mut v);
    v
}

/// `INTT(a * s)`: one ring product from NTT-domain operands.
pub fn mul_inverse(a: &[u64], s: &[u64]) -> Vec<u64> {
    assert_eq!(a.len(), RING_N);
    assert_eq!(s.len(), RING_N);
    let mut out = vec![0u64; RING_N];
    ntt_q_simd::pointwise_mul_q(a, s, &mut out);
    inverse(&mut out);
    out
}

/// `inverse(a1 .* s1 + a2 .* s2)` for operands already in the transform domain.
pub fn dot2_inverse(a1: &[u64], s1: &[u64], a2: &[u64], s2: &[u64]) -> Vec<u64> {
    assert_eq!(a1.len(), RING_N);
    assert_eq!(s1.len(), RING_N);
    assert_eq!(a2.len(), RING_N);
    assert_eq!(s2.len(), RING_N);
    let mut out = vec![0u64; RING_N];
    ntt_q_simd::pointwise_dot2_q(a1, s1, a2, s2, &mut out);
    inverse(&mut out);
    out
}

/// The negacyclic product `a * b mod (X^N + 1, Q)`.
pub fn ring_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    let mut fa = transformed(a);
    let fb = transformed(b);
    let mut out = vec![0u64; RING_N];
    ntt_q_simd::pointwise_mul_q(&fa, &fb, &mut out);
    inverse(&mut out);
    fa.clear();
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_pouw::stream_reinspire::{ring_mul_naive, Q_STREAM};
    use sha2::{Digest, Sha256};

    fn seeded_words(seed: &[u8]) -> impl FnMut() -> u64 {
        let mut h = Sha256::new();
        h.update(seed);
        let key: [u8; 32] = h.finalize().into();
        let mut ctr = 0u64;
        let mut block = [0u8; 32];
        let mut pos = 32usize;
        move || {
            if pos >= 32 {
                let mut h = Sha256::new();
                h.update(key);
                h.update(ctr.to_le_bytes());
                block = h.finalize().into();
                ctr += 1;
                pos = 0;
            }
            let word = u64::from_le_bytes(block[pos..pos + 8].try_into().expect("8"));
            pos += 8;
            word
        }
    }

    fn poly(seed: &[u8]) -> Vec<u64> {
        let mut next = seeded_words(seed);
        (0..RING_N).map(|_| next() % Q_STREAM).collect()
    }

    #[inline(always)]
    fn scalar_add_q(a: u64, b: u64) -> u64 {
        let s = a.wrapping_add(b);
        if s >= Q_STREAM { s.wrapping_sub(Q_STREAM) } else { s }
    }

    #[inline(always)]
    fn scalar_sub_q(a: u64, b: u64) -> u64 {
        if a >= b { a.wrapping_sub(b) } else { a.wrapping_add(Q_STREAM).wrapping_sub(b) }
    }

    #[inline(always)]
    fn scalar_mul_q(a: u64, b: u64) -> u64 {
        ((a as u128 * b as u128) % Q_STREAM as u128) as u64
    }

    #[inline(always)]
    fn scalar_mul_shoup(a: u64, w: u64, ws64: u64) -> u64 {
        let hi = ((a as u128).wrapping_mul(ws64 as u128) >> 64) as u64;
        let r = a.wrapping_mul(w).wrapping_sub(hi.wrapping_mul(Q_STREAM));
        if r >= Q_STREAM { r.wrapping_sub(Q_STREAM) } else { r }
    }

    fn scalar_ref_tables() -> (Vec<(u64, u64)>, Vec<(u64, u64)>, (u64, u64)) {
        let t = tables();
        let sh64 = |w: u64| (w, (((w as u128) << 64) / Q_STREAM as u128) as u64);
        let fwd = t.fwd_tw.iter().map(|&(w, _)| sh64(w)).collect();
        let inv = t.inv_tw.iter().map(|&(w, _)| sh64(w)).collect();
        let n_inv = sh64(t.n_inv.0);
        (fwd, inv, n_inv)
    }

    fn scalar_ref_forward(a: &mut [u64], fwd: &[(u64, u64)]) {
        let mut half = RING_N;
        let mut m = 1;
        while m < RING_N {
            half /= 2;
            for i in 0..m {
                let (w, ws) = fwd[m + i];
                let (lo, hi) = a[2 * i * half..2 * (i + 1) * half].split_at_mut(half);
                for (x, y) in lo.iter_mut().zip(hi) {
                    let v = scalar_mul_shoup(*y, w, ws);
                    *y = scalar_sub_q(*x, v);
                    *x = scalar_add_q(*x, v);
                }
            }
            m *= 2;
        }
    }

    fn scalar_ref_inverse(a: &mut [u64], inv: &[(u64, u64)], n_inv: (u64, u64)) {
        let mut half = 1;
        let mut m = RING_N;
        while m > 1 {
            m /= 2;
            for i in 0..m {
                let (w, ws) = inv[m + i];
                let (lo, hi) = a[2 * i * half..2 * (i + 1) * half].split_at_mut(half);
                for (x, y) in lo.iter_mut().zip(hi) {
                    let u = *x;
                    *x = scalar_add_q(u, *y);
                    *y = scalar_mul_shoup(scalar_sub_q(u, *y), w, ws);
                }
            }
            half *= 2;
        }
        let (ni, nis) = n_inv;
        for x in a.iter_mut() {
            *x = scalar_mul_shoup(*x, ni, nis);
        }
    }

    #[test]
    fn ntt_product_equals_schoolbook() {
        for k in 0..3u8 {
            let (a, b) = (poly(&[1, k]), poly(&[2, k]));
            assert_eq!(ring_mul(&a, &b), ring_mul_naive(&a, &b));
        }
        let max = vec![Q_STREAM - 1; RING_N];
        assert_eq!(ring_mul(&max, &max), ring_mul_naive(&max, &max));
        let a = poly(b"roundtrip");
        let mut b = transformed(&a);
        inverse(&mut b);
        assert_eq!(a, b);
    }

    #[test]
    fn ntt_q_simd_1000_random_polys_bit_exact_parity_vs_scalar() {
        let (fwd_tw, inv_tw, n_inv) = scalar_ref_tables();

        // Edge cases: zeros, max residues, alternating extremes, single impulses.
        let edges: Vec<Vec<u64>> = vec![
            vec![0u64; RING_N],
            vec![1u64; RING_N],
            vec![Q_STREAM - 1; RING_N],
            (0..RING_N).map(|i| if i & 1 == 0 { 0 } else { Q_STREAM - 1 }).collect(),
            (0..RING_N).map(|i| if i == 0 { Q_STREAM - 1 } else { 0 }).collect(),
            (0..RING_N).map(|i| if i == RING_N - 1 { Q_STREAM - 1 } else { 1 }).collect(),
        ];
        for (idx, e) in edges.iter().enumerate() {
            let mut got_f = e.clone();
            let mut ref_f = e.clone();
            forward(&mut got_f);
            scalar_ref_forward(&mut ref_f, &fwd_tw);
            assert_eq!(got_f, ref_f, "edge {idx} forward mismatch");

            let mut got_i = got_f.clone();
            let mut ref_i = ref_f.clone();
            inverse(&mut got_i);
            scalar_ref_inverse(&mut ref_i, &inv_tw, n_inv);
            assert_eq!(got_i, ref_i, "edge {idx} inverse mismatch");
            assert_eq!(&got_i, e, "edge {idx} roundtrip mismatch");
        }

        // 1,000 random polynomials: forward, inverse, mul_inverse, dot2_inverse parity!
        let mut next = seeded_words(b"ntt-q-simd-1000-parity-v1");
        let mut a1 = vec![0u64; RING_N];
        let mut s1 = vec![0u64; RING_N];
        let mut a2 = vec![0u64; RING_N];
        let mut s2 = vec![0u64; RING_N];
        for iter in 0..1000usize {
            for i in 0..RING_N {
                a1[i] = next() % Q_STREAM;
            }
            let mut got_f = a1.clone();
            let mut ref_f = a1.clone();
            forward(&mut got_f);
            scalar_ref_forward(&mut ref_f, &fwd_tw);
            assert_eq!(got_f, ref_f, "iter {iter} forward mismatch");

            let mut got_i = got_f.clone();
            let mut ref_i = ref_f.clone();
            inverse(&mut got_i);
            scalar_ref_inverse(&mut ref_i, &inv_tw, n_inv);
            assert_eq!(got_i, ref_i, "iter {iter} inverse mismatch");
            assert_eq!(got_i, a1, "iter {iter} roundtrip mismatch");

            if iter < 250 {
                for i in 0..RING_N {
                    s1[i] = next() % Q_STREAM;
                    a2[i] = next() % Q_STREAM;
                    s2[i] = next() % Q_STREAM;
                }
                let got_m = mul_inverse(&got_f, &s1);
                let mut ref_m: Vec<u64> = (0..RING_N).map(|i| scalar_mul_q(ref_f[i], s1[i])).collect();
                scalar_ref_inverse(&mut ref_m, &inv_tw, n_inv);
                assert_eq!(got_m, ref_m, "iter {iter} mul_inverse mismatch");

                let got_d2 = dot2_inverse(&got_f, &s1, &a2, &s2);
                let mut ref_d2: Vec<u64> = (0..RING_N)
                    .map(|i| scalar_add_q(scalar_mul_q(ref_f[i], s1[i]), scalar_mul_q(a2[i], s2[i])))
                    .collect();
                scalar_ref_inverse(&mut ref_d2, &inv_tw, n_inv);
                assert_eq!(got_d2, ref_d2, "iter {iter} dot2_inverse mismatch");
            }
        }
    }

    #[test]
    fn ntt_q_simd_vs_scalar_microbench() {
        let (fwd_tw, inv_tw, n_inv) = scalar_ref_tables();
        let a1 = poly(b"bench-a1");
        let s1 = poly(b"bench-s1");
        let a2 = poly(b"bench-a2");
        let s2 = poly(b"bench-s2");
        let iters = 2000usize;

        let mut buf = a1.clone();
        for _ in 0..200 {
            forward(&mut buf);
            inverse(&mut buf);
        }

        let t0 = std::time::Instant::now();
        for _ in 0..iters {
            scalar_ref_forward(&mut buf, &fwd_tw);
            std::hint::black_box(&buf);
        }
        let fwd_sc_us = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;

        let t0 = std::time::Instant::now();
        for _ in 0..iters {
            forward(&mut buf);
            std::hint::black_box(&buf);
        }
        let fwd_simd_us = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;

        let t0 = std::time::Instant::now();
        for _ in 0..iters {
            scalar_ref_inverse(&mut buf, &inv_tw, n_inv);
            std::hint::black_box(&buf);
        }
        let inv_sc_us = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;

        let t0 = std::time::Instant::now();
        for _ in 0..iters {
            inverse(&mut buf);
            std::hint::black_box(&buf);
        }
        let inv_simd_us = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;

        let t0 = std::time::Instant::now();
        for _ in 0..iters {
            let mut out: Vec<u64> = (0..RING_N)
                .map(|i| scalar_add_q(scalar_mul_q(a1[i], s1[i]), scalar_mul_q(a2[i], s2[i])))
                .collect();
            scalar_ref_inverse(&mut out, &inv_tw, n_inv);
            std::hint::black_box(out);
        }
        let dot2_sc_us = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;

        let t0 = std::time::Instant::now();
        for _ in 0..iters {
            std::hint::black_box(dot2_inverse(&a1, &s1, &a2, &s2));
        }
        let dot2_simd_us = t0.elapsed().as_secs_f64() * 1e6 / iters as f64;

        eprintln!(
            "[bench ntt_q N=2048] fwd: {fwd_sc_us:.2} us -> {fwd_simd_us:.2} us ({:.2}x) | inv: {inv_sc_us:.2} us -> {inv_simd_us:.2} us ({:.2}x) | dot2_inverse: {dot2_sc_us:.2} us -> {dot2_simd_us:.2} us ({:.2}x)",
            fwd_sc_us / fwd_simd_us,
            inv_sc_us / inv_simd_us,
            dot2_sc_us / dot2_simd_us,
        );
    }
}
