// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Negacyclic NTT over `Z_Q_STREAM[X] / (X^2048 + 1)`.
//!
//! `Q_STREAM = 1 mod 16384`, so the ring has a primitive `4096`-th root of unity and products are
//! computed directly in `Z_Q`. A shard keeps `NTT(s^(v))`, `NTT(tau_{-1}(s^(v)))` and `NTT(A_1)`,
//! `NTT(A_2)`, so one unmask is `2 N` pointwise products and one inverse transform.

use std::sync::OnceLock;

use dark_pouw::stream_reinspire::Q_STREAM;

use crate::enclave_quorum::RING_N;

#[inline(always)]
fn add_q(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q_STREAM { s - Q_STREAM } else { s }
}

#[inline(always)]
fn sub_q(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + Q_STREAM - b }
}

#[inline(always)]
fn mul_q(a: u64, b: u64) -> u64 {
    (a as u128 * b as u128 % Q_STREAM as u128) as u64
}

/// `a * w mod Q` with the precomputed Shoup quotient `w' = floor(w 2^64 / Q)`.
#[inline(always)]
fn mul_shoup(a: u64, w: u64, w_shoup: u64) -> u64 {
    let hi = ((a as u128 * w_shoup as u128) >> 64) as u64;
    let r = a.wrapping_mul(w).wrapping_sub(hi.wrapping_mul(Q_STREAM));
    if r >= Q_STREAM { r - Q_STREAM } else { r }
}

fn pow_q(mut b: u64, mut e: u64) -> u64 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = mul_q(r, b);
        }
        b = mul_q(b, b);
        e >>= 1;
    }
    r
}

struct Tables {
    /// `psi^bitrev(i)` and its Shoup quotient.
    fwd: Vec<(u64, u64)>,
    /// `psi^-bitrev(i)` and its Shoup quotient.
    inv: Vec<(u64, u64)>,
    n_inv: (u64, u64),
}

fn shoup(w: u64) -> (u64, u64) {
    (w, (((w as u128) << 64) / Q_STREAM as u128) as u64)
}

fn tables() -> &'static Tables {
    static T: OnceLock<Tables> = OnceLock::new();
    T.get_or_init(|| {
        let n = RING_N as u64;
        let psi = (2u64..)
            .map(|g| pow_q(g, (Q_STREAM - 1) / (2 * n)))
            .find(|&p| pow_q(p, n) == Q_STREAM - 1)
            .expect("Q_STREAM = 1 mod 4096");
        let psi_inv = pow_q(psi, Q_STREAM - 2);
        let bits = RING_N.trailing_zeros();
        let table = |root: u64| {
            (0..RING_N)
                .map(|i| shoup(pow_q(root, (i.reverse_bits() >> (usize::BITS - bits)) as u64)))
                .collect()
        };
        Tables { fwd: table(psi), inv: table(psi_inv), n_inv: shoup(pow_q(n, Q_STREAM - 2)) }
    })
}

/// Coefficients (natural order) to evaluations (bit-reversed order). `a` must be canonical.
pub fn forward(a: &mut [u64]) {
    assert_eq!(a.len(), RING_N);
    let t = tables();
    let mut half = RING_N;
    let mut m = 1;
    while m < RING_N {
        half /= 2;
        for i in 0..m {
            let (w, ws) = t.fwd[m + i];
            let (lo, hi) = a[2 * i * half..2 * (i + 1) * half].split_at_mut(half);
            for (x, y) in lo.iter_mut().zip(hi) {
                let v = mul_shoup(*y, w, ws);
                *y = sub_q(*x, v);
                *x = add_q(*x, v);
            }
        }
        m *= 2;
    }
}

/// Inverse of [`forward`].
pub fn inverse(a: &mut [u64]) {
    assert_eq!(a.len(), RING_N);
    let t = tables();
    let mut half = 1;
    let mut m = RING_N;
    while m > 1 {
        m /= 2;
        for i in 0..m {
            let (w, ws) = t.inv[m + i];
            let (lo, hi) = a[2 * i * half..2 * (i + 1) * half].split_at_mut(half);
            for (x, y) in lo.iter_mut().zip(hi) {
                let u = *x;
                *x = add_q(u, *y);
                *y = mul_shoup(sub_q(u, *y), w, ws);
            }
        }
        half *= 2;
    }
    let (ni, nis) = t.n_inv;
    for x in a.iter_mut() {
        *x = mul_shoup(*x, ni, nis);
    }
}

pub fn transformed(p: &[u64]) -> Vec<u64> {
    let mut v = p.to_vec();
    forward(&mut v);
    v
}

/// `inverse(a1 .* s1 + a2 .* s2)` for operands already in the transform domain.
/// `INTT(a * s)`: one ring product from NTT-domain operands.
pub fn mul_inverse(a: &[u64], s: &[u64]) -> Vec<u64> {
    let mut out: Vec<u64> = a.iter().zip(s).map(|(&x, &y)| mul_q(x, y)).collect();
    inverse(&mut out);
    out
}

pub fn dot2_inverse(a1: &[u64], s1: &[u64], a2: &[u64], s2: &[u64]) -> Vec<u64> {
    let mut out: Vec<u64> = (0..RING_N).map(|i| add_q(mul_q(a1[i], s1[i]), mul_q(a2[i], s2[i]))).collect();
    inverse(&mut out);
    out
}

/// The negacyclic product `a * b mod (X^N + 1, Q)`.
pub fn ring_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    let (fa, fb) = (transformed(a), transformed(b));
    let mut out: Vec<u64> = fa.iter().zip(&fb).map(|(&x, &y)| mul_q(x, y)).collect();
    inverse(&mut out);
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::enclave_quorum::seeded_words;
    use dark_pouw::stream_reinspire::ring_mul_naive;

    fn poly(seed: &[u8]) -> Vec<u64> {
        let mut next = seeded_words(seed);
        (0..RING_N).map(|_| next() % Q_STREAM).collect()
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
}
