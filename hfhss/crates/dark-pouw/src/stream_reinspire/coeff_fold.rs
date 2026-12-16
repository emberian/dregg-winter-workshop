// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Local coefficient-domain version of the 32-way BSGS fold.
//! For a = g^r and b = g^(-B1*p) modulo 2n, compute
//! T = (1/32) sigma_a( sum_j X^(a^-1*b*j) F_j ).
//! All but the final permutation are contiguous additions and subtractions.

use super::{negq, pow_mod_usize, red_q, Q_STREAM};

#[inline]
fn add_shift(dst: &mut [u64], src: &[u64], negative: bool) {
    debug_assert_eq!(dst.len(), src.len());
    // Canonical input. A negative term may contribute q for zero.
    // Neither branch overflows: the sum is bounded by 32q.
    if negative {
        for (x, &v) in dst.iter_mut().zip(src) {
            *x = x.wrapping_add(Q_STREAM.wrapping_sub(v));
        }
    } else {
        for (x, &v) in dst.iter_mut().zip(src) {
            *x = x.wrapping_add(v);
        }
    }
}

/// `cols` holds coefficients, not NTT slots. A partial final output block
/// still divides by 32, with absent polynomials implicitly zero.
/// `scratch` may be the caller's unused giant-step buffer.
pub(super) fn fold_32(
    cols: &[Vec<u64>],
    g_neg: usize,
    perm_r: &[usize],
    scratch: &mut [u64],
    dst: &mut [u64],
) {
    const _: () = assert!(Q_STREAM % 32 == 1 && Q_STREAM < (1 << 58));
    let n = dst.len();
    assert_eq!(scratch.len(), n);
    assert!(n.is_power_of_two() && cols.len() <= 32);
    let mask = 2 * n - 1;
    // Slot zero evaluates at psi, so its permuted slot encodes psi^a.
    let a = 2 * perm_r[0] + 1;
    // a is odd and Euler's totient of 2n is n.
    let inv = pow_mod_usize(a, n - 1, 2 * n);
    let step = (inv * g_neg) & mask;
    scratch.fill(0);
    for (j, col) in cols.iter().enumerate() {
        let shift = (j * step) & mask;
        let minus = shift >= n;
        let split = shift & (n - 1);
        let (wrap, plain) = scratch.split_at_mut(split);
        let (front, back) = col.split_at(n - split);
        add_shift(plain, front, minus);
        add_shift(wrap, back, !minus);
    }
    for (i, value) in dst.iter_mut().enumerate() {
        let index = (i * inv) & mask;
        let sum = scratch[index & (n - 1)];
        // q == 1 mod 32. Add the unique c*q with c < 32 making the
        // dividend divisible by 32. The dividend is <= 63q < 2^64,
        // and the quotient is < 2q, so one conditional subtraction suffices.
        let c = sum.wrapping_neg() & 31;
        let reduced = red_q((sum + c * Q_STREAM) >> 5);
        *value = if index < n { reduced } else { negq(reduced) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::stream_reinspire::{addq, mulq, powq, BsgsSubringConfig, BsgsSubringEngine};

    #[test]
    fn coefficient_fold_matches_all_galois_slots() {
        for cfg in [
            BsgsSubringConfig::insecure_test(64, 32, 8, 4).unwrap(),
            BsgsSubringConfig::everyday80(),
            BsgsSubringConfig::standard128(),
        ] {
            let e = BsgsSubringEngine::new(&cfg, &[29; 32]).unwrap();
            let n = cfg.n;
            let d_inv = powq(32, Q_STREAM - 2);
            let cols: Vec<Vec<u64>> = (0..32)
                .map(|j| {
                    (0..n)
                        .map(|i| match (i + j) % 9 {
                            0 => 0,
                            1 => Q_STREAM - 1,
                            2 => 1,
                            _ => {
                                ((i + n * j) as u64).wrapping_mul(0xdeaf_00db_eefd_0a11) % Q_STREAM
                            }
                        })
                        .collect()
                })
                .collect();
            let mut hats = cols.clone();
            for h in &mut hats {
                e.ntt.fwd(h);
            }
            let mut scratch = vec![u64::MAX; n];
            let mut got = vec![0; n];
            let mut want = vec![0; n];
            for len in [3, 32] {
                for &b in &e.g_neg_bp {
                    for perm in &e.perm_baby {
                        fold_32(&cols[..len], b, perm, &mut scratch, &mut got);
                        for s in 0..n {
                            let mut sum = 0;
                            for j in 0..len {
                                let power = ((2 * s + 1) * b * j) % (2 * n);
                                sum = addq(sum, mulq(e.ntt.psi_pow[power].0, hats[j][perm[s]]));
                            }
                            want[s] = mulq(sum, d_inv);
                        }
                        e.ntt.inv(&mut want);
                        assert_eq!(got, want);
                    }
                }
            }
        }
    }

    #[test]
    fn coefficient_fold_largest_dividend() {
        // With a=b=1 the first coefficient wraps columns 1..31.
        // q-31 followed by 31 wrapped zeros gives 32q-31 and c=31.
        let mut cols = vec![vec![0; 64]; 32];
        cols[0][0] = Q_STREAM - 31;
        let mut got = vec![0; 64];
        fold_32(&cols, 1, &[0], &mut [0; 64], &mut got);
        assert_eq!((got[0] * 32) % Q_STREAM, Q_STREAM - 31);
        assert!(got[1..].iter().all(|&v| v == 0));
    }
}

// Add the digit biases together, propagating carries once instead of
// allocating a separate signed Vec for every coefficient of every switch.
pub(super) fn digits(poly: &[u64], out: &mut [i8], z_bits: u32) {
    let n = poly.len();
    if z_bits == 7 && out.len() == 9 * n {
        use super::digit_cache::BIAS;
        for (i, &v) in poly.iter().enumerate() {
            let x = super::center_q(v) + BIAS;
            for j in 0..8 {
                out[j * n + i] = ((x >> (7 * j)) & 127) as i8 - 64;
            }
            out[8 * n + i] = (x >> 56) as i8;
        }
    } else {
        let ell = out.len() / n;
        for (i, &v) in poly.iter().enumerate() {
            for (j, d) in super::decompose(v, z_bits, ell).into_iter().enumerate() {
                out[j * n + i] = d as i8;
            }
        }
    }
}

#[test]
fn coefficient_fold_digit_parity() {
    let mut c = vec![
        0,
        1,
        63,
        64,
        127,
        Q_STREAM - 1,
        Q_STREAM - 64,
        Q_STREAM - 65,
        Q_STREAM / 2,
        Q_STREAM / 2 + 1,
    ];
    c.extend((0..2048u64).map(|j| j.wrapping_mul(0x9e3779b97f4a7c15) % Q_STREAM));
    let mut out = vec![0; 9 * c.len()];
    digits(&c, &mut out, 7);
    for (i, &v) in c.iter().enumerate() {
        for (j, d) in super::decompose(v, 7, 9).into_iter().enumerate() {
            assert_eq!(out[j * c.len() + i] as i64, d);
        }
    }
}

#[test]
fn coefficient_fold_public_input_matches_sparse_compilation() {
    use super::{
        addq, expand_bsgs_a_block, BsgsSubringConfig, BsgsSubringEngine, IntWeight, StreamError,
    };
    let cfg = BsgsSubringConfig::insecure_test(64, 32, 8, 4).unwrap();
    let seed = [3; 32];
    let e = BsgsSubringEngine::new(&cfg, &seed).unwrap();
    let w = IntWeight::from_integers(63, 37, (0..63 * 37).map(|i| (i % 11) as i8 - 5).collect())
        .unwrap();
    let mut cols = vec![vec![0; cfg.n]; w.n];
    for b in 0..2 {
        let a = expand_bsgs_a_block(&seed, &cfg, 12, b);
        for i in 0..(w.k - b * 32).min(32) {
            for (j, col) in cols.iter_mut().enumerate() {
                for (t, v) in col.iter_mut().enumerate() {
                    let x = if t + i < cfg.n {
                        a[t + i]
                    } else {
                        negq(a[t + i - cfg.n])
                    };
                    let y = w.w[(b * 32 + i) * w.n + j] as i128;
                    *v = addq(*v, (x as i128 * y).rem_euclid(Q_STREAM as i128) as u64);
                }
            }
        }
    }
    let (a, m) = e.compile_layer(&seed, 12, &w).unwrap();
    let (b, q) = e.compile_coefficients(&cols).unwrap();
    assert_eq!(m, q);
    for (x, y) in a.iter().zip(&b) {
        assert!(x.d1 == y.d1 && x.d2 == y.d2);
    }
    cols[0][0] = Q_STREAM;
    assert_eq!(
        e.compile_coefficients(&cols).err(),
        Some(StreamError::Shape)
    );
}
