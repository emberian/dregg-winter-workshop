// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Leveled RNS-CKKS / fixed-point `ModDown` rescaling for the Gaussian-period ring
//! `R = Z[X, W] / (X^n + 1, O_W)` (`O_W = C_127^(7)`, `deg_W = 18`) over 30-bit hardware-native primes
//! (`p_j < 2^30`, `p_j = 1 mod 127 * 2n`).
//!
//! Replaces the infeasible degree-`2,064,385` exact-integer Hermite digit-retain bootstrap: after each
//! quantized `int8` GEMM or Hadamard product at fixed-point scale `Delta ~ q_top`, dividing out the top
//! RNS prime `q_top` via a single `ModDown` (`c' = (c - [c]_{q_top}) / q_top`) keeps activation magnitude
//! invariant across layers with **zero** client round-trips, **zero** key switches, and **zero**
//! high-degree digit-extraction polynomials.
//!
//! Because every chain prime satisfies `p_j < 2^30`, sums `x + y < 2^31` never overflow signed `int32`
//! (TPU VPU native) and products fit in a single 32-bit `umulExtended` Montgomery multiplication (RDNA2
//! GPU native) at 4 bytes per residue instead of 7-8 bytes.

use crate::c127_ctct_lora::{
    is_prime_u64, C127Ring, Chain, SecretKey, DEG_W,
};
use crate::xof::{ds, SeedSource, Ts};

/// Maximum bit width of hardware-native 30-bit RNS primes (`p_j < 2^30`, so `p_j + p_j < 2^31` fits `i32`).
pub const RNS30_BITS: u32 = 30;
/// Upper bound `2^30` on every prime in a 30-bit rescaling chain.
pub const RNS30_LIMIT: u64 = 1u64 << RNS30_BITS;

/// Generates `count` distinct primes `p < 2^30` with `p = 1 mod 127 * 2n`, largest first, excluding `exclude`.
pub fn primes_30bit(n: usize, count: usize, exclude: &[u64]) -> Vec<u64> {
    assert!(n.is_power_of_two() && n >= 4);
    let step = 127u64 * 2 * n as u64;
    let mut v = ((RNS30_LIMIT - 1) / step) * step + 1;
    let mut out = Vec::with_capacity(count);
    while out.len() < count {
        assert!(v > step, "exhausted 30-bit primes = 1 mod {step} (found {})", out.len());
        if is_prime_u64(v) && !exclude.contains(&v) {
            out.push(v);
        }
        v -= step;
    }
    out
}

/// Builds a 30-bit hardware-native [`Chain`] with `l_data` data primes and `l_special` special primes,
/// every prime strictly below `2^30` and congruent to `1 mod 127 * 2n`.
pub fn chain_30bit(n: usize, l_data: usize, l_special: usize) -> Chain {
    assert!(l_data >= 2 && l_special >= 1);
    let all = primes_30bit(n, l_data + l_special, &[]);
    Chain {
        data: all[..l_data].to_vec(),
        special: all[l_data..].to_vec(),
        out: None,
    }
}

/// A leveled RNS-CKKS / fixed-point ciphertext `(b, a)` in the evaluation domain of [`C127Ring`],
/// encoding scaled values `round(scale * m) + e` modulo `Q_lvl = prod_{j < lvl} q_j` with `0` client
/// round-trips across rescaling steps.
#[derive(Clone)]
pub struct RescaleCt {
    pub b: Vec<Vec<u64>>,
    pub a: Vec<Vec<u64>>,
    /// Current fixed-point scale factor `Delta` (nominally `~ 2^29..2^30`).
    pub scale: f64,
    /// Worst-case upper bound on the coefficient-domain rounding + RLWE error `|e|_inf`.
    pub err_bound: f64,
}

impl RescaleCt {
    pub fn level(&self) -> usize {
        self.b.len()
    }
}

#[inline]
fn mulmod(a: u64, b: u64, m: u64) -> u64 {
    ((a as u128 * b as u128) % m as u128) as u64
}

#[inline]
fn powmod(mut b: u64, mut e: u64, m: u64) -> u64 {
    let mut acc = 1 % m;
    b %= m;
    while e > 0 {
        if e & 1 == 1 {
            acc = mulmod(acc, b, m);
        }
        b = mulmod(b, b, m);
        e >>= 1;
    }
    acc
}

#[inline]
fn invmod(a: u64, m: u64) -> u64 {
    powmod(a, m - 2, m)
}

/// Exact single-prime CKKS `ModDown` rescaling of one evaluation-domain RNS polynomial `c`:
/// drops the top prime `q_top = ring.pr[lvl - 1].p`, returning
/// `c'_j = (c_j - [c_{top}]_{q_top}) * q_top^{-1} mod q_j` for `j in 0..lvl - 1`.
///
/// Over the integers this computes `round(c / q_top)` exactly (rounding error `|c' - c/q_top| <= 1/2`
/// per coefficient, zero key switching, zero client interaction).
pub fn rescale_poly_mod_down(ring: &C127Ring, mut c: Vec<Vec<u64>>) -> Vec<Vec<u64>> {
    let lvl = c.len();
    assert!(lvl >= 2, "rescale_poly_mod_down requires at least 2 active limbs");
    let top = lvl - 1;
    let ptop = &ring.pr[top];
    let q_top = ptop.p;
    let mut r_top = c.pop().unwrap();
    ring.inv_r(top, &mut r_top);
    let centered_top: Vec<i64> = r_top.iter().map(|&v| ptop.centered(v)).collect();
    let mut out = Vec::with_capacity(top);
    for (j, mut cj) in c.into_iter().enumerate() {
        let pr = &ring.pr[j];
        let qinv = pr.ctx().to_mont(invmod(q_top % pr.p, pr.p));
        let mut delta: Vec<u64> = centered_top.iter().map(|&v| pr.from_i64(v)).collect();
        ring.fwd_r(j, &mut delta);
        for (x, &d) in cj.iter_mut().zip(&delta) {
            let diff = if *x >= d { *x - d } else { *x + pr.p - d };
            *x = pr.ctx().mul(diff, qinv);
        }
        out.push(cj);
    }
    out
}

/// Leveled RNS-CKKS fixed-point rescaler over a 30-bit [`C127Ring`].
pub struct RnsRescaler<'r> {
    pub ring: &'r C127Ring,
}

impl<'r> RnsRescaler<'r> {
    pub fn new(ring: &'r C127Ring) -> Self {
        for j in 0..ring.l {
            assert!(ring.pr[j].p < RNS30_LIMIT, "prime {} exceeds 30-bit hardware limit", ring.pr[j].p);
        }
        Self { ring }
    }

    /// Encrypts `rl = 18 n` real-valued coefficients `m` at scale `scale` and level `lvl`, charging the
    /// key's sample cap and monotone batch counter.
    pub fn encrypt_coeffs(&self, sk: &SecretKey, m: &[f64], scale: f64, lvl: usize, seeds: &SeedSource) -> RescaleCt {
        let rl = self.ring.rlen();
        assert!(m.len() == rl && lvl >= 1 && lvl <= self.ring.l);
        sk.charge_samples(rl as u64).expect("C127 SecretKey sample cap exceeded");
        let batch = sk.next_batch();
        let raw_a = seeds.draw(b"c127ckks/seed_a");
        let raw_e = seeds.draw(b"c127ckks/seed_e");
        let mut ha = Ts::new(ds::SEED);
        ha.absorb(&raw_a).absorb(b"c127ckks/batch_a").absorb_u64(lvl as u64).absorb_u64(batch);
        let seed_a = ha.digest();
        let mut he = Ts::new(ds::NOISE);
        he.absorb(&raw_e).absorb(b"c127ckks/batch_e").absorb_u64(lvl as u64).absorb_u64(batch).absorb(&seed_a);
        let mut ste = he.reader();
        let mut m_int = Vec::with_capacity(rl);
        for &mv in m {
            let b = ste.next_byte();
            let e = ((b & 1) as i64) - (((b >> 1) & 1) as i64); // CBD(1)
            let qv = (mv * scale).round() as i128 + e as i128;
            m_int.push(qv);
        }
        let a = crate::c127_ctct_lora::RVecCt::expand_a_level(self.ring, &seed_a, 1, lvl);
        let b = (0..lvl)
            .map(|j| {
                let pr = &self.ring.pr[j];
                let mut c: Vec<u64> = m_int.iter().map(|&v| pr.from_i128(v)).collect();
                self.ring.fwd_r(j, &mut c);
                c.iter()
                    .zip(&a[j])
                    .zip(&sk.s_eval[j])
                    .map(|((&cv, &av), &sv)| {
                        let prod = pr.ctx().mul(av, sv);
                        if cv >= prod { cv - prod } else { cv + pr.p - prod }
                    })
                    .collect()
            })
            .collect();
        RescaleCt { b, a, scale, err_bound: 1.5 }
    }

    /// Multiplies a fixed-point ciphertext by a public quantized integer scalar `w` (e.g. `int8` weight
    /// scaled by `w_scale`), leaving the ciphertext at scale `ct.scale * w_scale`.
    pub fn mul_scalar_i64(&self, ct: &RescaleCt, w: i64, w_scale: f64) -> RescaleCt {
        let lvl = ct.level();
        let mut b = Vec::with_capacity(lvl);
        let mut a = Vec::with_capacity(lvl);
        for j in 0..lvl {
            let pr = &self.ring.pr[j];
            let wm = pr.from_i64(w);
            b.push(ct.b[j].iter().map(|&v| pr.ctx().mul(v, wm)).collect());
            a.push(ct.a[j].iter().map(|&v| pr.ctx().mul(v, wm)).collect());
        }
        RescaleCt {
            b,
            a,
            scale: ct.scale * w_scale,
            err_bound: ct.err_bound * (w.unsigned_abs().max(1) as f64),
        }
    }

    /// Homomorphic `ModDown` rescaling: divides the encoded fixed-point message and error by `q_top`,
    /// consuming one RNS limb with `0` key switches and `0` client round-trips.
    pub fn rescale_mod_down(&self, ct: RescaleCt) -> RescaleCt {
        let lvl = ct.level();
        assert!(lvl >= 2, "cannot rescale below level 1");
        let q_top = self.ring.pr[lvl - 1].p as f64;
        let b = rescale_poly_mod_down(self.ring, ct.b);
        let a = rescale_poly_mod_down(self.ring, ct.a);
        // Rounding error: `|(delta_b + delta_a * s) / q_top|_inf <= 0.5 * (1 + n * gamma_W)` in worst case.
        let round_err = 0.5 * (1.0 + self.ring.mul_factor());
        RescaleCt {
            b,
            a,
            scale: ct.scale / q_top,
            err_bound: ct.err_bound / q_top + round_err,
        }
    }

    /// Decrypts a leveled [`RescaleCt`] by exact Garner CRT over its active limbs, returning decoded
    /// real-valued coefficients `round_center(b + a s) / ct.scale`.
    pub fn decrypt_coeffs(&self, sk: &SecretKey, ct: &RescaleCt) -> Vec<f64> {
        let (lvl, rl) = (ct.level(), self.ring.rlen());
        let res: Vec<Vec<u64>> = (0..lvl)
            .map(|j| {
                let pr = &self.ring.pr[j];
                let mut m: Vec<u64> = (0..rl)
                    .map(|i| {
                        let prod = pr.ctx().mul(ct.a[j][i], sk.s_eval[j][i]);
                        let s = ct.b[j][i] + prod;
                        if s >= pr.p { s - pr.p } else { s }
                    })
                    .collect();
                self.ring.inv_r(j, &mut m);
                m.iter().map(|&v| pr.ctx().from_mont(v)).collect()
            })
            .collect();
        if lvl == 1 {
            let p0 = self.ring.pr[0].p;
            return res[0]
                .iter()
                .map(|&v| {
                    let c = if v > p0 / 2 { v as i64 - p0 as i64 } else { v as i64 };
                    c as f64 / ct.scale
                })
                .collect();
        }
        // Mixed-radix Garner reconstruction into f64 centered modulo Q_lvl.
        let q: Vec<u64> = self.ring.pr[..lvl].iter().map(|p| p.p).collect();
        let mut pre = vec![vec![1u64; lvl]; lvl];
        for j in 0..lvl {
            for i in 1..lvl {
                pre[j][i] = mulmod(pre[j][i - 1], q[i - 1] % q[j], q[j]);
            }
        }
        let inv_pre: Vec<u64> = (0..lvl).map(|j| invmod(pre[j][j], q[j])).collect();
        let garner = |r: &dyn Fn(usize) -> u64| -> Vec<u64> {
            let mut v = vec![0u64; lvl];
            for j in 0..lvl {
                let mut acc = 0u64;
                for i in 0..j {
                    acc = (acc + mulmod(v[i] % q[j], pre[j][i], q[j])) % q[j];
                }
                v[j] = mulmod((r(j) + q[j] - acc) % q[j], inv_pre[j], q[j]);
            }
            v
        };
        let half = garner(&|j| q[j] - invmod(2, q[j]));
        let to_f64 = |v: &[u64]| -> f64 {
            let mut acc = 0.0f64;
            let mut w = 1.0f64;
            for (&vk, &qk) in v.iter().zip(&q) {
                acc += (vk as f64) * w;
                w *= qk as f64;
            }
            acc
        };
        (0..rl)
            .map(|i| {
                let v = garner(&|j| res[j][i]);
                let above = (0..lvl).rev().find(|&k| v[k] != half[k]).is_some_and(|k| v[k] > half[k]);
                let signed = if above {
                    -to_f64(&garner(&|j| (q[j] - res[j][i]) % q[j]))
                } else {
                    to_f64(&v)
                };
                signed / ct.scale
            })
            .collect()
    }
}

/// Number of `W`-slots per polynomial (`DEG_W = 18`).
pub const RESCALE_W_SLOTS: usize = DEG_W;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn primes_30bit_fit_signed_i32_sum_and_split_ring() {
        for n in [16usize, 512, 1024] {
            let ps = primes_30bit(n, 8, &[]);
            assert_eq!(ps.len(), 8);
            for (i, &p) in ps.iter().enumerate() {
                assert!(p < RNS30_LIMIT, "prime {p} >= 2^30");
                assert!(p + p < (1u64 << 31), "2p overflows signed i32");
                assert_eq!((p - 1) % (127 * 2 * n as u64), 0);
                assert!(is_prime_u64(p));
                assert!(!ps[..i].contains(&p));
            }
        }
    }

    #[test]
    fn rescale_mod_down_keeps_activation_magnitude_invariant_across_layers() {
        let n = 16;
        let chain = chain_30bit(n, 6, 2);
        let ring = C127Ring::with_chain(n, &chain);
        let rescaler = RnsRescaler::new(&ring);
        let seeds = SeedSource::FixedForBenchmark(b"c127-rescale-30bit-test");
        let sk = SecretKey::keygen_with_tag(&ring, 30, &seeds);
        let rl = ring.rlen();

        // Start with normalized activations in [-1, 1] at scale q_5 (~2^30).
        let scale0 = ring.pr[ring.l - 1].p as f64;
        let x: Vec<f64> = (0..rl).map(|i| ((i as f64 * 0.137).sin()) * 0.85).collect();
        let mut ct = rescaler.encrypt_coeffs(&sk, &x, scale0, ring.l, &seeds);
        let mut ref_x = x.clone();

        // Five consecutive rescaled linear multiplications (consuming 5 limbs, 0 client round-trips,
        // 0 key switches): multiply by a fixed-point quantized gain w / w_scale, then ModDown by q_top.
        for layer in 0..5 {
            let q_top = ring.pr[ct.level() - 1].p as f64;
            let gain = if layer % 2 == 0 { 0.75 } else { -0.625 };
            let w_int = (gain * q_top).round() as i64;
            ct = rescaler.mul_scalar_i64(&ct, w_int, q_top);
            ct = rescaler.rescale_mod_down(ct);
            for v in &mut ref_x {
                *v *= gain;
            }
            // Activation scale stays invariant (~2^30) across every layer!
            assert!((ct.scale / scale0 - 1.0).abs() < 1e-3, "layer {layer}: scale drifted to {}", ct.scale);
            let dec = rescaler.decrypt_coeffs(&sk, &ct);
            let max_err = dec.iter().zip(&ref_x).map(|(a, b)| (a - b).abs()).fold(0.0f64, f64::max);
            assert!(max_err < 1e-4, "layer {layer}: max_err = {max_err}");
        }
        assert_eq!(ct.level(), 1);
    }

    #[test]
    fn rescale_mod_down_exact_against_u128_crt_reference() {
        let n = 8;
        let chain = chain_30bit(n, 3, 1);
        let ring = C127Ring::with_chain(n, &chain);
        let rl = ring.rlen();
        let (q0, q1, q2) = (ring.pr[0].p, ring.pr[1].p, ring.pr[2].p);
        // Build an exact integer polynomial with values in (-Q/2, Q/2), encode to RNS eval domain,
        // rescale by q2, and verify every coefficient matches round(z / q2) exactly!
        let ints: Vec<i128> = (0..rl)
            .map(|i| {
                let sgn = if i % 2 == 0 { 1i128 } else { -1 };
                sgn * ((i as i128 + 1) * 123_456_789_012_345i128)
            })
            .collect();
        let c: Vec<Vec<u64>> = (0..3)
            .map(|j| {
                let pr = &ring.pr[j];
                let mut v: Vec<u64> = ints.iter().map(|&z| pr.from_i128(z)).collect();
                ring.fwd_r(j, &mut v);
                v
            })
            .collect();
        let rescaled = rescale_poly_mod_down(&ring, c);
        assert_eq!(rescaled.len(), 2);
        let mut r0 = rescaled[0].clone();
        let mut r1 = rescaled[1].clone();
        ring.inv_r(0, &mut r0);
        ring.inv_r(1, &mut r1);
        let q01 = q0 as i128 * q1 as i128;
        let q0inv = invmod(q0 % q1, q1) as i128;
        for i in 0..rl {
            let a0 = ring.pr[0].ctx().from_mont(r0[i]) as i128;
            let a1 = ring.pr[1].ctx().from_mont(r1[i]) as i128;
            let h = ((a1 - a0 % q1 as i128).rem_euclid(q1 as i128) * q0inv) % q1 as i128;
            let mut got = a0 + q0 as i128 * h;
            if got > q01 / 2 {
                got -= q01;
            }
            let z = ints[i];
            let rem = z.rem_euclid(q2 as i128);
            let cen = if rem > (q2 / 2) as i128 { rem - q2 as i128 } else { rem };
            let want = (z - cen) / q2 as i128;
            assert_eq!(got, want, "coeff {i}");
        }
    }
}
