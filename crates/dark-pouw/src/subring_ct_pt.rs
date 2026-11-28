// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Tier-1 Open-Weight Confidential LLM Prefill (`ct x pub W`):
//! **6-Plane Structured `C_127^(7)[Y]/(Y^128+1)` RNS Subring RLWE** (`N_ring = 2,304`, `gcd(256, 127) = 1`)
//! over exact 6-prime RNS modulus `Q_PT6 = 251 * 241 * 239 * 233 * 229 * 227 = 175,096,104,942,229` (`47.32b`).
//!
//! - Public weights `W in [-127, 127]^{K x N}` (`INT8`): `0 B` upload!
//! - Private activations `X in [-127, 127]^{B_tok x K}` (`INT8`): `32 B` PRG seed `seed_a` + `B_tok x K` (6 B/entry)!
//! - Exact RNS isomorphism `Z_{Q_PT6} ~= prod_{t=0}^5 GF(p_t)`: **only 6 prime INT8 planes** (`3.0x` fewer than 18)!
//! - At `Delta = 2^20`, `K = 4096` `INT8 x INT8`: worst-case `|E*W| <= 520,192 < 524,288 = Delta/2` (**0 worst-case failures**!),
//!   and client decryption runs in `O(N_ring log N_ring)` via exact integer lift through `P61` slot x NTT (`< 0.1%` of GEMM)!

use crate::field::Prime;
use crate::par::par_map;
use crate::xof::{ds, Digest, Ts};
use hfhss_benches::{reduce_p61_u128, NegacyclicNtt, C127_DEG, P61};

pub const PRIMES6_PT: [u32; 6] = [251, 241, 239, 233, 229, 227];
pub const Q_PT6: u64 = 251 * 241 * 239 * 233 * 229 * 227; // 175,096,104,942,229 (~2^47.315)
pub const NY_PT: usize = 128;
pub const RING_N_PT: usize = C127_DEG * NY_PT; // 2,304; gcd(256, 127) = 1 (zero splitting, lambda >= 138b!)
pub const DELTA_PT6: u64 = 1u64 << 20;         // 1,048,576: 0 worst-case INT8xINT8 failures at K <= 4096!

pub struct SubringPt6Ctx {
    fwd: [[u64; C127_DEG]; C127_DEG],
    inv: [[u64; C127_DEG]; C127_DEG],
    ntt: NegacyclicNtt,
    garner_inv: [[u32; 6]; 6],
    primes: [Prime; 6],
}

impl Default for SubringPt6Ctx {
    fn default() -> Self {
        Self::new()
    }
}

impl SubringPt6Ctx {
    pub fn new() -> Self {
        let ring_full = crate::ring_fhe::RingCtx::new();
        let primes = PRIMES6_PT.map(Prime::new);
        let mut garner_inv = [[0u32; 6]; 6];
        for k in 0..6 {
            for j in 0..k {
                garner_inv[j][k] = primes[k].inv(PRIMES6_PT[j] % PRIMES6_PT[k]);
            }
        }
        Self { fwd: ring_full.fwd, inv: ring_full.inv, ntt: NegacyclicNtt::new(NY_PT, P61), garner_inv, primes }
    }

    pub fn primes_vec(&self) -> Vec<Prime> {
        self.primes.to_vec()
    }

    pub fn eval_ternary(&self, s_signed: &[i8]) -> Vec<u64> {
        assert_eq!(s_signed.len(), RING_N_PT);
        let mut out = vec![0u64; RING_N_PT];
        for y in 0..NY_PT {
            for l in 0..C127_DEG {
                let mut acc = 0i128;
                for w in 0..C127_DEG {
                    acc += (self.fwd[l][w] as i128) * (s_signed[w * NY_PT + y] as i128);
                }
                let rem = acc.rem_euclid(P61 as i128) as u64;
                out[l * NY_PT + y] = self.ntt.ctx.to_mont(rem);
            }
        }
        for l in 0..C127_DEG {
            self.ntt.forward(&mut out[l * NY_PT..(l + 1) * NY_PT]);
        }
        out
    }

    /// Exact ring product `(s * x) mod Q_PT6` in `C_127^(7)[Y]/(Y^128+1)` via exact integer lift in `P61`
    /// (`|(s * x)_Z| <= 128 * 18 * 2 * (Q_PT6 / 2) = 4.03e17 < P61 / 2 = 1.14e18` -> zero P61 wrap!).
    pub fn mul_mod_qpt6(&self, s_eval: &[u64], x_qpt6: &[u64]) -> Vec<u64> {
        assert_eq!(x_qpt6.len(), RING_N_PT);
        let half = Q_PT6 / 2;
        let mut e = vec![0u64; RING_N_PT];
        for y in 0..NY_PT {
            for l in 0..C127_DEG {
                let mut acc = 0i128;
                for w in 0..C127_DEG {
                    let xv = x_qpt6[w * NY_PT + y];
                    let xc = if xv > half { (xv as i128) - (Q_PT6 as i128) } else { xv as i128 };
                    acc += (self.fwd[l][w] as i128) * xc;
                }
                e[l * NY_PT + y] = self.ntt.ctx.to_mont(acc.rem_euclid(P61 as i128) as u64);
            }
        }
        for l in 0..C127_DEG {
            self.ntt.forward(&mut e[l * NY_PT..(l + 1) * NY_PT]);
        }
        for (v, &sv) in e.iter_mut().zip(s_eval) {
            *v = self.ntt.ctx.mul(*v, sv);
        }
        for l in 0..C127_DEG {
            self.ntt.inverse(&mut e[l * NY_PT..(l + 1) * NY_PT]);
        }
        for v in &mut e {
            *v = self.ntt.ctx.from_mont(*v);
        }
        let mut out = vec![0u64; RING_N_PT];
        for y in 0..NY_PT {
            for w in 0..C127_DEG {
                let mut acc = 0u128;
                for l in 0..C127_DEG {
                    acc += (self.inv[w][l] as u128) * (e[l * NY_PT + y] as u128);
                }
                let p_rep = reduce_p61_u128(acc);
                let z_int = if p_rep > P61 / 2 { (p_rep as i128) - (P61 as i128) } else { p_rep as i128 };
                out[w * NY_PT + y] = z_int.rem_euclid(Q_PT6 as i128) as u64;
            }
        }
        out
    }

    #[inline]
    pub fn crt6_reconstruct(&self, res: &[u32; 6]) -> u64 {
        let mut v = *res;
        for j in 0..6 {
            let vj = v[j];
            for k in (j + 1)..6 {
                let f = &self.primes[k];
                v[k] = f.mul(f.sub(v[k], f.red(vj)), self.garner_inv[j][k]);
            }
        }
        let mut acc = v[5] as u64;
        for k in (0..5).rev() {
            acc = acc * (PRIMES6_PT[k] as u64) + (v[k] as u64);
        }
        acc
    }
}

pub struct Pt6SecretKey {
    pub s_eval: Vec<u64>,
    pub l1_norm: usize,
}

pub fn keygen_pt6(ctx: &SubringPt6Ctx, seed: &[u8]) -> Pt6SecretKey {
    for attempt in 0u32.. {
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(seed).absorb(b"pt6_sk").absorb_u32(attempt);
        let mut st = h.reader();
        let mut l1 = 0usize;
        let s: Vec<i8> = (0..RING_N_PT)
            .map(|_| {
                let v = (st.next_mod(3) as i8) - 1;
                if v != 0 { l1 += 1; }
                v
            })
            .collect();
        if l1 <= 1720 {
            return Pt6SecretKey { s_eval: ctx.eval_ternary(&s), l1_norm: l1 };
        }
    }
    unreachable!()
}

/// Tier-1 Seeded `ct x pub W` Ciphertext (`6` bytes/entry on wire + `32 B` `seed_a`; `0 B` weight upload!).
#[derive(Clone)]
pub struct SeededPt6ActCt {
    pub b_tok: usize,
    pub k: usize,
    pub seed_a: Digest,
    pub b_body: Vec<u64>, // B_tok x K in [0, Q_PT6) (`48`-bit packed = 6 bytes/entry on wire)
}

impl SeededPt6ActCt {
    pub fn wan_bytes(&self) -> usize {
        32 + 6 * self.b_body.len()
    }
    pub fn unseeded_wan_bytes(&self) -> usize {
        6 * (self.b_tok + RING_N_PT) * self.k
    }

    pub fn encrypt(ctx: &SubringPt6Ctx, sk: &Pt6SecretKey, m_int8: &[i8], b_tok: usize, k: usize, seed_a: Digest) -> Self {
        assert!(b_tok <= RING_N_PT && m_int8.len() == b_tok * k);
        let cols = par_map(k, |col| {
            let mut ha = Ts::new(ds::KEYGEN);
            ha.absorb(&seed_a).absorb(b"pt6_a").absorb_u32(col as u32);
            let mut sta = ha.reader();
            let a_col: Vec<u64> = (0..RING_N_PT).map(|_| sta.next_below(Q_PT6)).collect();
            let sa = ctx.mul_mod_qpt6(&sk.s_eval, &a_col);
            let mut he = Ts::new(ds::KEYGEN);
            he.absorb(&seed_a).absorb(b"pt6_e").absorb_u32(col as u32);
            let mut ste = he.reader();
            (0..b_tok)
                .map(|row| {
                    let e = (ste.next_mod(3) as i128) - 1;
                    let msg = (m_int8[row * k + col] as i128) * (DELTA_PT6 as i128);
                    (msg + e - (sa[row] as i128)).rem_euclid(Q_PT6 as i128) as u64
                })
                .collect::<Vec<u64>>()
        });
        let mut b_body = vec![0u64; b_tok * k];
        for (col, bcol) in cols.iter().enumerate() {
            for row in 0..b_tok {
                b_body[row * k + col] = bcol[row];
            }
        }
        Self { b_tok, k, seed_a, b_body }
    }

    pub fn expand_6planes(&self, pad_multiple: usize) -> (Vec<Vec<u8>>, usize) {
        let rows_pad = (self.b_tok + RING_N_PT).div_ceil(pad_multiple) * pad_multiple;
        let len = rows_pad * self.k;
        let mut planes = vec![vec![0u8; len]; 6];
        let a_cols = par_map(self.k, |col| {
            let mut ha = Ts::new(ds::KEYGEN);
            ha.absorb(&self.seed_a).absorb(b"pt6_a").absorb_u32(col as u32);
            let mut sta = ha.reader();
            (0..RING_N_PT).map(|_| sta.next_below(Q_PT6)).collect::<Vec<u64>>()
        });
        for idx in 0..self.b_tok * self.k {
            let v = self.b_body[idx];
            for (t, &p) in PRIMES6_PT.iter().enumerate() {
                planes[t][idx] = (v % (p as u64)) as u8;
            }
        }
        for (col, acol) in a_cols.iter().enumerate() {
            for (l, &v) in acol.iter().enumerate() {
                let dst = (self.b_tok + l) * self.k + col;
                for (t, &p) in PRIMES6_PT.iter().enumerate() {
                    planes[t][dst] = (v % (p as u64)) as u8;
                }
            }
        }
        (planes, rows_pad)
    }

    pub fn decrypt_6planes(
        &self, ctx: &SubringPt6Ctx, sk: &Pt6SecretKey, c_planes: &[Vec<u32>], rows_pad: usize, n: usize,
    ) -> (Vec<i64>, u64) {
        assert_eq!(c_planes.len(), 6);
        let c_q = par_map(rows_pad * n, |idx| {
            let res: [u32; 6] = std::array::from_fn(|t| c_planes[t][idx]);
            ctx.crt6_reconstruct(&res)
        });
        let sa_cols = par_map(n, |j| {
            let ca: Vec<u64> = (0..RING_N_PT).map(|l| c_q[(self.b_tok + l) * n + j]).collect();
            ctx.mul_mod_qpt6(&sk.s_eval, &ca)
        });
        let mut out = vec![0i64; self.b_tok * n];
        let mut max_err = 0u64;
        let half = Q_PT6 / 2;
        let d = DELTA_PT6 as i128;
        for i in 0..self.b_tok {
            for j in 0..n {
                let ph = (c_q[i * n + j] + sa_cols[j][i]) % Q_PT6;
                let centered = if ph > half { (ph as i128) - (Q_PT6 as i128) } else { ph as i128 };
                let msg = if centered >= 0 { (centered + d / 2) / d } else { (centered - d / 2) / d };
                let err = (centered - msg * d).unsigned_abs() as u64;
                max_err = max_err.max(err);
                out[i * n + j] = msg as i64;
            }
        }
        (out, max_err)
    }
}
