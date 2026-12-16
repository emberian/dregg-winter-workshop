// SPDX-License-Identifier: AGPL-3.0-or-later
//! Gentry–Lee style encrypted `ct x ct` matrix products over the Gaussian-period subring
//! `O_W = C_127^(7)` (`deg_W = 18`), with hybrid key switching, a Galois trace over `W`, and an encrypted
//! rank-`r` LoRA adapter `X * A * B` evaluated end to end.
//!
//! **Ring.** `R = Z[X, W] / (X^n + 1, O_W)` (`N = 18 n`; `n = 512` gives `N = 9,216`), elements stored per RNS
//! prime in the evaluation domain: `18` `W`-slots (the `18 x 18` Gaussian-period matrix
//! `omega_{(l + w) mod 18}`) times a negacyclic NTT over `X`. The tensor ring
//! `R2 = Z[X, Z, W] / (X^n + 1, Z^n + 1, O_W)` evaluates at `(slot, x, z)`.
//!
//! **Ciphertexts.** A matrix operand with contraction index `k` is a vector of `R`-ciphertexts
//! `(b_k, a_k)`, `b_k = -a_k s + t e_k + m_k`; the secret lives only in the row (left) or column (right)
//! variable, never in the contraction index. With `s_X = s(X)` and `s_Z = s(Z)`,
//! `(b_u + a_u s_X) ⊛ (b_v + a_v s_Z) = c_0 + c_1 s_X + c_2 s_Z + c_3 s_X s_Z` where
//! `f ⊛ g = sum_k f_k(X) g_k(Z)`; in the evaluation domain the four traces are one
//! `(2n x K) * (K x 2n)` modular GEMM per `(prime, W-slot)`.
//!
//! **Relinearization.** Hybrid key switching with one special prime `P` and RNS digits removes `c_2 s_Z` and
//! `c_3 s_X s_Z`. The `ModDown` correction `delta = T [u T^{-1}]_P` keeps the plaintext modulo `T` unchanged. Two
//! modes for `c_2 s_Z` ([`RelinMode`]):
//! - `HybridR2`: one `R2`-sized key for `s_Z`.
//! - `GaloisBsgs` (the twist / untwist of eprint 2026/3066, Theorem 5, read in the tensor ring): modulo a prime
//!   `R2 = R_X (x) R_Z` is a product of `n` copies of `R`, one per orbit `{(alpha, alpha^g)}`, `g in (Z/2n)^*`, and
//!   on orbit `g` the factor `s_Z` is the Galois conjugate `sigma_g(s_X)`. Each orbit is an `R` element switched
//!   with `R`-sized keys, baby step `sigma_b` then giant step `sigma_G` (`g = G b`). Orbit noise is kept a multiple
//!   of `t n`, since reassembling `R2` from its orbits divides by `n`.
//!
//! `c_3 s_X s_Z` keeps its `R2` hybrid key in both modes. Untwisting it to `s_X^2` (the 3066 order) multiplies
//! the untwist noise by `s_X`, a factor `n gamma_W`, which this exact-plaintext budget cannot absorb.
//!
//! **Rank-`r` intermediates.** LoRA stage 1 needs only `r` of the `n` `Z`-coefficients of `X A`.
//! [`C127CtCt::relinearize_extract`] runs the inner products over `R2`, then keeps `r` columns of the accumulators
//! and runs `ModDown` there. The trace then runs on `r` `R`-ciphertexts instead of one `R2` ciphertext.
//!
//! **Trace over `W`.** `sigma: zeta -> zeta^3` acts on slots as a cyclic shift. `Tr = (1 + s^9)(1 + s^3 + s^6)
//! (1 + s + s^2)` costs three hoisted key-switch passes (one `ModUp`, one `ModDown` each) with `R`-sized keys for
//! `sigma^{9, 3, 6, 1, 2}`.
//!
//! **Output.** [`C127CtCt::relin_switch_out`] relinearizes the stage-2 tensor, divides by `P q_1` in one
//! `ModDown`, and switches `q_0 -> q_out` on the coefficients, so the client downloads two components modulo the
//! 38-bit [`Q_OUT`], bit-packed ([`OutCt::to_wire`]), instead of four modulo `Q`.
//!
//! **LoRA layout** (`X in Z^{T x K}`, `A in Z^{K x r}`, `B in Z^{r x N_out}`, `T <= n`, `r <= n`,
//! `N_out <= 18 n`): `K` splits into `18` slot blocks of `K_1 = ceil(K / 18)`; `ct(X)` holds token `x` in
//! `X^x` and `X[x, l K_1 + k]` in slot `l` of entry `k`; `ct(A)` holds `A[l K_1 + k, j]` in `Z^j`, slot `l`.
//! Stage 1 gives slot partials `P_l = X_l A_l`; relinearization and the trace replicate `X A` into every slot;
//! the first `r` `Z`-coefficients become `r` left-operand ciphertexts; `ct(B)` holds `B[j, l n + z]` in `Z^z`,
//! slot `l`. Stage 2 yields `X A B` with output column `l n + z` at `(slot l, X^x, Z^z)`.
//!
//! **Exactness.** Results are exact integers via two plaintext primes `t in T_PRIMES` (`t = 1 mod 127`, all 18
//! slots split) and CRT, provided `|X A B|_inf < t_0 t_1 / 2`. [`C127CtCt::lora_noise_bound_log2`] gives a
//! worst-case `l_inf` bound per stage from the exact normal-basis expansion `gamma_W`, and
//! [`C127CtCt::check_noise`] asserts the stage-2 bound is below `Q / 2` and the output bound below `q_0 / 2`.
//!
//! **Security** (`spikes/c127_ctct_lwe_estimate.py`, core-SVP): RLWE of dimension `9,216`, uniform ternary
//! secret, CBD(1) noise, largest modulus `Q P` (`162` bits): primal and dual both above 128 bits classical.
//! Ring sizes below `N_SECURE` exist for tests only.

mod rvec_switch;
#[cfg(target_arch = "x86_64")]
mod simd30;

use crate::compact_mlwe::SampleCapExceeded;
use crate::par::{par_chunks_mut, par_map};
use crate::xof::{ds, BatchCounter, Digest, FieldStream, SeedSource, Ts};
use hfhss_benches::row_ledger::RowLedger;
use hfhss_benches::{Mont64Ctx, NegacyclicNtt};
use std::path::Path;
use std::sync::Arc;

pub const DEG_W: usize = 18;
/// Data primes `q_0, q_1` and special prime `P`: each `= 1 mod 127 * 2048` (54 bits).
///
/// These are the deployed parameter set ([`Chain::deployed`]); the arithmetic reads its primes from the ring.
pub const RNS_PRIMES: [u64; 3] = [18_014_398_506_876_929, 18_014_398_492_311_553, 18_014_398_489_710_593];
/// Output prime `q_out = 1 mod 127 * 2048`, the largest such prime below `2^38` (38 bits): the downloaded
/// ciphertext lives modulo `q_out` after the switch `q_0 -> q_out`. The worst-case output bound needs
/// `q_out > 2^37.903` (see [`noise_bound`]; checked in exact integers in `lean/Hfhss/C127OutputSwitch.lean`).
pub const Q_OUT: u64 = 274_876_735_489;
/// Plaintext primes, `= 1 mod 127` (21 bits each, product `> 2^41.9`).
pub const T_PRIMES: [u64; 2] = [2_096_009, 2_091_437];
pub const N_SECURE: usize = 512;
const GEMM_KCHUNK: usize = 512;
/// Points per block of the in-place slot transform.
const SLOT_BLOCK: usize = 32;

fn mulmod(a: u64, b: u64, m: u64) -> u64 {
    ((a as u128 * b as u128) % m as u128) as u64
}

fn powmod(mut b: u64, mut e: u64, m: u64) -> u64 {
    let mut acc = 1u64;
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

fn invmod(a: u64, m: u64) -> u64 {
    powmod(a, m - 2, m)
}

fn pow3_mod127(k: usize) -> u64 {
    powmod(3, k as u64, 127)
}

/// Slot matrices modulo a prime `m = 1 mod 127`: `fwd[l][w] = sigma_l(eta_w) = omega_{(l + w) mod 18}` with
/// `omega_k = sum_{h in H_7} zeta^(3^k h)`, `H_7 = <2> < (Z/127)^*`, `zeta` a primitive 127th root mod `m`.
pub fn slot_matrices(m: u64) -> ([[u64; DEG_W]; DEG_W], [[u64; DEG_W]; DEG_W]) {
    assert_eq!((m - 1) % 127, 0);
    let zeta = (2u64..).map(|g| powmod(g, (m - 1) / 127, m)).find(|&z| z != 1).unwrap();
    let omega: [u64; DEG_W] = std::array::from_fn(|k| {
        (0..7).fold(0u64, |acc, i| (acc + powmod(zeta, (pow3_mod127(k) << i) % 127, m)) % m)
    });
    let fwd: [[u64; DEG_W]; DEG_W] = std::array::from_fn(|l| std::array::from_fn(|w| omega[(l + w) % DEG_W]));
    let mut a = fwd;
    let mut inv = [[0u64; DEG_W]; DEG_W];
    for (i, row) in inv.iter_mut().enumerate() {
        row[i] = 1;
    }
    for col in 0..DEG_W {
        let piv = (col..DEG_W).find(|&r| a[r][col] != 0).expect("slot matrix invertible");
        a.swap(piv, col);
        inv.swap(piv, col);
        let pinv = invmod(a[col][col], m);
        for k in 0..DEG_W {
            a[col][k] = mulmod(a[col][k], pinv, m);
            inv[col][k] = mulmod(inv[col][k], pinv, m);
        }
        for r in 0..DEG_W {
            if r != col && a[r][col] != 0 {
                let f = a[r][col];
                for k in 0..DEG_W {
                    a[r][k] = (a[r][k] + m - mulmod(f, a[col][k], m)) % m;
                    inv[r][k] = (inv[r][k] + m - mulmod(f, inv[col][k], m)) % m;
                }
            }
        }
    }
    (fwd, inv)
}

/// Integer structure constants `eta_a eta_b = sum_k c[a][b][k] eta_k` (using `1 = -sum_k eta_k`).
pub fn normal_basis_mul_table() -> Vec<[[i64; DEG_W]; DEG_W]> {
    let mut log3 = [0usize; 127];
    for k in 0..126 {
        log3[pow3_mod127(k) as usize] = k;
    }
    let mut table = vec![[[0i64; DEG_W]; DEG_W]; DEG_W];
    for (a, ta) in table.iter_mut().enumerate() {
        for (b, tab) in ta.iter_mut().enumerate() {
            let (mut zeros, mut cnt) = (0i64, [0i64; DEG_W]);
            for i in 0..7 {
                for j in 0..7 {
                    let e = ((pow3_mod127(a) << i) + (pow3_mod127(b) << j)) % 127;
                    if e == 0 {
                        zeros += 1;
                    } else {
                        cnt[log3[e as usize] % DEG_W] += 1;
                    }
                }
            }
            for k in 0..DEG_W {
                assert_eq!(cnt[k] % 7, 0);
                tab[k] = cnt[k] / 7 - zeros;
            }
        }
    }
    table
}

/// `gamma_W = max_k sum_{a,b} |c[a][b][k]|`, so `|x y|_inf <= gamma_W |x|_inf |y|_inf` in the normal basis.
pub fn gamma_w() -> u64 {
    let t = normal_basis_mul_table();
    (0..DEG_W).map(|k| t.iter().flatten().map(|row| row[k].unsigned_abs()).sum::<u64>()).max().unwrap()
}

/// Negacyclic NTT with Harvey lazy butterflies and Shoup twiddles (`w' = floor(w 2^64 / p)`): one
/// multiply-high and two multiply-lows per butterfly, values kept in `[0, 4p)` (`p < 2^55`) until the end.
/// Same twiddle order as [`NegacyclicNtt`] and bit-identical results on Montgomery-form inputs.
pub struct FastNtt {
    pub n: usize,
    p: u64,
    pub(crate) tw: Vec<(u64, u64)>,
    pub(crate) itw: Vec<(u64, u64)>,
    pub(crate) ninv: (u64, u64),
}

impl FastNtt {
    fn new(base: &NegacyclicNtt) -> Self {
        let p = base.ctx.q;
        assert!(p < 1 << 55);
        let shoup = |w: u64| (w, (((w as u128) << 64) / p as u128) as u64);
        let plain = |v: &Vec<u64>| v.iter().map(|&w| shoup(base.ctx.from_mont(w))).collect();
        Self { n: base.n, p, tw: plain(&base.tf_fwd), itw: plain(&base.tf_inv), ninv: shoup(base.ctx.from_mont(base.n_inv_mont)) }
    }

    /// `x w mod p` in `[0, 2p)` for any `x < 2^64`.
    #[inline(always)]
    fn mul_lazy(&self, x: u64, (w, ws): (u64, u64)) -> u64 {
        let q = ((x as u128 * ws as u128) >> 64) as u64;
        x.wrapping_mul(w).wrapping_sub(q.wrapping_mul(self.p))
    }

    #[inline(always)]
    fn reduce4(&self, x: u64) -> u64 {
        let x = if x >= 2 * self.p { x - 2 * self.p } else { x };
        if x >= self.p { x - self.p } else { x }
    }

    pub fn forward(&self, a: &mut [u64]) {
        #[cfg(target_arch = "x86_64")]
        if self.p < 1 << 30 && self.n >= 16 && is_x86_feature_detected!("avx512f") {
            // SAFETY: runtime instruction check and prime bound above.
            return unsafe { simd30::transform::<false>(self, a) };
        }
        let (n, p2) = (self.n, 2 * self.p);
        let (mut t, mut m) = (n >> 1, 1usize);
        while m < n {
            for i in 0..m {
                let w = self.tw[m + i];
                let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                    let uu = if *u >= p2 { *u - p2 } else { *u };
                    let vv = self.mul_lazy(*v, w);
                    *u = uu + vv;
                    *v = uu + p2 - vv;
                }
            }
            m <<= 1;
            t >>= 1;
        }
        for x in a.iter_mut() {
            *x = self.reduce4(*x);
        }
    }

    pub fn inverse(&self, a: &mut [u64]) {
        #[cfg(target_arch = "x86_64")]
        if self.p < 1 << 30 && self.n >= 16 && is_x86_feature_detected!("avx512f") {
            // SAFETY: runtime instruction check and prime bound above.
            return unsafe { simd30::transform::<true>(self, a) };
        }
        let (n, p2) = (self.n, 2 * self.p);
        let (mut t, mut m) = (1usize, n >> 1);
        while m >= 1 {
            for i in 0..m {
                let w = self.itw[m + i];
                let (lo, hi) = a[2 * i * t..2 * i * t + 2 * t].split_at_mut(t);
                for (u, v) in lo.iter_mut().zip(hi.iter_mut()) {
                    let (uu, vv) = (*u, *v);
                    let s = uu + vv;
                    *u = if s >= p2 { s - p2 } else { s };
                    *v = self.mul_lazy(uu + p2 - vv, w);
                }
            }
            t <<= 1;
            m >>= 1;
        }
        for x in a.iter_mut() {
            *x = self.reduce4(self.mul_lazy(*x, self.ninv));
        }
    }

    /// The same transforms with every element replaced by a `len`-wide strip: element `r` is
    /// `row(r)[..len]`, so a butterfly runs over whole strips.
    fn forward_strips<'a>(&self, row: impl Fn(usize) -> &'a mut [u64]) {
        let (n, p2) = (self.n, 2 * self.p);
        let (mut t, mut m) = (n >> 1, 1usize);
        while m < n {
            for i in 0..m {
                let w = self.tw[m + i];
                for j in 2 * i * t..2 * i * t + t {
                    for (u, v) in row(j).iter_mut().zip(row(j + t).iter_mut()) {
                        let uu = if *u >= p2 { *u - p2 } else { *u };
                        let vv = self.mul_lazy(*v, w);
                        *u = uu + vv;
                        *v = uu + p2 - vv;
                    }
                }
            }
            m <<= 1;
            t >>= 1;
        }
        for r in 0..n {
            for x in row(r) {
                *x = self.reduce4(*x);
            }
        }
    }

    fn inverse_strips<'a>(&self, row: impl Fn(usize) -> &'a mut [u64]) {
        let (n, p2) = (self.n, 2 * self.p);
        let (mut t, mut m) = (1usize, n >> 1);
        while m >= 1 {
            for i in 0..m {
                let w = self.itw[m + i];
                for j in 2 * i * t..2 * i * t + t {
                    for (u, v) in row(j).iter_mut().zip(row(j + t).iter_mut()) {
                        let (uu, vv) = (*u, *v);
                        let s = uu + vv;
                        *u = if s >= p2 { s - p2 } else { s };
                        *v = self.mul_lazy(uu + p2 - vv, w);
                    }
                }
            }
            t <<= 1;
            m >>= 1;
        }
        for r in 0..n {
            for x in row(r) {
                *x = self.reduce4(self.mul_lazy(*x, self.ninv));
            }
        }
    }
}

/// A Hankel slot matrix `M[l][w] = h_{(l + w) mod 18}` as the cyclic convolution `y = h * x~`
/// (`x~_v = x_{-v}`), evaluated by CRT over `x^18 - 1 = Phi_1 Phi_2 Phi_3 Phi_6 Phi_9 Phi_18`: the reductions and
/// reconstructions are additions, and the six fixed products cost `1 + 1 + 4 + 4 + 36 + 36 = 82` multiplications
/// in place of `324`. The reconstruction's divisions by `2` and `3` are folded into the leaf matrices (Montgomery).
#[derive(Clone)]
pub(crate) struct SlotConv {
    /// `Phi_1`, `Phi_2` (`x -/+ 1`), scaled by `1 / 18`.
    pub(crate) l1: [u64; 2],
    /// `Phi_3`, `Phi_6` (`x^2 +/- x + 1`), scaled by `1 / 18`.
    pub(crate) l2: [[[u64; 2]; 2]; 2],
    /// `Phi_9`, `Phi_18` (`x^6 +/- x^3 + 1`), scaled by `1 / 6`.
    pub(crate) l6: [[[u64; 6]; 6]; 2],
}

impl SlotConv {
    /// `mat` in canonical form (not Montgomery); panics unless it is Hankel.
    fn new(mat: &[[u64; DEG_W]; DEG_W], p: u64, ctx: &Mont64Ctx) -> Self {
        for l in 0..DEG_W {
            for w in 0..DEG_W {
                assert_eq!(mat[l][w], mat[0][(l + w) % DEG_W], "slot matrix is not Hankel");
            }
        }
        let h = mat[0];
        // `(h * x^c mod f)` coefficient `r`, `f` monic with coefficients `f[0..=d]` in `{-1, 0, 1}`.
        let leaf = |f: &[i64], scale: u64| -> Vec<Vec<u64>> {
            let d = f.len() - 1;
            let reduce = |mut v: Vec<u64>| -> Vec<u64> {
                for top in (d..v.len()).rev() {
                    let c = v[top];
                    v[top] = 0;
                    for (k, &fk) in f[..d].iter().enumerate() {
                        let pos = top - d + k;
                        // `x^d = -sum_{k<d} f_k x^k`.
                        v[pos] = match fk {
                            1 => (v[pos] + p - c) % p,
                            -1 => (v[pos] + c) % p,
                            _ => v[pos],
                        };
                    }
                }
                v.truncate(d);
                v
            };
            let hf = reduce(h.to_vec());
            (0..d)
                .map(|r| {
                    (0..d)
                        .map(|c| {
                            let mut v = vec![0u64; 2 * d];
                            v[c..c + d].copy_from_slice(&hf);
                            ctx.to_mont(mulmod(reduce(v)[r], scale, p))
                        })
                        .collect()
                })
                .collect()
        };
        let (s18, s6) = (invmod(18 % p, p), invmod(6 % p, p));
        let m1 = [leaf(&[-1, 1], s18), leaf(&[1, 1], s18)];
        let m2 = [leaf(&[1, 1, 1], s18), leaf(&[1, -1, 1], s18)];
        let m6 = [leaf(&[1, 0, 0, 1, 0, 0, 1], s6), leaf(&[1, 0, 0, -1, 0, 0, 1], s6)];
        Self {
            l1: std::array::from_fn(|i| m1[i][0][0]),
            l2: std::array::from_fn(|i| std::array::from_fn(|r| std::array::from_fn(|c| m2[i][r][c]))),
            l6: std::array::from_fn(|i| std::array::from_fn(|r| std::array::from_fn(|c| m6[i][r][c]))),
        }
    }

    /// `y_l = sum_w h_{l + w} x_w` for canonical Montgomery `x`; canonical output.
    #[inline(always)]
    fn apply(&self, ctx: &Mont64Ctx, p: u64, x: &[u64; DEG_W]) -> [u64; DEG_W] {
        // `x~_v = x_{-v}`; reduce modulo `x^9 -/+ 1` (each `< 2p`).
        let xt = |v: usize| x[(DEG_W - v) % DEG_W];
        let a: [u64; 9] = std::array::from_fn(|k| xt(k) + xt(k + 9));
        let b: [u64; 9] = std::array::from_fn(|k| xt(k) + p - xt(k + 9));
        let p2 = 2 * p;
        // `y = x^3`: modulo `y -/+ 1` (`< 6p`) and `y^2 +/- y + 1` (`< 4p`).
        let sa: [u64; 3] = std::array::from_fn(|k| a[k] + a[k + 3] + a[k + 6]);
        let ta: [u64; 6] = std::array::from_fn(|k| if k < 3 { a[k] + p2 - a[k + 6] } else { a[k] + p2 - a[k + 3] });
        let sb: [u64; 3] = std::array::from_fn(|k| b[k] + p2 - b[k + 3] + b[k + 6]);
        let tb: [u64; 6] = std::array::from_fn(|k| if k < 3 { b[k] + p2 - b[k + 6] } else { b[k] + b[k + 3] });
        // Modulo `x -/+ 1` (`< 18p`) and `x^2 +/- x + 1` (`< 12p`).
        let p6 = 6 * p;
        let r1 = [sa[0] + sa[1] + sa[2], sb[0] + p6 - sb[1] + sb[2]];
        let r2 = [[sa[0] + p6 - sa[2], sa[1] + p6 - sa[2]], [sb[0] + p6 - sb[2], sb[1] + sb[2]]];
        // Leaf products (`<= 6 * 18p * p < p 2^64` since `p < 2^57`), canonical.
        let red = |acc: u128| {
            let v = ctx.redc(acc);
            if v >= p { v - p } else { v }
        };
        let o1: [u64; 2] = std::array::from_fn(|i| red(self.l1[i] as u128 * r1[i] as u128));
        let o2: [[u64; 2]; 2] = std::array::from_fn(|i| {
            std::array::from_fn(|r| red(self.l2[i][r][0] as u128 * r2[i][0] as u128 + self.l2[i][r][1] as u128 * r2[i][1] as u128))
        });
        let t6 = [ta, tb];
        let o6: [[u64; 6]; 2] = std::array::from_fn(|i| {
            std::array::from_fn(|r| red((0..6).map(|c| self.l6[i][r][c] as u128 * t6[i][c] as u128).sum()))
        });
        // Reconstruct modulo `x^3 -/+ 1` (`< 6p`).
        let s2a = o1[0] + p2 - o2[0][0] - o2[0][1];
        let sa = [3 * o2[0][0] + s2a, 3 * o2[0][1] + s2a, s2a];
        let s2b = o1[1] + p - o2[1][0] + o2[1][1];
        let sb = [3 * o2[1][0] + s2b, 3 * o2[1][1] + 3 * p - s2b, s2b];
        // Modulo `y^3 -/+ 1`, i.e. `x^9 -/+ 1` (`< 11p`).
        let mut a = [0u64; 9];
        let mut b = [0u64; 9];
        for k in 0..3 {
            let a2 = sa[k] + p2 - o6[0][k] - o6[0][k + 3];
            a[k] = 3 * o6[0][k] + a2;
            a[k + 3] = 3 * o6[0][k + 3] + a2;
            a[k + 6] = a2;
            let b2 = sb[k] + p - o6[1][k] + o6[1][k + 3];
            b[k] = 3 * o6[1][k] + b2;
            b[k + 3] = 3 * o6[1][k + 3] + 8 * p - b2;
            b[k + 6] = b2;
        }
        // Modulo `x^18 - 1` (`< 22p`), then canonical.
        let canon = |mut v: u64| {
            for m in [16, 8, 4, 2, 1] {
                if v >= m * p {
                    v -= m * p;
                }
            }
            v
        };
        std::array::from_fn(|l| if l < 9 { canon(a[l] + b[l]) } else { canon(a[l - 9] + 11 * p - b[l - 9]) })
    }
}

pub struct PrimeRing {
    pub p: u64,
    pub ntt: NegacyclicNtt,
    pub fntt: FastNtt,
    /// The slot matrices themselves (Montgomery); the transforms use [`SlotConv`], tests compare against these.
    #[cfg_attr(not(test), allow(dead_code))]
    fwd: [[u64; DEG_W]; DEG_W],
    #[cfg_attr(not(test), allow(dead_code))]
    inv: [[u64; DEG_W]; DEG_W],
    pub(crate) fwd_conv: SlotConv,
    pub(crate) inv_conv: SlotConv,
}

impl PrimeRing {
    fn new(p: u64, n: usize) -> Self {
        let ntt = NegacyclicNtt::new(n, p);
        let (f, i) = slot_matrices(p);
        let c = ntt.ctx;
        let fntt = FastNtt::new(&ntt);
        let (fwd_conv, inv_conv) = (SlotConv::new(&f, p, &c), SlotConv::new(&i, p, &c));
        Self { p, fwd: f.map(|r| r.map(|v| c.to_mont(v))), inv: i.map(|r| r.map(|v| c.to_mont(v))), ntt, fntt, fwd_conv, inv_conv }
    }

    #[inline(always)]
    pub fn ctx(&self) -> &Mont64Ctx {
        &self.ntt.ctx
    }

    /// Montgomery form of `v mod p` for any `i64` (`|v| r2 < p 2^64`).
    #[inline(always)]
    pub fn from_i64(&self, v: i64) -> u64 {
        let m = self.ctx().redc(v.unsigned_abs() as u128 * self.ctx().r2 as u128);
        if v < 0 && m != 0 { self.p - m } else { m }
    }

    /// Montgomery form of `v mod p` for any `i128`.
    #[inline(always)]
    pub fn from_i128(&self, v: i128) -> u64 {
        self.ctx().to_mont(v.rem_euclid(self.p as i128) as u64)
    }

    #[inline(always)]
    pub fn centered(&self, mont: u64) -> i64 {
        let r = self.ctx().from_mont(mont);
        if r > self.p / 2 { r as i64 - self.p as i64 } else { r as i64 }
    }

    #[inline(always)]
    fn add(&self, a: u64, b: u64) -> u64 {
        let s = a + b;
        if s >= self.p { s - self.p } else { s }
    }

    #[inline(always)]
    fn sub(&self, a: u64, b: u64) -> u64 {
        if a >= b { a - b } else { a + self.p - b }
    }

    #[inline(always)]
    fn mul(&self, a: u64, b: u64) -> u64 {
        self.ctx().mul(a, b)
    }

    /// `buf[l][p0 + k] <- sum_w M[l][w] buf[w][p0 + k]` for `k < len <= SLOT_BLOCK`, `M` the forward or inverse
    /// slot matrix ([`SlotConv`]): the 18 planes of one point block are read once into `tmp` and written back
    /// in place.
    ///
    /// # Safety
    /// `base` points to `18 * plane` values and no other thread touches points `p0..p0 + len` of any plane.
    #[inline(always)]
    unsafe fn slot_points(&self, inverse: bool, base: *mut u64, plane: usize, p0: usize, len: usize) {
        let conv = if inverse { &self.inv_conv } else { &self.fwd_conv };
        let mut tmp = [[0u64; SLOT_BLOCK]; DEG_W];
        for (w, tw) in tmp.iter_mut().enumerate() {
            // SAFETY: in bounds by the caller's contract; only this call accesses these points.
            tw[..len].copy_from_slice(unsafe { std::slice::from_raw_parts(base.add(w * plane + p0), len) });
        }
        for k in 0..len {
            let y = conv.apply(self.ctx(), self.p, &std::array::from_fn(|w| tmp[w][k]));
            for (tw, &v) in tmp.iter_mut().zip(&y) {
                tw[k] = v;
            }
        }
        for (l, tl) in tmp.iter().enumerate() {
            // SAFETY: as above.
            unsafe { std::slice::from_raw_parts_mut(base.add(l * plane + p0), len) }.copy_from_slice(&tl[..len]);
        }
    }

    /// `buf[l][.] <- sum_w mat[l][w] buf[w][.]` over `18` planes of `plane` points, in place, in parallel over
    /// point blocks (each block's 18 planes are read and written once).
    pub(crate) fn slot_apply(&self, inverse: bool, buf: &mut [u64], plane: usize) {
        assert_eq!(buf.len(), DEG_W * plane);
        let base = SyncPtr(buf.as_mut_ptr());
        let per_task = SLOT_BLOCK * 16;
        par_map(plane.div_ceil(per_task), |task| {
            let end = ((task + 1) * per_task).min(plane);
            for p0 in (task * per_task..end).step_by(SLOT_BLOCK) {
                // SAFETY: tasks own disjoint point ranges; `buf` outlives the scoped workers.
                unsafe { self.slot_points(inverse, base.get(), plane, p0, SLOT_BLOCK.min(end - p0)) };
            }
        });
    }

    /// The same map on one `R` element (`plane = n`), on the calling thread.
    fn slot_apply_block(&self, inverse: bool, blk: &mut [u64], plane: usize) {
        assert_eq!(blk.len(), DEG_W * plane);
        #[cfg(target_arch = "x86_64")]
        if self.p < 1 << 30 && plane % 8 == 0 && is_x86_feature_detected!("avx512f") {
            // SAFETY: detected CPU feature and complete eight-word strips.
            return unsafe { simd30::slots(self, inverse, blk, plane) };
        }
        for p0 in (0..plane).step_by(SLOT_BLOCK) {
            // SAFETY: `blk` holds `18 * plane` values and is exclusively borrowed.
            unsafe { self.slot_points(inverse, blk.as_mut_ptr(), plane, p0, SLOT_BLOCK.min(plane - p0)) };
        }
    }

    /// Negacyclic NTT along each contiguous length-`n` row.
    pub(crate) fn ntt_rows(&self, buf: &mut [u64], inverse: bool) {
        let n = self.ntt.n;
        par_chunks_mut(buf, n * (4096 / n).max(1), |_, rows| {
            for row in rows.chunks_exact_mut(n) {
                if inverse { self.fntt.inverse(row) } else { self.fntt.forward(row) }
            }
        });
    }

    /// Negacyclic NTT along the row index of each `n x n` plane: whole-row butterflies, split into
    /// independent `COL_BLOCK`-wide column strips so all cores share every plane.
    pub(crate) fn ntt_cols(&self, buf: &mut [u64], inverse: bool) {
        const COL_BLOCK: usize = 128;
        let n = self.ntt.n;
        let cb = COL_BLOCK.min(n);
        let strips = n / cb;
        let planes = buf.len() / (n * n);
        let base = SyncPtr(buf.as_mut_ptr());
        par_map(planes * strips, |task| {
            let (pl, z0) = (task / strips, (task % strips) * cb);
            // SAFETY: task `(pl, z0)` touches only columns `z0..z0 + cb` of plane `pl`; tasks are disjoint and
            // `buf` outlives the scoped workers.
            let row = |r: usize| unsafe { std::slice::from_raw_parts_mut(base.get().add(pl * n * n + r * n + z0), cb) };
            if inverse { self.fntt.inverse_strips(row) } else { self.fntt.forward_strips(row) }
        });
    }

    /// Encode an X-constant polynomial. The X transform broadcasts
    /// each of these W-plane residues unchanged to all n points.
    pub(crate) fn eval_constant_x(&self, coefficients: &[i128; DEG_W]) -> [u64; DEG_W] {
        let mut values = coefficients.map(|v| self.from_i128(v));
        self.slot_apply_block(false, &mut values, 1);
        values
    }

    fn fwd_block(&self, blk: &mut [u64]) {
        let n = self.ntt.n;
        self.slot_apply_block(false, blk, n);
        for row in blk.chunks_exact_mut(n) {
            self.fntt.forward(row);
        }
    }

    fn inv_block(&self, blk: &mut [u64]) {
        let n = self.ntt.n;
        for row in blk.chunks_exact_mut(n) {
            self.fntt.inverse(row);
        }
        self.slot_apply_block(true, blk, n);
    }
}

#[derive(Clone, Copy)]
struct SyncPtr(*mut u64);
// SAFETY: only used for disjoint per-task regions inside `par_map` scopes.
unsafe impl Send for SyncPtr {}
unsafe impl Sync for SyncPtr {}
impl SyncPtr {
    fn get(self) -> *mut u64 {
        self.0
    }
}

/// `out[i] = f(src[i])`, parallel over `2^14`-element chunks.
fn par_map_slice<T: Sync, U: Send + Default + Clone>(src: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    par_map_index(src.len(), |i| f(&src[i]))
}

/// `out[i] = f(i)`, parallel over `2^14`-element chunks.
fn par_map_index<U: Send + Default + Clone>(len: usize, f: impl Fn(usize) -> U + Sync) -> Vec<U> {
    const CH: usize = 1 << 14;
    let mut out = vec![U::default(); len];
    par_chunks_mut(&mut out, CH, |c, dst| {
        for (i, d) in dst.iter_mut().enumerate() {
            *d = f(c * CH + i);
        }
    });
    out
}

/// Layout of a buffer in the evaluation domain.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shape {
    /// One `R2` element, `[(l n + x) n + z]`.
    R2,
    /// `k` `R` elements, `[kk * 18 n + l n + x]`.
    RVec(usize),
}

impl Shape {
    /// Points sharing one `(slot, x)` pair: the `Z` fiber for `R2`, a single point for `R`.
    fn fiber(self, n: usize) -> usize {
        match self {
            Shape::R2 => n,
            Shape::RVec(_) => 1,
        }
    }

    pub fn len(self, ring: &C127Ring) -> usize {
        match self {
            Shape::R2 => ring.r2len(),
            Shape::RVec(k) => k * ring.rlen(),
        }
    }
}

/// A modulus chain: data primes `q_0 .. q_{l-1}` (a ciphertext at level `lvl` lives modulo
/// `q_0 ... q_{lvl-1}`; modulus switching drops the last one), special primes for hybrid key switching, and an
/// optional output prime. Every prime is `= 1 mod 127 * 2n` and below `2^55`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Chain {
    pub data: Vec<u64>,
    pub special: Vec<u64>,
    pub out: Option<u64>,
}

impl Chain {
    /// The deployed LoRA parameter set: `q_0, q_1`, one special prime `P`, and `q_out`.
    pub fn deployed() -> Self {
        Self { data: RNS_PRIMES[..2].to_vec(), special: vec![RNS_PRIMES[2]], out: Some(Q_OUT) }
    }

    /// Hardware-native 30-bit RNS chain (`p_j < 2^30`, `p_j = 1 mod 127 * 2n`): `x + y < 2^31` fits
    /// signed `int32` on TPU VPU and unsigned `uint32` Montgomery arithmetic on RDNA2 GPU.
    pub fn rns30(n: usize, l_data: usize, l_special: usize) -> Self {
        assert!(l_data >= 2 && l_special >= 1);
        let all = Self::primes_below(n, 30, l_data + l_special, &[]);
        Self {
            data: all[..l_data].to_vec(),
            special: all[l_data..].to_vec(),
            out: None,
        }
    }

    /// `count` primes `= 1 mod 127 * 2n` below `2^bits`, largest first, skipping `exclude`.
    pub fn primes_below(n: usize, bits: u32, count: usize, exclude: &[u64]) -> Vec<u64> {
        let step = 127 * 2 * n as u64;
        let mut v = ((1u64 << bits) - 1) / step * step + 1;
        let mut out = Vec::with_capacity(count);
        while out.len() < count {
            assert!(v > step, "not enough primes = 1 mod {step} below 2^{bits}");
            if is_prime_u64(v) && !exclude.contains(&v) {
                out.push(v);
            }
            v -= step;
        }
        out
    }
}

/// Deterministic Miller-Rabin for `u64`.
pub fn is_prime_u64(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n % p == 0 {
            return n == p;
        }
    }
    let (mut d, mut r) = (n - 1, 0);
    while d % 2 == 0 {
        d /= 2;
        r += 1;
    }
    'w: for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = powmod(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        for _ in 1..r {
            x = mulmod(x, x, n);
            if x == n - 1 {
                continue 'w;
            }
        }
        return false;
    }
    true
}

/// The digit structure of a hybrid key-switching key: data primes `groups[i] = (start, end)` form digit `i`
/// (`[c]_{q_start ... q_{end-1}}`, extended to the other primes by centered fast basis conversion, exact for a
/// one-prime group), and `specials` (indices into [`C127Ring::pr`]) form `P`. A ciphertext at level `lvl` uses the
/// groups truncated to `lvl` and the primes `0..lvl` followed by `specials` (its `Q P` basis).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KsLayout {
    pub groups: Vec<(usize, usize)>,
    pub specials: Vec<usize>,
}

impl KsLayout {
    /// One digit per data prime of `0..lvl`, with every special prime of the ring (the deployed layout).
    pub fn per_prime(ring: &C127Ring, lvl: usize) -> Self {
        Self { groups: (0..lvl).map(|i| (i, i + 1)).collect(), specials: ring.specials.clone() }
    }

    /// Digits of `alpha` consecutive data primes over `0..lvl`, with the given special primes.
    pub fn grouped(lvl: usize, alpha: usize, specials: Vec<usize>) -> Self {
        assert!(alpha >= 1 && !specials.is_empty());
        Self { groups: (0..lvl).step_by(alpha).map(|s| (s, (s + alpha).min(lvl))).collect(), specials }
    }

    /// Number of data primes the key covers.
    pub fn top(&self) -> usize {
        self.groups.last().map_or(0, |g| g.1)
    }

    /// Groups truncated to a ciphertext at level `lvl`.
    pub fn at(&self, lvl: usize) -> Vec<(usize, usize)> {
        assert!(lvl <= self.top(), "ciphertext level {lvl} above the key's {}", self.top());
        self.groups.iter().filter(|g| g.0 < lvl).map(|&(s, e)| (s, e.min(lvl))).collect()
    }

    /// Ring prime indices of the `Q P` basis at level `lvl`.
    pub fn qp(&self, lvl: usize) -> Vec<usize> {
        (0..lvl).chain(self.specials.iter().copied()).collect()
    }

    /// Position of ring prime `j` of the `Q P` basis at level `lvl` within the key's own basis.
    fn key_pos(&self, lvl: usize, pos: usize) -> usize {
        if pos < lvl { pos } else { self.top() + pos - lvl }
    }
}

/// RNS context for `R` and `R2` at ring degree `n`, over a [`Chain`].
pub struct C127Ring {
    pub n: usize,
    /// Data primes, then special primes, then the output prime.
    pub pr: Vec<PrimeRing>,
    /// Number of data primes.
    pub l: usize,
    /// Indices of the special primes in [`Self::pr`].
    pub specials: Vec<usize>,
    /// Index of the output prime, if the chain has one.
    pub out: Option<usize>,
    pub gamma_w: u64,
    /// `exp_of[j][x] = e`: NTT output `x` modulo prime `j` is the evaluation at `omega_j^e`, `e` odd mod `2n`.
    pub exp_of: Vec<Vec<usize>>,
    /// Inverse of `exp_of` on odd exponents.
    idx_of: Vec<Vec<usize>>,
}

/// Exponents `e(x)` with `NTT(f)[x] = f(omega^e(x))`, `omega` = the evaluation point of output `0`.
fn ntt_exponents(pr: &PrimeRing, n: usize) -> (Vec<usize>, Vec<usize>) {
    let c = pr.ctx();
    let mut v = vec![0u64; n];
    v[1] = c.to_mont(1);
    pr.fntt.forward(&mut v);
    let pts: Vec<u64> = v.iter().map(|&x| c.from_mont(x)).collect();
    let mut by_val = std::collections::HashMap::new();
    let mut acc = 1u64;
    for e in 0..2 * n {
        by_val.insert(acc, e);
        acc = mulmod(acc, pts[0], pr.p);
    }
    assert!(acc == 1 && by_val.len() == 2 * n, "output 0 must be a primitive 2n-th root");
    let exp: Vec<usize> = pts.iter().map(|w| by_val[w]).collect();
    let mut idx = vec![usize::MAX; 2 * n];
    for (x, &e) in exp.iter().enumerate() {
        assert!(e % 2 == 1 && idx[e] == usize::MAX);
        idx[e] = x;
    }
    (exp, idx)
}

impl C127Ring {
    /// The deployed chain ([`Chain::deployed`]) at ring degree `n`.
    pub fn new(n: usize) -> Self {
        Self::with_chain(n, &Chain::deployed())
    }

    pub fn with_chain(n: usize, chain: &Chain) -> Self {
        assert!(n.is_power_of_two() && (4..=1 << 15).contains(&n));
        assert!(!chain.data.is_empty() && !chain.special.is_empty());
        let all: Vec<u64> = chain.data.iter().chain(&chain.special).chain(chain.out.iter()).copied().collect();
        for (i, &p) in all.iter().enumerate() {
            assert!(p < 1 << 55 && (p - 1) % (127 * 2 * n as u64) == 0, "prime {p} is not = 1 mod 127 * 2n below 2^55");
            assert!(!all[..i].contains(&p), "prime {p} repeated in the chain");
        }
        let pr: Vec<PrimeRing> = all.iter().map(|&p| PrimeRing::new(p, n)).collect();
        let (exp_of, idx_of) = pr.iter().map(|p| ntt_exponents(p, n)).unzip();
        let (l, k) = (chain.data.len(), chain.special.len());
        Self { n, pr, l, specials: (l..l + k).collect(), out: chain.out.map(|_| l + k), gamma_w: gamma_w(), exp_of, idx_of }
    }

    /// Index of the output prime; the deployed output path needs one.
    pub fn out_idx(&self) -> usize {
        self.out.expect("this chain has no output prime")
    }

    /// The single special prime of the deployed layout.
    pub fn sp(&self) -> usize {
        assert_eq!(self.specials.len(), 1, "the deployed path has one special prime");
        self.specials[0]
    }

    /// `log2` of `q_0 ... q_{lvl-1}`.
    pub fn log2_q(&self, lvl: usize) -> f64 {
        self.pr[..lvl].iter().map(|p| (p.p as f64).log2()).sum()
    }

    /// Whether every prime of this ring fits strictly below `2^30` (native `i32`/`u32` RNS datapath).
    pub fn is_rns30(&self) -> bool {
        self.pr.iter().all(|p| p.p < (1u64 << 30))
    }

    /// Exact single-prime CKKS `ModDown` rescaling of an [`RVecCt`]: divides every component by the top
    /// active prime `q_{lvl-1}` (`c' = (c - [c]_{q_top}) / q_top`), consuming one RNS limb with `0` key
    /// switches and `0` client round-trips.
    pub fn rescale_mod_down_rvec(&self, ct: &RVecCt) -> RVecCt {
        let lvl = ct.b.len();
        assert!(lvl >= 2 && ct.a.len() == lvl, "rescale_mod_down_rvec requires at least 2 active limbs");
        let sh = Shape::RVec(ct.k);
        let b = self.mod_down(ct.b.clone(), sh, 1, &[lvl - 1]);
        let a = self.mod_down(ct.a.clone(), sh, 1, &[lvl - 1]);
        RVecCt { k: ct.k, b, a, seed_a: None }
    }

    pub fn rlen(&self) -> usize {
        DEG_W * self.n
    }

    pub fn r2len(&self) -> usize {
        DEG_W * self.n * self.n
    }

    /// `Q = q_0 q_1` of the deployed two-prime chain.
    pub fn q_data(&self) -> u128 {
        assert_eq!(self.l, 2, "q_data is the deployed two-prime modulus");
        self.pr[0].p as u128 * self.pr[1].p as u128
    }

    /// NTT index of `omega_j^(h e(x))`: `(X -> X^h)(f)[x] = f[galois_index(j, h, x)]` in the evaluation domain.
    #[inline(always)]
    pub fn galois_index(&self, j: usize, h: usize, x: usize) -> usize {
        self.idx_of[j][(h * self.exp_of[j][x]) & (2 * self.n - 1)]
    }

    /// One `R` element, on the calling thread.
    pub fn fwd_r(&self, j: usize, buf: &mut [u64]) {
        self.pr[j].fwd_block(buf);
    }

    pub fn inv_r(&self, j: usize, buf: &mut [u64]) {
        self.pr[j].inv_block(buf);
    }

    pub fn fwd_r2(&self, j: usize, buf: &mut Vec<u64>) {
        let pr = &self.pr[j];
        pr.slot_apply(false, buf, self.n * self.n);
        pr.ntt_rows(buf, false);
        pr.ntt_cols(buf, false);
    }

    pub fn inv_r2(&self, j: usize, buf: &mut Vec<u64>) {
        let pr = &self.pr[j];
        pr.ntt_cols(buf, true);
        pr.ntt_rows(buf, true);
        pr.slot_apply(true, buf, self.n * self.n);
    }

    pub fn fwd(&self, j: usize, shape: Shape, buf: &mut Vec<u64>) {
        match shape {
            Shape::R2 => self.fwd_r2(j, buf),
            Shape::RVec(_) => par_chunks_mut(buf, self.rlen(), |_, b| self.pr[j].fwd_block(b)),
        }
    }

    pub fn inv(&self, j: usize, shape: Shape, buf: &mut Vec<u64>) {
        match shape {
            Shape::R2 => self.inv_r2(j, buf),
            Shape::RVec(_) => par_chunks_mut(buf, self.rlen(), |_, b| self.pr[j].inv_block(b)),
        }
    }

    fn uniform(&self, st: &mut FieldStream, j: usize, out: &mut [u64]) {
        let p = self.pr[j].p;
        for v in out {
            *v = st.next_below(p);
        }
    }

    fn par_zip2(&self, a: &mut [u64], b: &[u64], f: impl Fn(&mut u64, u64) + Sync) {
        let chunk = 1 << 14;
        par_chunks_mut(a, chunk, |c, dst| {
            for (d, &s) in dst.iter_mut().zip(&b[c * chunk..]) {
                f(d, s);
            }
        });
    }

    /// The first `r` `Z`-coefficients of an `R2` element (`X` and slots stay evaluated) as `r` `R` elements.
    fn extract_cols(&self, j: usize, buf: &[u64], r: usize) -> Vec<u64> {
        let (n, rl) = (self.n, self.rlen());
        assert!(r <= n);
        let mut zc = buf.to_vec();
        self.pr[j].ntt_rows(&mut zc, true);
        let mut out = vec![0u64; r * rl];
        par_chunks_mut(&mut out, rl, |zz, dst| {
            for (row, d) in dst.iter_mut().enumerate() {
                *d = zc[row * n + zz];
            }
        });
        out
    }

    /// `(X -> X^h, W -> sigma^rot(W))` of one `R` element in the evaluation domain modulo prime `j`:
    /// entry `(l, x)` of the result is entry `((l + rot) mod 18, galois_index(j, h, x))` of `v`.
    pub fn automorphism_eval(&self, j: usize, v: &[u64], h: usize, rot: usize) -> Vec<u64> {
        let n = self.n;
        assert_eq!(v.len(), self.rlen());
        let perm: Vec<usize> = (0..n).map(|x| self.galois_index(j, h, x)).collect();
        let mut out = vec![0u64; v.len()];
        for (l, dl) in out.chunks_exact_mut(n).enumerate() {
            let src = &v[((l + rot) % DEG_W) * n..((l + rot) % DEG_W + 1) * n];
            for (d, &px) in dl.iter_mut().zip(&perm) {
                *d = src[px];
            }
        }
        out
    }

    /// Rotates the `18` slot planes of every element left by `j` (`sigma^j`, `zeta -> zeta^(3^j)`).
    fn sigma_slots(&self, v: &mut [u64], j: usize, shape: Shape) {
        match shape {
            Shape::R2 => v.rotate_left((j % DEG_W) * self.n * self.n),
            Shape::RVec(_) => par_chunks_mut(v, self.rlen(), |_, b| b.rotate_left((j % DEG_W) * self.n)),
        }
    }
}

impl C127Ring {
    /// Zero accumulators over the `Q P` basis of level `lvl` with `k` special primes.
    pub fn zero_qp(&self, shape: Shape, lvl: usize, k: usize) -> QpPair {
        std::array::from_fn(|_| vec![vec![0u64; shape.len(self)]; lvl + k])
    }

    /// `(u - delta) / P` over the data primes, `u` given over `0..lvl` followed by `specials` (whose product is
    /// `P`), `delta = T [u T^{-1}]_P` by centered fast basis conversion: `delta = 0 (mod T)` and
    /// `delta = u (mod P)`, so the result is unchanged modulo `T` and differs from `u / P` by at most
    /// `T (1/2 + k / 2)` per coefficient. Exact rounding for one special prime.
    pub fn mod_down(&self, mut u: Vec<Vec<u64>>, shape: Shape, tmul: u64, specials: &[usize]) -> Vec<Vec<u64>> {
        let k = specials.len();
        assert!(k >= 1 && u.len() > k);
        let lvl = u.len() - k;
        let sp: Vec<u64> = specials.iter().map(|&j| self.pr[j].p).collect();
        let phat_mod = |i: usize, m: u64| (0..k).filter(|&o| o != i).fold(1u64, |acc, o| mulmod(acc, sp[o] % m, m));
        let ws: Vec<Vec<i64>> = (0..k)
            .map(|i| {
                let (sj, pp) = (specials[i], &self.pr[specials[i]]);
                let mut r = std::mem::take(&mut u[lvl + i]);
                self.inv(sj, shape, &mut r);
                let c = pp.ctx().to_mont(mulmod(invmod(tmul % pp.p, pp.p), invmod(phat_mod(i, pp.p), pp.p), pp.p));
                par_map_slice(&r, |&v| pp.centered(pp.mul(v, c)))
            })
            .collect();
        (0..lvl)
            .map(|j| {
                let pr = &self.pr[j];
                let coef: Vec<u64> = (0..k).map(|i| pr.ctx().to_mont(mulmod(tmul % pr.p, phat_mod(i, pr.p), pr.p))).collect();
                let pmod = sp.iter().fold(1u64, |acc, &q| mulmod(acc, q % pr.p, pr.p));
                let pinv = pr.ctx().to_mont(invmod(pmod, pr.p));
                let mut delta: Vec<u64> = if k == 1 {
                    par_map_slice(&ws[0], |&wv| pr.mul(pr.from_i64(wv), coef[0]))
                } else {
                    par_map_index(ws[0].len(), |x| (0..k).fold(0u64, |acc, i| pr.add(acc, pr.mul(pr.from_i64(ws[i][x]), coef[i]))))
                };
                self.fwd(j, shape, &mut delta);
                let mut v = std::mem::take(&mut u[j]);
                self.par_zip2(&mut v, &delta, |d, s| *d = pr.mul(pr.sub(*d, s), pinv));
                v
            })
            .collect()
    }

    /// Digits of `c` (level `c.len()`) for `layout`, each in the evaluation domain over the `Q P` basis:
    /// `[digit][position in layout.qp(lvl)]`. Digit `i` is `sum_{m in group} [c_m Qhat_m^{-1}]_{q_m} Qhat_m`
    /// (centered), which is `[c]_{Q_group}` plus a multiple of `Q_group` smaller than the group size; the
    /// multiple vanishes against the key's gadget modulo `Q P`. A one-prime digit is the exact centered residue.
    pub fn mod_up(&self, c: &[Vec<u64>], shape: Shape, layout: &KsLayout) -> Vec<Vec<Vec<u64>>> {
        let lvl = c.len();
        let qp = layout.qp(lvl);
        layout
            .at(lvl)
            .into_iter()
            .map(|(s, e)| {
                let qhat = |i: usize, m: u64| (s..e).filter(|&o| o != i).fold(1u64, |acc, o| mulmod(acc, self.pr[o].p % m, m));
                let xs: Vec<Vec<i64>> = (s..e)
                    .map(|i| {
                        let pri = &self.pr[i];
                        let mut coef = c[i].clone();
                        self.inv(i, shape, &mut coef);
                        if e - s == 1 {
                            par_map_slice(&coef, |&v| pri.centered(v))
                        } else {
                            let kk = pri.ctx().to_mont(invmod(qhat(i, pri.p), pri.p));
                            par_map_slice(&coef, |&v| pri.centered(pri.mul(v, kk)))
                        }
                    })
                    .collect();
                qp.iter()
                    .map(|&j| {
                        if s <= j && j < e {
                            return c[j].clone();
                        }
                        let pr = &self.pr[j];
                        let mut d: Vec<u64> = if e - s == 1 {
                            par_map_slice(&xs[0], |&v| pr.from_i64(v))
                        } else {
                            let coef: Vec<u64> = (s..e).map(|i| pr.ctx().to_mont(qhat(i, pr.p))).collect();
                            par_map_index(xs[0].len(), |x| {
                                (0..e - s).fold(0u64, |acc, m| pr.add(acc, pr.mul(pr.from_i64(xs[m][x]), coef[m])))
                            })
                        };
                        self.fwd(j, shape, &mut d);
                        d
                    })
                    .collect()
            })
            .collect()
    }

    /// `u_0 += <digits, b>`, `u_1 += <digits, a>` over the `Q P` basis for an `R2` key on `R2` data. One pass per
    /// prime: both components and all digits share the digit loads and one lazy `u128` reduction.
    pub fn ks_acc_r2key(&self, digits: &[Vec<Vec<u64>>], key: &KsKey, u: &mut QpPair) {
        assert_eq!(key.shape, KeyShape::R2);
        let lay = &key.layout;
        let lvl = u[0].len() - lay.specials.len();
        let nd = digits.len();
        assert!(nd == lay.at(lvl).len() && nd < 256);
        let qp = lay.qp(lvl);
        let n = self.n;
        let rows_per = (4096 / n).max(1);
        let chunk = n * rows_per;
        for (pos, &j) in qp.iter().enumerate() {
            let pr = &self.pr[j];
            let kj = lay.key_pos(lvl, pos);
            let [u0, u1] = &mut *u;
            let u1p = SyncPtr(u1[pos].as_mut_ptr());
            par_chunks_mut(&mut u0[pos], chunk, |cidx, dst0| {
                let off = cidx * chunk;
                // SAFETY: chunk `cidx` of `u_1` is touched only by this task; same length as `u_0`.
                let dst1 = unsafe { std::slice::from_raw_parts_mut(u1p.get().add(off), dst0.len()) };
                let mut a = vec![0u64; nd * 4096];
                for (i, ai) in a.chunks_exact_mut(4096).enumerate() {
                    key.a_rows(self, i, j, cidx * rows_per, &mut ai[..dst0.len()]);
                }
                for (k, (o0, o1)) in dst0.iter_mut().zip(dst1.iter_mut()).enumerate() {
                    let (mut s0, mut s1) = (0u128, 0u128);
                    for i in 0..nd {
                        let dv = digits[i][pos][off + k] as u128;
                        s0 += dv * key.b[i][kj][off + k] as u128;
                        s1 += dv * a[i * 4096 + k] as u128;
                    }
                    *o0 = pr.add(*o0, pr.ctx().redc(s0));
                    *o1 = pr.add(*o1, pr.ctx().redc(s1));
                }
            });
        }
    }

    /// `u_0 += <tau(digits), b>`, `u_1 += <tau(digits), a>` over the `Q P` basis with `R`-sized keys, `tau` the
    /// automorphism `(X -> X^h, W -> sigma^rot(W))` (`h = 1` for `R2` data). Digits decomposed once serve every
    /// automorphism of the same ciphertext (hoisting). Element `blk` of an [`Shape::RVec`] uses `key_of(blk)`
    /// (`None` skips it); `R2` data is one element.
    pub fn ks_acc_rkey<'k>(
        &self,
        digits: &[Vec<Vec<u64>>],
        shape: Shape,
        (h, rot): (usize, usize),
        key_of: impl Fn(usize) -> Option<&'k KsKey> + Sync,
        u: &mut QpPair,
    ) {
        let (n, rl) = (self.n, self.rlen());
        let f = shape.fiber(n);
        assert!(h == 1 || f == 1, "X-automorphisms of R2 data are not supported");
        let rows_per = (4096 / f).max(1);
        debug_assert!(n.is_power_of_two());
        let (sh, mask) = (n.trailing_zeros(), n - 1);
        let rot_base: [usize; DEG_W] = std::array::from_fn(|l| ((l + rot) % DEG_W) * n);
        let specials = self.specials_of(&key_of, shape);
        let lvl = u[0].len() - specials.len();
        for (i, di) in digits.iter().enumerate() {
            for (pos, d) in di.iter().enumerate() {
                let j = if pos < lvl { pos } else { specials[pos - lvl] };
                let pr = &self.pr[j];
                let perm: Vec<usize> = if h == 1 { (0..n).collect() } else { (0..n).map(|x| self.galois_index(j, h, x)).collect() };
                let src_row = |row: usize| rot_base[row >> sh] + perm[row & mask];
                for (comp, uc) in u.iter_mut().enumerate() {
                    par_chunks_mut(&mut uc[pos], f * rows_per, |cidx, dst| {
                        let g0 = cidx * rows_per;
                        let (mut blk, mut row) = (g0 / rl, g0 % rl);
                        let mut key = key_of(blk);
                        for drow in dst.chunks_exact_mut(f) {
                            if row == rl {
                                (blk, row) = (blk + 1, 0);
                                key = key_of(blk);
                            }
                            let r = row;
                            row += 1;
                            let Some(key) = key else { continue };
                            debug_assert_eq!(key.shape, KeyShape::R);
                            let kj = key.layout.key_pos(lvl, pos);
                            let kv = if comp == 0 { key.b[i][kj][r] } else { key.a_r[i][kj][r] };
                            let s0 = (blk * rl + src_row(r)) * f;
                            for (o, &dv) in drow.iter_mut().zip(&d[s0..s0 + f]) {
                                *o = pr.add(*o, pr.mul(dv, kv));
                            }
                        }
                    });
                }
            }
        }
    }

    /// The special primes of the first key `key_of` yields.
    fn specials_of<'k>(&self, key_of: &impl Fn(usize) -> Option<&'k KsKey>, shape: Shape) -> Vec<usize> {
        let blocks = match shape {
            Shape::R2 => 1,
            Shape::RVec(k) => k,
        };
        (0..blocks).find_map(key_of).expect("no key").layout.specials.clone()
    }
}

fn stream(domain: u8, seed: &Digest, label: &[u8], ids: &[u64]) -> FieldStream {
    let mut h = Ts::new(domain);
    h.absorb(seed).absorb(label);
    for &i in ids {
        h.absorb_u64(i);
    }
    h.reader()
}

/// Centered binomial `CBD(1)`: `-1, 0, +1` w.p. `1/4, 1/2, 1/4`.
fn cbd1(st: &mut FieldStream, out: &mut [i64]) {
    for ch in out.chunks_mut(4) {
        let b = st.next_byte();
        for (i, v) in ch.iter_mut().enumerate() {
            *v = ((b >> (2 * i)) & 1) as i64 - ((b >> (2 * i + 1)) & 1) as i64;
        }
    }
}

/// Plaintext slot encoding modulo `t`.
pub struct TMod {
    pub t: u64,
    fwd: [[u64; DEG_W]; DEG_W],
    inv: [[u64; DEG_W]; DEG_W],
}

impl TMod {
    pub fn new(t: u64) -> Self {
        assert!(t < 1 << 31);
        let (fwd, inv) = slot_matrices(t);
        Self { t, fwd, inv }
    }

    fn apply(&self, mat: &[[u64; DEG_W]; DEG_W], v: &[i64], plane: usize) -> Vec<i64> {
        let t = self.t;
        let vr: Vec<u64> = v.iter().map(|&x| x.rem_euclid(t as i64) as u64).collect();
        let mut out = vec![0i64; v.len()];
        for l in 0..DEG_W {
            for pt in 0..plane {
                let s = (0..DEG_W).fold(0u64, |acc, w| (acc + mat[l][w] * vr[w * plane + pt]) % t);
                out[l * plane + pt] = if s > t / 2 { s as i64 - t as i64 } else { s as i64 };
            }
        }
        out
    }

    /// Slot values `[l][pt]` to centered normal-basis coefficients `[w][pt]`.
    pub fn encode(&self, slots: &[i64], plane: usize) -> Vec<i64> {
        self.apply(&self.inv, slots, plane)
    }

    pub fn decode(&self, coeffs: &[i64], plane: usize) -> Vec<i64> {
        self.apply(&self.fwd, coeffs, plane)
    }
}

/// Maximum RLWE/LWE ciphertext coordinates (`k * 18n`) one `SecretKey` may emit (`<= 2^25`), bounding
/// Arora-Ge / XL algebraic attacks over `CBD(1)` noise (`D = 3`).
///
/// At `N_SECURE = 512` (`N = 9,216`), `RelinMode::HybridR2` evaluation keys (`2` `R2` keys + `5` `R` keys, `l = 2`)
/// emit `18,966,528` coordinates and `Rns30LoraInstance` (`l = 3`) emits `28,449,792` coordinates, leaving
/// `14,587,904` / `5,104,640` coordinates for ciphertexts under `2^25 = 33,554,432`. Concrete lattice bounds
/// (primal uSVP, dual, ordered dual hybrid) quantify over all `m : Nat` (`0`-bit change), while degree-3 Arora-Ge
/// linearisation needs `C(9219, 3) = 130.55B` (`3,890x` above `2^25`) at `N = 9,216` and `C(4611, 3) = 16.33B`
/// (`486x` above `2^25`) at `N = 4,608`. Persisted via [`RowLedger`] when durable.
pub const C127_SAMPLE_CAP: u64 = 1 << 25;

#[inline(never)]
pub(crate) fn zeroize_slice<T: Copy>(buf: &mut [T], zero: T) {
    for v in buf.iter_mut() {
        // SAFETY: `v` is a valid, aligned, exclusively borrowed element.
        unsafe { std::ptr::write_volatile(v, zero) };
    }
    std::sync::atomic::compiler_fence(std::sync::atomic::Ordering::SeqCst);
}

fn secret_ledger_id(s: &[i8]) -> Digest {
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(b"c127ctct-row-ledger").absorb_u64(s.len() as u64);
    for &c in s {
        h.absorb(&[c as u8]);
    }
    h.digest()
}

pub struct SecretKey {
    pub s: Vec<i8>,
    pub s_eval: Vec<Vec<u64>>,
    batches: BatchCounter,
    samples_used: Arc<RowLedger>,
}

impl Drop for SecretKey {
    fn drop(&mut self) {
        zeroize_slice(&mut self.s, 0i8);
        for limb in &mut self.s_eval {
            zeroize_slice(limb, 0u64);
        }
    }
}

impl SecretKey {
    /// Uniform ternary secret (domain-separated by `tag = 0`).
    pub fn keygen(ring: &C127Ring, seeds: &SeedSource) -> Self {
        Self::keygen_with_tag(ring, 0, seeds)
    }

    /// Uniform ternary secret domain-separated by `tag` (e.g. the plaintext modulus `t`, so distinct `t`
    /// instances never share `(s, a, e)` even under `SeedSource::FixedForBenchmark`).
    /// Backed by a durable on-disk [`RowLedger`] for non-benchmark (`OsEntropy`) keys.
    pub fn keygen_with_tag(ring: &C127Ring, tag: u64, seeds: &SeedSource) -> Self {
        let s = Self::sample_uniform_coeffs(ring, tag, seeds);
        let id = secret_ledger_id(&s);
        let ledger = crate::xof::key_row_budget("c127-sk", &[id], seeds.is_fixed_for_benchmark());
        Self::from_coeffs_with_ledger(ring, s, ledger)
    }

    /// Production keygen backed by a durable locked [`RowLedger`] file in `dir`.
    pub fn keygen_durable(ring: &C127Ring, tag: u64, dir: &Path, seeds: &SeedSource) -> std::io::Result<Self> {
        std::fs::create_dir_all(dir)?;
        let s = Self::sample_uniform_coeffs(ring, tag, seeds);
        let id = secret_ledger_id(&s);
        let ledger = RowLedger::shared_at(dir, "c127-sk", &id);
        Ok(Self::from_coeffs_with_ledger(ring, s, ledger))
    }

    /// Explicitly ephemeral process-memory keygen for tests and benchmarks.
    pub fn keygen_ephemeral_for_test(ring: &C127Ring, tag: u64, seeds: &SeedSource) -> Self {
        let s = Self::sample_uniform_coeffs(ring, tag, seeds);
        let id = secret_ledger_id(&s);
        let ledger = RowLedger::ephemeral_for_test("c127-sk", &id);
        Self::from_coeffs_with_ledger(ring, s, ledger)
    }

    fn sample_uniform_coeffs(ring: &C127Ring, tag: u64, seeds: &SeedSource) -> Vec<i8> {
        let label = format!("c127ctct/sk/{tag}");
        let mut seed = seeds.draw(label.as_bytes());
        let mut st = stream(ds::KEYGEN, &seed, b"c127ctct_sk", &[tag]);
        let s = (0..ring.rlen()).map(|_| st.next_mod(3) as i8 - 1).collect();
        zeroize_slice(&mut seed, 0u8);
        s
    }

    /// Sparse ternary secret: exactly `weight` nonzero coefficients (in the basis `X^x eta_w`), positions uniform
    /// without replacement, signs uniform. The secret of sparse-secret encapsulation.
    pub fn keygen_sparse(ring: &C127Ring, weight: usize, seeds: &SeedSource) -> Self {
        let rl = ring.rlen();
        assert!(weight <= rl);
        let mut seed = seeds.draw(b"c127ctct/sk_sparse");
        let mut st = stream(ds::KEYGEN, &seed, b"c127ctct_sk_sparse", &[weight as u64]);
        // Partial Fisher-Yates over the positions, with branchless sign selection and volatile cleanup.
        let mut pos: Vec<u32> = (0..rl as u32).collect();
        let mut s = vec![0i8; rl];
        for i in 0..weight {
            let j = i + st.next_below((rl - i) as u64) as usize;
            pos.swap(i, j);
            let sign = 1i8 - 2 * ((st.next_byte() & 1) as i8);
            s[pos[i] as usize] = sign;
        }
        zeroize_slice(&mut pos, 0u32);
        zeroize_slice(&mut seed, 0u8);
        let id = secret_ledger_id(&s);
        let ledger = crate::xof::key_row_budget("c127-sk", &[id], seeds.is_fixed_for_benchmark());
        Self::from_coeffs_with_ledger(ring, s, ledger)
    }

    pub fn from_coeffs(ring: &C127Ring, s: Vec<i8>) -> Self {
        let id = secret_ledger_id(&s);
        let ledger = crate::xof::key_row_budget("c127-sk", &[id], false);
        Self::from_coeffs_with_ledger(ring, s, ledger)
    }

    pub fn from_coeffs_with_ledger(ring: &C127Ring, s: Vec<i8>, samples_used: Arc<RowLedger>) -> Self {
        assert_eq!(s.len(), ring.rlen());
        let s_eval = (0..ring.pr.len())
            .map(|j| {
                let mut b: Vec<u64> = s.iter().map(|&v| ring.pr[j].from_i64(v as i64)).collect();
                ring.fwd_r(j, &mut b);
                b
            })
            .collect();
        Self { s, s_eval, batches: BatchCounter::default(), samples_used }
    }

    /// Charges `samples` LWE/RLWE coordinates against [`C127_SAMPLE_CAP`], failing before any draw if exceeded.
    pub fn charge_samples(&self, samples: u64) -> Result<(), SampleCapExceeded> {
        self.samples_used
            .charge(samples, C127_SAMPLE_CAP)
            .map(|_| ())
            .map_err(|rows_used| SampleCapExceeded { requested_rows: samples, rows_used, cap: C127_SAMPLE_CAP })
    }

    /// Next monotone per-key encryption batch id.
    pub fn next_batch(&self) -> u64 {
        self.batches.next()
    }

    pub fn batches_issued(&self) -> u64 {
        self.batches.issued()
    }

    pub fn samples_used(&self) -> u64 {
        self.samples_used.used()
    }

    pub fn is_durable(&self) -> bool {
        self.samples_used.is_durable()
    }

    /// `sum |s_i|` over the coefficients.
    pub fn l1(&self) -> u64 {
        self.s.iter().map(|v| v.unsigned_abs() as u64).sum()
    }

    /// `(X -> X^h)(s)` in the evaluation domain modulo every prime of the ring.
    pub fn galois(&self, ring: &C127Ring, h: usize) -> Vec<Vec<u64>> {
        self.automorphism(ring, h, 0)
    }

    /// `(X -> X^h, W -> sigma^rot(W))(s)` in the evaluation domain modulo every prime of the ring.
    pub fn automorphism(&self, ring: &C127Ring, h: usize, rot: usize) -> Vec<Vec<u64>> {
        (0..ring.pr.len()).map(|j| ring.automorphism_eval(j, &self.s_eval[j], h, rot)).collect()
    }
}

/// `k` `R`-ciphertexts `(b_k, a_k)` in the evaluation domain, `[prime][k * 18n + l * n + x]`.
#[derive(Clone)]
pub struct RVecCt {
    pub k: usize,
    pub b: Vec<Vec<u64>>,
    pub a: Vec<Vec<u64>>,
    /// `Some` when every `a_k` is the expansion of this public seed (only `b` travels).
    pub seed_a: Option<Digest>,
}

/// A left operand with what [`C127CtCt::causal_conv`] has to know about it: the number of leading
/// `X`-coefficients that may be nonzero, and a worst-case bound on the coefficients of its decrypted integer
/// `m + t e` (the input to [`noise_bound_left`]).
pub struct ConvOperand {
    pub ct: RVecCt,
    pub support: usize,
    pub coeff_bound: f64,
}

/// Bytes per `Z_Q` coefficient on the wire.
pub fn q_bytes() -> usize {
    (RNS_PRIMES[..2].iter().map(|p| 64 - p.leading_zeros() as usize).sum::<usize>()).div_ceil(8)
}

/// Bits per `Z_{q_out}` coefficient on the (bit-packed) output wire.
pub fn out_bits() -> usize {
    64 - Q_OUT.leading_zeros() as usize
}

impl RVecCt {
    pub fn wire_bytes(&self, ring: &C127Ring) -> usize {
        let lvl = self.b.len();
        assert!(lvl <= ring.pr.len());
        let coeff_bytes = (ring.pr[..lvl]
            .iter()
            .map(|p| 64 - p.p.leading_zeros() as usize)
            .sum::<usize>())
        .div_ceil(8);
        let per = self.k * ring.rlen() * coeff_bytes;
        if self.seed_a.is_some() { 32 + per } else { 2 * per }
    }

    pub fn expand_a(ring: &C127Ring, seed_a: &Digest, k: usize) -> Vec<Vec<u64>> {
        Self::expand_a_level(ring, seed_a, k, ring.l)
    }

    /// The expansion of `seed_a` over the data primes `0..lvl`.
    pub fn expand_a_level(ring: &C127Ring, seed_a: &Digest, k: usize, lvl: usize) -> Vec<Vec<u64>> {
        (0..lvl)
            .map(|j| {
                let mut a = vec![0u64; k * ring.rlen()];
                par_chunks_mut(&mut a, ring.rlen(), |kk, row| {
                    ring.uniform(&mut stream(ds::KEYGEN, seed_a, b"c127ctct_a", &[kk as u64, j as u64]), j, row);
                });
                a
            })
            .collect()
    }
}

/// `c_0 + c_1 s_X + c_2 s_Z + c_3 s_X s_Z`, each `[prime][(l n + x) n + z]`.
pub struct TensorCt {
    pub c: [Vec<Vec<u64>>; 4],
}

/// A stage-1 tensor for a rank-`r` intermediate: `c_0, c_1` as their first `r` `Z`-coefficients
/// ([`Shape::RVec`] layout `[prime][zz * 18 n + l n + x]`, `X` and slots evaluated), `c_2, c_3` over all of `R2`.
pub struct TensorCtRank {
    pub r: usize,
    pub c01: [Vec<Vec<u64>>; 2],
    pub c23: [Vec<Vec<u64>>; 2],
}

/// `d_0 + d_1 s_X` over `R2`.
#[derive(Clone)]
pub struct Ct2 {
    pub d: [Vec<Vec<u64>>; 2],
}

/// `d_0 + d_1 s_X` over `R2` modulo the output prime `q_out`, in the coefficient domain (canonical residues
/// `[0, q_out)`, index `(l n + x) n + z`), decrypting to `q_out (q_0 q_1)^{-1} m (mod t)`.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct OutCt {
    pub d: [Vec<u64>; 2],
}

impl OutCt {
    pub fn wire_bytes(&self) -> usize {
        2 * (self.d[0].len() * out_bits()).div_ceil(8)
    }

    /// Both components, each bit-packed at [`out_bits`] bits per coefficient, little-endian.
    pub fn to_wire(&self) -> Vec<u8> {
        let bits = out_bits();
        let mut out = Vec::with_capacity(self.wire_bytes());
        for comp in &self.d {
            let (mut acc, mut fill) = (0u128, 0usize);
            for &v in comp {
                debug_assert!(v < Q_OUT);
                acc |= (v as u128) << fill;
                fill += bits;
                while fill >= 8 {
                    out.push(acc as u8);
                    (acc, fill) = (acc >> 8, fill - 8);
                }
            }
            if fill > 0 {
                out.push(acc as u8);
            }
        }
        out
    }

    /// Inverse of [`Self::to_wire`] for `len` coefficients per component. Rejects a wrong length, a
    /// non-canonical coefficient (`>= q_out`) and nonzero padding bits.
    pub fn from_wire(bytes: &[u8], len: usize) -> Result<Self, &'static str> {
        let bits = out_bits();
        let per = (len * bits).div_ceil(8);
        if bytes.len() != 2 * per {
            return Err("wrong output ciphertext length");
        }
        let mask = (1u128 << bits) - 1;
        let mut d: [Vec<u64>; 2] = [Vec::with_capacity(len), Vec::with_capacity(len)];
        for (comp, chunk) in d.iter_mut().zip(bytes.chunks_exact(per)) {
            let (mut acc, mut fill, mut it) = (0u128, 0usize, chunk.iter());
            for _ in 0..len {
                while fill < bits {
                    acc |= (*it.next().expect("length checked") as u128) << fill;
                    fill += 8;
                }
                let v = (acc & mask) as u64;
                if v >= Q_OUT {
                    return Err("non-canonical output coefficient");
                }
                comp.push(v);
                (acc, fill) = (acc >> bits, fill - bits);
            }
            if acc != 0 || it.next().is_some() {
                return Err("nonzero padding in output ciphertext");
            }
        }
        Ok(Self { d })
    }
}

/// Coefficient-wise sum of two `[component][prime][point]` ciphertexts over the primes of `a` (a prefix of the
/// data primes).
pub(crate) fn add_parts(ring: &C127Ring, a: &mut [Vec<Vec<u64>>; 2], b: &[Vec<Vec<u64>>; 2]) {
    for (dc, oc) in a.iter_mut().zip(b) {
        assert!(oc.len() >= dc.len());
        for (j, d) in dc.iter_mut().enumerate() {
            let pr = &ring.pr[j];
            ring.par_zip2(d, &oc[j], |d, s| *d = pr.add(*d, s));
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyShape {
    R,
    R2,
}

/// Hybrid key-switching key to `s_X` with digit structure `layout`: digit `i`, key prime `j` (the data primes
/// `0..layout.top()` then `layout.specials`): `b = -a s_X + T e + [j in group i] (P mod q_j) s'`, `a` expanded
/// from `seed_a`, `T` the noise multiple (`t`, or `t n` for orbit keys), `P` the product of the special primes.
pub struct KsKey {
    pub shape: KeyShape,
    pub layout: KsLayout,
    pub seed_a: Digest,
    pub b: Vec<Vec<Vec<u64>>>,
    /// `R` keys only: the expansion of `seed_a`, `[i][j][18 n]`, kept by the evaluator.
    pub(crate) a_r: Vec<Vec<Vec<u64>>>,
}

impl KsKey {
    pub(crate) fn rounding_factor(&self) -> f64 {
        match self.layout.specials.len() {
            1 => 0.5,
            k => (1 + k) as f64 * 0.5,
        }
    }

    /// Ring prime indices of the key's basis.
    pub fn primes(&self) -> Vec<usize> {
        self.layout.qp(self.layout.top())
    }

    fn len(&self, ring: &C127Ring) -> usize {
        match self.shape {
            KeyShape::R => ring.rlen(),
            KeyShape::R2 => ring.r2len(),
        }
    }

    /// Wire size: the seed plus `b` at 7 bytes per coefficient of every key prime per digit.
    pub fn bytes(&self, ring: &C127Ring) -> usize {
        32 + self.layout.groups.len() * self.primes().len() * self.len(ring) * 7
    }

    /// `a` for digit `i`, prime `j`, `n` values per row (`R`: `18` rows; `R2`: `18 n` rows).
    pub(crate) fn a_rows(&self, ring: &C127Ring, i: usize, j: usize, row0: usize, out: &mut [u64]) {
        let n = ring.n;
        for (r, row) in out.chunks_exact_mut(n).enumerate() {
            let id = (row0 + r) as u64;
            ring.uniform(&mut stream(ds::KEYGEN, &self.seed_a, b"c127ctct_ksk_a", &[i as u64, j as u64, id]), j, row);
        }
    }

    /// A key with the deployed layout ([`KsLayout::per_prime`] over every data prime).
    #[cfg(test)]
    fn gen(
        ring: &C127Ring,
        sk: &SecretKey,
        noise_mult: u64,
        target: &[Vec<u64>],
        shape: KeyShape,
        seeds: &SeedSource,
        label: &[u8],
    ) -> Self {
        Self::gen_layout(ring, sk, noise_mult, target, shape, KsLayout::per_prime(ring, ring.l), seeds, label)
    }

    /// A key with the deployed layout ([`KsLayout::per_prime`] over every data prime).
    fn gen_reserved(
        ring: &C127Ring,
        sk: &SecretKey,
        noise_mult: u64,
        target: &[Vec<u64>],
        shape: KeyShape,
        seeds: &SeedSource,
        label: &[u8],
    ) -> Self {
        Self::gen_layout_reserved(ring, sk, noise_mult, target, shape, KsLayout::per_prime(ring, ring.l), seeds, label)
    }

    /// Switching key from `target` (evaluation domain, indexed by ring prime) to `sk`, for `layout`.
    #[allow(clippy::too_many_arguments)]
    pub fn gen_layout(
        ring: &C127Ring,
        sk: &SecretKey,
        noise_mult: u64,
        target: &[Vec<u64>],
        shape: KeyShape,
        layout: KsLayout,
        seeds: &SeedSource,
        label: &[u8],
    ) -> Self {
        let len = match shape {
            KeyShape::R => ring.rlen(),
            KeyShape::R2 => ring.r2len(),
        };
        // Each independent CBD vector is shared across all RNS residues of its digit.
        let samples = len.checked_mul(layout.groups.len()).expect("switch-key sample count");
        sk.charge_samples(samples as u64).expect("C127 sample cap during switching key generation");
        Self::gen_layout_reserved(ring, sk, noise_mult, target, shape, layout, seeds, label)
    }

    /// All independent errors for this key must have been charged to sk by the caller.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn gen_layout_reserved(
        ring: &C127Ring,
        sk: &SecretKey,
        noise_mult: u64,
        target: &[Vec<u64>],
        shape: KeyShape,
        layout: KsLayout,
        seeds: &SeedSource,
        label: &[u8],
    ) -> Self {
        let len = match shape {
            KeyShape::R => ring.rlen(),
            KeyShape::R2 => ring.r2len(),
        };
        let n = ring.n;
        let kp = layout.qp(layout.top());
        let specials = layout.specials.clone();
        let pmod = |j: usize| specials.iter().fold(1u64, |acc, &s| mulmod(acc, ring.pr[s].p % ring.pr[j].p, ring.pr[j].p));
        let batch = sk.next_batch();
        let shape_tag = match shape {
            KeyShape::R => 1u64,
            KeyShape::R2 => 2u64,
        };
        let raw_a = seeds.draw(&[b"c127ctct/ksk_a/".as_slice(), label].concat());
        let mut raw_e = seeds.draw(&[b"c127ctct/ksk_e/".as_slice(), label].concat());
        let mut ha = Ts::new(ds::SEED);
        ha.absorb(&raw_a)
            .absorb(b"c127ctct/ksk_batch_a")
            .absorb_u64(label.len() as u64)
            .absorb(label)
            .absorb_u64(noise_mult)
            .absorb_u64(shape_tag)
            .absorb_u64(batch);
        let seed_a = ha.digest();
        let mut he = Ts::new(ds::NOISE);
        he.absorb(&raw_e)
            .absorb(b"c127ctct/ksk_batch_e")
            .absorb_u64(label.len() as u64)
            .absorb(label)
            .absorb_u64(noise_mult)
            .absorb_u64(shape_tag)
            .absorb_u64(batch)
            .absorb(&seed_a);
        let mut seed_e = he.digest();
        zeroize_slice(&mut raw_e, 0u8);
        let groups = layout.groups.clone();
        let mut key = KsKey { shape, layout, seed_a, b: Vec::new(), a_r: Vec::new() };
        if shape == KeyShape::R {
            key.a_r = (0..groups.len())
                .map(|i| {
                    kp.iter()
                        .map(|&j| {
                            let mut a = vec![0u64; len];
                            key.a_rows(ring, i, j, 0, &mut a);
                            a
                        })
                        .collect()
                })
                .collect();
        }
        let b = (0..groups.len())
            .map(|i| {
                kp.iter()
                    .enumerate()
                    .map(|(kj, &j)| {
                        let pr = &ring.pr[j];
                        let mut e = vec![0u64; len];
                        par_chunks_mut(&mut e, n, |row, dst| {
                            let mut tmp = vec![0i64; n];
                            cbd1(&mut stream(ds::NOISE, &seed_e, b"c127ctct_ksk_e", &[batch, i as u64, row as u64]), &mut tmp);
                            for (d, &v) in dst.iter_mut().zip(&tmp) {
                                *d = pr.from_i128(noise_mult as i128 * v as i128);
                            }
                            zeroize_slice(&mut tmp, 0i64);
                        });
                        match shape {
                            KeyShape::R => ring.fwd_r(j, &mut e),
                            KeyShape::R2 => ring.fwd_r2(j, &mut e),
                        }
                        let s = &sk.s_eval[j];
                        let gadget = (groups[i].0 <= j && j < groups[i].1).then(|| pr.ctx().to_mont(pmod(j)));
                        par_chunks_mut(&mut e, n, |row, dst| {
                            let mut a = vec![0u64; n];
                            match shape {
                                KeyShape::R => a.copy_from_slice(&key.a_r[i][kj][row * n..(row + 1) * n]),
                                KeyShape::R2 => key.a_rows(ring, i, j, row, &mut a),
                            }
                            for (z, d) in dst.iter_mut().enumerate() {
                                let sx = match shape {
                                    KeyShape::R => s[row * n + z],
                                    KeyShape::R2 => s[row],
                                };
                                let mut v = pr.sub(*d, pr.mul(a[z], sx));
                                if let Some(g) = gadget {
                                    v = pr.add(v, pr.mul(g, target[j][row * n + z]));
                                }
                                *d = v;
                            }
                        });
                        e
                    })
                    .collect()
            })
            .collect();
        zeroize_slice(&mut seed_e, 0u8);
        key.b = b;
        key
    }
}

/// How `c_2 s_Z` is switched back to `s_X`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum RelinMode {
    /// One `R2`-sized hybrid key for `s_Z`.
    HybridR2,
    /// Galois-orbit untwist: `R2 = R_X (x) R_Z` splits modulo each prime into `n` orbits
    /// `{(alpha, alpha^g)}`, `g in (Z/2n)^*`, and `s_Z` restricted to orbit `g` is `(X -> X^g)(s_X)`. Each orbit is
    /// switched as an `R` element by a baby-step key `sigma_b` and a giant-step key `sigma_G` (`g = G b`), all
    /// `R`-sized.
    GaloisBsgs,
}

/// Baby-step and giant-step Galois keys for [`RelinMode::GaloisBsgs`]; `(Z/2n)^* = <-1> x <5>`.
pub struct GaloisKeys {
    /// Baby powers of `5` per sign: `g = (-1)^a 5^k`, `b = (-1)^a 5^(k mod b5)`, `G = 5^(b5 floor(k / b5))`.
    pub b5: usize,
    /// `sigma_b` for `b = (-1)^a 5^kb`, index `a b5 + kb`.
    pub baby: Vec<KsKey>,
    /// `sigma_G` for `G = 5^(b5 m)`, `m >= 1`, index `m - 1`.
    pub giant: Vec<KsKey>,
}

/// `5^e mod m`.
fn pow5(e: usize, m: usize) -> usize {
    powmod(5, e as u64, m as u64) as usize
}

/// Orbit `o` of `R2` modulo a prime, `o = a (n / 2) + k`: `(g, baby index, giant m, G, G^{-1})` with
/// `g = (-1)^a 5^k mod 2n`.
pub(crate) fn orbit_params(n: usize, b5: usize, o: usize) -> (usize, usize, usize, usize, usize) {
    let (half, two_n) = (n / 2, 2 * n);
    let (a, k) = (o / half, o % half);
    let g = if a == 0 { pow5(k, two_n) } else { two_n - pow5(k, two_n) };
    let m = k / b5;
    let big = pow5(b5 * m, two_n);
    let big_inv = pow5((half - (b5 * m) % half) % half, two_n);
    (g, a * b5 + k % b5, m, big, big_inv)
}

impl GaloisKeys {
    /// Baby block `b5 = 2^ceil(log2(n / 2) / 2)`, so `2 b5` baby and `n / (2 b5) - 1` giant keys.
    pub fn split(n: usize) -> usize {
        let lg = (n / 2).trailing_zeros() as usize;
        1 << lg.div_ceil(2)
    }

    fn gen(ring: &C127Ring, sk: &SecretKey, t: u64, seeds: &SeedSource) -> Self {
        let (n, two_n) = (ring.n, 2 * ring.n);
        let b5 = Self::split(n).min(n / 2);
        // Orbit noise must be a multiple of `t n`: reassembling `R2` from its orbits divides by `n`.
        let tn = t * n as u64;
        let baby = (0..2 * b5)
            .map(|bi| {
                let (a, kb) = (bi / b5, bi % b5);
                let h = if a == 0 { pow5(kb, two_n) } else { two_n - pow5(kb, two_n) };
                KsKey::gen_reserved(ring, sk, tn, &sk.galois(ring, h), KeyShape::R, seeds, format!("t{t}/baby{a}_{kb}").as_bytes())
            })
            .collect();
        let giant = (1..n / (2 * b5))
            .map(|m| {
                KsKey::gen_reserved(ring, sk, tn, &sk.galois(ring, pow5(b5 * m, two_n)), KeyShape::R, seeds, format!("t{t}/giant{m}").as_bytes())
            })
            .collect();
        Self { b5, baby, giant }
    }

    pub fn bytes(&self, ring: &C127Ring) -> usize {
        self.baby.iter().chain(&self.giant).map(|k| k.bytes(ring)).sum()
    }
}

/// Every key one plaintext modulus `t` needs.
pub struct CtCtKeys {
    pub sk: SecretKey,
    /// `s_Z` key for [`RelinMode::HybridR2`].
    pub k_z: Option<KsKey>,
    /// Orbit keys for [`RelinMode::GaloisBsgs`].
    pub galois: Option<GaloisKeys>,
    pub k_xz: KsKey,
    /// `sigma^j` for `j` in [`TRACE_STEPS`].
    pub k_sigma: [KsKey; 5],
}

impl CtCtKeys {
    /// `(s_Z key or orbit keys, s_X s_Z key, trace keys)` wire bytes.
    pub fn bytes(&self, ring: &C127Ring) -> (usize, usize, usize) {
        let z = self.k_z.as_ref().map_or(0, |k| k.bytes(ring)) + self.galois.as_ref().map_or(0, |g| g.bytes(ring));
        (z, self.k_xz.bytes(ring), self.k_sigma.iter().map(|k| k.bytes(ring)).sum())
    }
}

pub const TRACE_STEPS: [usize; 5] = [9, 3, 6, 1, 2];

#[derive(Clone, Copy, Debug)]
pub struct LoraShape {
    pub t_tok: usize,
    pub k_in: usize,
    pub r: usize,
    pub n_out: usize,
    pub k1: usize,
}

impl LoraShape {
    pub fn new(n: usize, t_tok: usize, k_in: usize, r: usize, n_out: usize) -> Self {
        assert!(t_tok <= n && r <= n && n_out <= DEG_W * n && k_in > 0);
        Self { t_tok, k_in, r, n_out, k1: k_in.div_ceil(DEG_W) }
    }
}

/// Worst-case `log2 |.|_inf` of the integer behind each decryption of [`C127CtCt::lora_forward`].
#[derive(Clone, Copy, Debug)]
pub struct NoiseBound {
    /// The 4-component stage-1 tensor.
    pub stage1: f64,
    /// The `r` relinearized and extracted `R`-ciphertexts.
    pub relin: f64,
    /// After the trace over `W`.
    pub trace: f64,
    /// The 4-component stage-2 tensor (modulo `Q`).
    pub stage2: f64,
    /// The relinearized output modulo `q_0`.
    pub out_q0: f64,
    /// The downloaded output, after the switch `q_0 -> q_out`.
    pub out: f64,
}

pub(crate) type QpPair = [Vec<Vec<u64>>; 2];

pub struct C127CtCt<'r> {
    pub ring: &'r C127Ring,
    pub tm: TMod,
    pub mode: RelinMode,
    pub keys: CtCtKeys,
}

impl<'r> C127CtCt<'r> {
    pub fn keygen(ring: &'r C127Ring, t: u64, mode: RelinMode, seeds: &SeedSource) -> Self {
        assert!(T_PRIMES.contains(&t) || ring.n < N_SECURE);
        let sk = SecretKey::keygen_with_tag(ring, t, seeds);
        Self::from_secret(ring, sk, t, mode, seeds).expect("C127 evaluation-key sample cap")
    }

    /// Production keygen with a durable file-backed [`RowLedger`] in `dir`.
    pub fn keygen_durable(ring: &'r C127Ring, t: u64, mode: RelinMode, dir: &Path, seeds: &SeedSource) -> std::io::Result<Self> {
        assert!(T_PRIMES.contains(&t) || ring.n < N_SECURE);
        let sk = SecretKey::keygen_durable(ring, t, dir, seeds)?;
        Self::from_secret(ring, sk, t, mode, seeds).map_err(|e| std::io::Error::other(format!("evaluation key exceeds sample cap: {e:?}")))
    }

    fn from_secret(ring: &'r C127Ring, sk: SecretKey, t: u64, mode: RelinMode, seeds: &SeedSource) -> Result<Self, SampleCapExceeded> {
        let (n, nn) = (ring.n, ring.n * ring.n);
        let b5 = GaloisKeys::split(n).min(n / 2);
        let (r2_keys, r_keys) = match mode {
            RelinMode::HybridR2 => (2, TRACE_STEPS.len()),
            RelinMode::GaloisBsgs => (1, TRACE_STEPS.len() + 2 * b5 + n / (2 * b5) - 1),
        };
        let samples = (r2_keys * ring.r2len() as u128 + r_keys as u128 * ring.rlen() as u128) * ring.l as u128;
        sk.charge_samples(u64::try_from(samples).unwrap_or(u64::MAX))?;
        let sz = || -> Vec<Vec<u64>> {
            (0..ring.pr.len()).map(|j| (0..ring.r2len()).map(|idx| sk.s_eval[j][(idx / nn) * n + idx % n]).collect()).collect()
        };
        let sxz: Vec<Vec<u64>> = sz()
            .into_iter()
            .enumerate()
            .map(|(j, szj)| {
                let pr = &ring.pr[j];
                szj.iter().enumerate().map(|(idx, &v)| pr.mul(v, sk.s_eval[j][idx / n])).collect()
            })
            .collect();
        let k_z = (mode == RelinMode::HybridR2).then(|| KsKey::gen_reserved(ring, &sk, t, &sz(), KeyShape::R2, seeds, format!("t{t}/z").as_bytes()));
        let galois = (mode == RelinMode::GaloisBsgs).then(|| GaloisKeys::gen(ring, &sk, t, seeds));
        let k_xz = KsKey::gen_reserved(ring, &sk, t, &sxz, KeyShape::R2, seeds, format!("t{t}/xz").as_bytes());
        let k_sigma = TRACE_STEPS.map(|st| {
            let tgt: Vec<Vec<u64>> = sk
                .s_eval
                .iter()
                .map(|s| {
                    let mut v = s.clone();
                    v.rotate_left((st % DEG_W) * n);
                    v
                })
                .collect();
            KsKey::gen_reserved(ring, &sk, t, &tgt, KeyShape::R, seeds, format!("t{t}/sigma{st}").as_bytes())
        });
        Ok(Self { ring, tm: TMod::new(t), mode, keys: CtCtKeys { sk, k_z, galois, k_xz, k_sigma } })
    }

    pub fn t(&self) -> u64 {
        self.tm.t
    }

    /// Encrypts `k` messages given in slot form `slots[kk][l][x]` (values taken modulo `t`), enforcing
    /// [`C127_SAMPLE_CAP`] and domain-separating `(t, batch_id)` into both `seed_a` and `seed_e`.
    pub fn try_encrypt(&self, slots: &[i64], k: usize, seeds: &SeedSource) -> Result<RVecCt, SampleCapExceeded> {
        let ring = self.ring;
        let (n, rl, t_u64) = (ring.n, ring.rlen(), self.t());
        let t = t_u64 as i64;
        assert_eq!(slots.len(), k * rl);
        self.keys.sk.charge_samples((k * rl) as u64)?;
        let batch = self.keys.sk.next_batch();
        let (raw_a, mut raw_e) = (seeds.draw(b"c127ctct/seed_a"), seeds.draw(b"c127ctct/seed_e"));
        let mut ha = Ts::new(ds::SEED);
        ha.absorb(&raw_a).absorb(b"c127ctct/batch_a").absorb_u64(t_u64).absorb_u64(batch);
        let seed_a = ha.digest();
        let mut he = Ts::new(ds::NOISE);
        he.absorb(&raw_e).absorb(b"c127ctct/batch_e").absorb_u64(t_u64).absorb_u64(batch).absorb(&seed_a);
        let mut seed_e = he.digest();
        zeroize_slice(&mut raw_e, 0u8);
        let mut coeffs: Vec<Vec<i64>> = par_map(k, |kk| {
            let mut e = vec![0i64; rl];
            cbd1(&mut stream(ds::NOISE, &seed_e, b"c127ctct_e", &[t_u64, batch, kk as u64]), &mut e);
            let m = self.tm.encode(&slots[kk * rl..(kk + 1) * rl], n);
            let out: Vec<i64> = m.iter().zip(&e).map(|(&m, &e)| m + t * e).collect();
            zeroize_slice(&mut e, 0i64);
            out
        });
        zeroize_slice(&mut seed_e, 0u8);
        let a = RVecCt::expand_a(ring, &seed_a, k);
        let b = (0..ring.l)
            .map(|j| {
                let pr = &ring.pr[j];
                let mut b = vec![0u64; k * rl];
                par_chunks_mut(&mut b, rl, |kk, row| {
                    let mut c: Vec<u64> = coeffs[kk].iter().map(|&v| pr.from_i64(v)).collect();
                    ring.fwd_r(j, &mut c);
                    let ak = &a[j][kk * rl..(kk + 1) * rl];
                    for ((d, &cv), (&av, &sv)) in row.iter_mut().zip(&c).zip(ak.iter().zip(&self.keys.sk.s_eval[j])) {
                        *d = pr.sub(cv, pr.mul(av, sv));
                    }
                    zeroize_slice(&mut c, 0u64);
                });
                b
            })
            .collect();
        for row in &mut coeffs {
            zeroize_slice(row, 0i64);
        }
        Ok(RVecCt { k, b, a, seed_a: Some(seed_a) })
    }

    /// Encrypts `k` messages given in slot form `slots[kk][l][x]` (values taken modulo `t`). Panics if
    /// [`C127_SAMPLE_CAP`] would be exceeded; use [`Self::try_encrypt`] to handle cap exhaustion.
    pub fn encrypt(&self, slots: &[i64], k: usize, seeds: &SeedSource) -> RVecCt {
        self.try_encrypt(slots, k, seeds).expect("C127 SecretKey sample cap exceeded")
    }

    /// Multiplies `R`-ciphertext `kk` of `ct` by the plaintext `R` element whose slot form is
    /// `plain[kk * rlen..]` (`[l][x]`: one polynomial in `X` per `W`-slot). In each `W`-slot this is the
    /// negacyclic product over `X` of the message and the plaintext polynomial. No key switch: `(b, a)` both
    /// scale, so the ciphertext decrypts to `p (m + t e)`; the noise grows by the plaintext's norm.
    pub fn mul_plain_rvec(&self, ct: &RVecCt, plain: &[i64]) -> RVecCt {
        let ring = self.ring;
        let (n, rl) = (ring.n, ring.rlen());
        assert_eq!(plain.len(), ct.k * rl);
        let coeffs: Vec<Vec<i64>> = par_map(ct.k, |kk| self.tm.encode(&plain[kk * rl..(kk + 1) * rl], n));
        let (mut b, mut a) = (ct.b.clone(), ct.a.clone());
        for j in 0..ct.b.len() {
            let pr = &ring.pr[j];
            let pe: Vec<Vec<u64>> = par_map(ct.k, |kk| {
                let mut c: Vec<u64> = coeffs[kk].iter().map(|&v| pr.from_i64(v)).collect();
                ring.fwd_r(j, &mut c);
                c
            });
            for (part, src) in [(&mut b[j], &ct.b[j]), (&mut a[j], &ct.a[j])] {
                par_chunks_mut(part, rl, |kk, row| {
                    for (d, (&s, &p)) in row.iter_mut().zip(src[kk * rl..(kk + 1) * rl].iter().zip(&pe[kk])) {
                        *d = pr.mul(s, p);
                    }
                });
            }
        }
        RVecCt { k: ct.k, b, a, seed_a: None }
    }

    /// A freshly encrypted left operand ([`Self::encrypt`] of [`Self::encode_x`]) as a [`ConvOperand`]: its
    /// support is the `t_tok` tokens and its coefficients are bounded by `|m + t e| <= t / 2 + t`.
    pub fn fresh_operand(&self, ct: RVecCt, sh: &LoraShape) -> ConvOperand {
        ConvOperand { ct, support: sh.t_tok, coeff_bound: 1.5 * self.t() as f64 }
    }

    /// Per-channel causal convolution along the token axis of a left operand laid out by
    /// [`Self::encode_x`] (token `tok` is the coefficient of `X^tok`, channel `l k1 + kk` is `W`-slot `l` of
    /// ciphertext `kk`): `y[tok][c] = sum_{tau <= tok} kernels[c][tau] x[tok - tau][c]`, `kernels` laid out
    /// `[c * taps + tau]`. This is a linear time-invariant sequence mixer with public coefficients, one
    /// plaintext multiplication per ciphertext.
    ///
    /// The output's `X`-support grows to `support + taps - 1` (the filter's tail past the last token), and the
    /// call is refused when that exceeds `n`: the product is negacyclic in `X`, so the tail would wrap onto
    /// the first tokens with its sign flipped. The tracked support makes chained convolutions safe.
    ///
    /// Noise: the decrypted integer `m + t e` is multiplied by the plaintext's normal-basis lift, whose
    /// coefficients can be as large as `t / 2` even for small kernels. The returned `coeff_bound` is
    /// `min(taps, support) gamma_W |p|_inf` times the input bound, with `|p|_inf` measured on this encoding;
    /// [`Self::lora_forward_operand`] certifies the later stages from it. Exactness of the convolution itself
    /// needs every output below `t / 2`: that is the caller's magnitude budget.
    pub fn causal_conv(&self, x: &ConvOperand, kernels: &[i64], sh: &LoraShape, taps: usize) -> Result<ConvOperand, &'static str> {
        let (n, rl) = (self.ring.n, self.ring.rlen());
        if taps == 0 || kernels.len() != sh.k_in * taps {
            return Err("kernels must hold taps coefficients for each of k_in channels");
        }
        if x.ct.k != sh.k1 {
            return Err("ciphertext count does not match the shape's k1");
        }
        if x.support + taps - 1 > n {
            return Err("support + taps - 1 exceeds n: the negacyclic product would wrap");
        }
        let mut plain = vec![0i64; sh.k1 * rl];
        for kk in 0..sh.k1 {
            for l in 0..DEG_W {
                let col = l * sh.k1 + kk;
                if col < sh.k_in {
                    for tau in 0..taps {
                        plain[kk * rl + l * n + tau] = kernels[col * taps + tau];
                    }
                }
            }
        }
        let p_inf = (0..sh.k1)
            .flat_map(|kk| self.tm.encode(&plain[kk * rl..(kk + 1) * rl], n))
            .map(|v| v.unsigned_abs())
            .max()
            .unwrap_or(0) as f64;
        let coeff_bound = taps.min(x.support) as f64 * self.ring.gamma_w as f64 * p_inf * x.coeff_bound;
        Ok(ConvOperand { ct: self.mul_plain_rvec(&x.ct, &plain), support: x.support + taps - 1, coeff_bound })
    }

    /// [`Self::lora_forward`] on a left operand that is not necessarily fresh: the worst-case noise of every
    /// stage is computed from the operand's coefficient bound, and the pass is refused if any stage would
    /// exceed its modulus. The operand's support must still fit the ring (it does by construction).
    pub fn lora_forward_operand(&self, x: &ConvOperand, ct_a: &RVecCt, ct_b: &RVecCt, sh: &LoraShape) -> Result<OutCt, String> {
        let b = noise_bound_left(self.ring.n, self.t(), self.ring.gamma_w, self.mode, sh, x.coeff_bound);
        let (lq, lq0, lqo) = ((self.ring.q_data() as f64).log2(), (self.ring.pr[0].p as f64).log2(), (self.ring.pr[self.ring.out_idx()].p as f64).log2());
        if !(b.stage2 < lq - 1.0 && b.out_q0 < lq0 - 1.0 && b.out < lqo - 1.0) {
            return Err(format!("left operand bound 2^{:.1} does not fit: {b:?}", x.coeff_bound.log2()));
        }
        let left = self.relinearize_extract_rank(self.tensor_rank(&x.ct, ct_a, sh.r));
        let left = self.trace_w_rvec(&left);
        Ok(self.relin_switch_out(self.tensor(&left, ct_b)))
    }

    /// `left ⊛ right`: per `(prime, slot)` the `(2n x K) * (K x 2n)` product of `[b_u; a_u]` and `[b_v, a_v]`.
    pub fn tensor(&self, left: &RVecCt, right: &RVecCt) -> TensorCt {
        let ring = self.ring;
        let (n, rl, kdim) = (ring.n, ring.rlen(), left.k);
        assert_eq!(right.k, kdim);
        let (nn, n2) = (n * n, 2 * n);
        let lv = left.b.len();
        assert_eq!(right.b.len(), lv);
        let mut c: [Vec<Vec<u64>>; 4] = std::array::from_fn(|_| vec![vec![0u64; ring.r2len()]; lv]);
        let planes = par_map(lv * DEG_W, |jl| {
            let (j, l) = (jl / DEG_W, jl % DEG_W);
            let pr = &ring.pr[j];
            let gather = |ct: &RVecCt| -> Vec<u64> {
                let mut m = vec![0u64; n2 * kdim];
                for kk in 0..kdim {
                    let off = kk * rl + l * n;
                    for x in 0..n {
                        m[x * kdim + kk] = ct.b[j][off + x];
                        m[(n + x) * kdim + kk] = ct.a[j][off + x];
                    }
                }
                m
            };
            let (lm, rm) = (gather(left), gather(right));
            let mut out = vec![0u64; n2 * n2];
            mod_gemm_abt(pr, &lm, &rm, n2, n2, kdim, &mut out);
            (j, l, out)
        });
        for (j, l, out) in planes {
            for xp in 0..n2 {
                let (hx, x) = (xp / n, xp % n);
                for (hz, half) in out[xp * n2..(xp + 1) * n2].chunks_exact(n).enumerate() {
                    let comp = hx + 2 * hz; // (b,b) -> 0, (a,b) -> 1, (b,a) -> 2, (a,a) -> 3
                    c[comp][j][l * nn + x * n..l * nn + x * n + n].copy_from_slice(half);
                }
            }
        }
        TensorCt { c }
    }

    /// [`Self::tensor`] for a rank-`r` intermediate ([`TensorCtRank`]). `X` and `Z` are separate variables, so
    /// `f_k(X) g_k(Z)` is an outer product in `Z` and `b_v` may enter as `Z`-coefficients: the `c_0, c_1` columns
    /// of the per-`(prime, slot)` GEMM shrink from `n` evaluations to `r` coefficients (`2n x K x (n + r)` in place
    /// of `2n x K x 2n`). Bit-identical to extracting the first `r` `Z`-coefficients of `c_0, c_1` from
    /// [`Self::tensor`].
    pub fn tensor_rank(&self, left: &RVecCt, right: &RVecCt, r: usize) -> TensorCtRank {
        let ring = self.ring;
        let (n, rl, kdim) = (ring.n, ring.rlen(), left.k);
        assert!(right.k == kdim && r <= n);
        // The GEMM kernel takes columns in fours; rows `r..rp` stay zero.
        let rp = r.next_multiple_of(4);
        let (nn, n2, cols) = (n * n, 2 * n, rp + n);
        // `b_v` with `Z` in the coefficient domain (slots stay evaluated): one inverse NTT per row.
        let lv = left.b.len();
        assert_eq!(right.b.len(), lv);
        let bz: Vec<Vec<u64>> = (0..lv)
            .map(|j| {
                let mut v = right.b[j].clone();
                ring.pr[j].ntt_rows(&mut v, true);
                v
            })
            .collect();
        let planes = par_map(lv * DEG_W, |jl| {
            let (j, l) = (jl / DEG_W, jl % DEG_W);
            let pr = &ring.pr[j];
            let mut lm = vec![0u64; n2 * kdim];
            let mut rm = vec![0u64; cols * kdim];
            for kk in 0..kdim {
                let off = kk * rl + l * n;
                for x in 0..n {
                    lm[x * kdim + kk] = left.b[j][off + x];
                    lm[(n + x) * kdim + kk] = left.a[j][off + x];
                    rm[(rp + x) * kdim + kk] = right.a[j][off + x];
                }
                for zz in 0..r {
                    rm[zz * kdim + kk] = bz[j][off + zz];
                }
            }
            let mut out = vec![0u64; n2 * cols];
            mod_gemm_abt(pr, &lm, &rm, n2, cols, kdim, &mut out);
            (j, l, out)
        });
        let mut c01: [Vec<Vec<u64>>; 2] = std::array::from_fn(|_| vec![vec![0u64; r * rl]; lv]);
        let mut c23: [Vec<Vec<u64>>; 2] = std::array::from_fn(|_| vec![vec![0u64; ring.r2len()]; lv]);
        for (j, l, out) in planes {
            for xp in 0..n2 {
                let (hx, x) = (xp / n, xp % n);
                let row = &out[xp * cols..(xp + 1) * cols];
                for (zz, &v) in row[..r].iter().enumerate() {
                    c01[hx][j][zz * rl + l * n + x] = v;
                }
                c23[hx][j][l * nn + x * n..l * nn + x * n + n].copy_from_slice(&row[rp..]);
            }
        }
        TensorCtRank { r, c01, c23 }
    }

    /// [`C127Ring::mod_down`] by the deployed special prime, keeping the plaintext modulo `tmul`.
    pub(crate) fn mod_down(&self, u: Vec<Vec<u64>>, shape: Shape, tmul: u64) -> Vec<Vec<u64>> {
        self.ring.mod_down(u, shape, tmul, &self.ring.specials)
    }

    /// [`C127Ring::mod_up`] with one digit per data prime (the deployed layout).
    pub(crate) fn mod_up(&self, c: &[Vec<u64>], shape: Shape) -> Vec<Vec<Vec<u64>>> {
        self.ring.mod_up(c, shape, &KsLayout::per_prime(self.ring, c.len()))
    }

    pub(crate) fn zero_qp(&self, shape: Shape) -> QpPair {
        self.ring.zero_qp(shape, self.ring.l, self.ring.specials.len())
    }

    pub(crate) fn ks_acc_r2key(&self, digits: &[Vec<Vec<u64>>], key: &KsKey, u: &mut QpPair) {
        self.ring.ks_acc_r2key(digits, key, u)
    }

    fn ks_acc_rkey<'k>(
        &self,
        digits: &[Vec<Vec<u64>>],
        shape: Shape,
        rot: usize,
        key_of: impl Fn(usize) -> Option<&'k KsKey> + Sync,
        u: &mut QpPair,
    ) {
        self.ring.ks_acc_rkey(digits, shape, (1, rot), key_of, u)
    }

    pub(crate) fn mod_down_pair(&self, u: QpPair, shape: Shape) -> QpPair {
        let [u0, u1] = u;
        [self.mod_down(u0, shape, self.t()), self.mod_down(u1, shape, self.t())]
    }

    /// `(v_0, v_1)` with `v_0 + v_1 s_X = c s' + t N (mod Q)` for an `R2` key's target `s'`.
    pub fn key_switch(&self, c: &[Vec<u64>], key: &KsKey) -> Ct2 {
        let mut u = self.zero_qp(Shape::R2);
        self.ks_acc_r2key(&self.mod_up(c, Shape::R2), key, &mut u);
        Ct2 { d: self.mod_down_pair(u, Shape::R2) }
    }

    /// `(X -> X^h)` applied to every `R` element of an [`Shape::RVec`] buffer, `h = hs(blk)`.
    fn galois_blocks(&self, j: usize, v: &[u64], hs: impl Fn(usize) -> usize + Sync) -> Vec<u64> {
        let ring = self.ring;
        let (n, rl) = (ring.n, ring.rlen());
        let mut out = vec![0u64; v.len()];
        par_chunks_mut(&mut out, rl, |blk, dst| {
            let h = hs(blk);
            let perm: Vec<usize> = (0..n).map(|x| ring.galois_index(j, h, x)).collect();
            let src = &v[blk * rl..(blk + 1) * rl];
            for (l, dl) in dst.chunks_exact_mut(n).enumerate() {
                for (x, d) in dl.iter_mut().enumerate() {
                    *d = src[l * n + perm[x]];
                }
            }
        });
        out
    }

    /// Galois-orbit untwist of `c s_Z` ([`RelinMode::GaloisBsgs`]), added to `u` (`R2`, modulo `Q P`) so that
    /// `u_0 + u_1 s_X = P c s_Z + t N`.
    ///
    /// Orbit `g = G b` is the `R` element `p_g(X) = c(X, X^g)`, and `p_g s_Z = p_g sigma_g(s)` there. Baby
    /// step: switch `sigma_G^{-1}(p_g) sigma_b(s)` to `s` (`v_0` stays modulo `Q P`, `v_1` goes down by `ModDown`).
    /// Giant step: `sigma_G(v_0) + P sigma_G(v_1) sigma_G(s)`, switching `sigma_G(v_1)` with `sigma_G`.
    /// All orbit noise is a multiple of `t n`, so reassembling (`n Pi_g` is integral) leaves a multiple of `t`.
    pub(crate) fn untwist_s_z(&self, c: &[Vec<u64>], u: &mut QpPair) {
        let ring = self.ring;
        let gk = self.keys.galois.as_ref().expect("orbit keys");
        let (lq, sp) = (ring.l, ring.sp());
        assert_eq!(sp, lq, "the orbit untwist runs on the deployed layout");
        let (n, rl, b5) = (ring.n, ring.rlen(), gk.b5);
        let orbits: Vec<_> = (0..n).map(|o| orbit_params(n, b5, o)).collect();
        let shape = Shape::RVec(n);
        // Gather `sigma_G^{-1}(p_g)`: entry `x` is `c(x', z_g(x'))` with `x' = index of G^{-1} e(x)`.
        let gathered: Vec<Vec<u64>> = (0..lq)
            .map(|j| {
                let mut out = vec![0u64; n * rl];
                par_chunks_mut(&mut out, rl, |o, blk| {
                    let (g, _, _, _, ginv) = orbits[o];
                    for x in 0..n {
                        let xp = ring.galois_index(j, ginv, x);
                        let zp = ring.galois_index(j, g, xp);
                        for l in 0..DEG_W {
                            blk[l * n + x] = c[j][(l * n + xp) * n + zp];
                        }
                    }
                });
                out
            })
            .collect();
        let mut v = self.zero_qp(shape);
        self.ks_acc_rkey(&self.mod_up(&gathered, shape), shape, 0, |o| Some(&gk.baby[orbits[o].1]), &mut v);
        drop(gathered);
        let [v0, v1] = v;
        let v1m = self.mod_down(v1, shape, self.t() * n as u64);
        let mut w: QpPair = [
            (0..=lq).map(|j| self.galois_blocks(j, &v0[j], |o| orbits[o].3)).collect(),
            vec![vec![0u64; n * rl]; lq + 1],
        ];
        drop(v0);
        let mut h: Vec<Vec<u64>> = (0..lq).map(|j| self.galois_blocks(j, &v1m[j], |o| orbits[o].3)).collect();
        for j in 0..lq {
            let pr = &ring.pr[j];
            let pm = pr.ctx().to_mont(ring.pr[sp].p % pr.p);
            for o in (0..n).filter(|&o| orbits[o].2 == 0) {
                for (d, s) in w[1][j][o * rl..(o + 1) * rl].iter_mut().zip(&mut h[j][o * rl..(o + 1) * rl]) {
                    *d = pr.mul(*s, pm);
                    *s = 0;
                }
            }
        }
        self.ks_acc_rkey(&self.mod_up(&h, shape), shape, 0, |o| orbits[o].2.checked_sub(1).map(|m| &gk.giant[m]), &mut w);
        drop(h);
        // Scatter orbit `g`'s `R` element back to the points `(x, z_g(x))`.
        for (uc, wc) in u.iter_mut().zip(&w) {
            for j in 0..=lq {
                let pr = &ring.pr[j];
                let src = &wc[j];
                par_chunks_mut(&mut uc[j], n, |row, dst| {
                    let x = row % n;
                    for (o, orb) in orbits.iter().enumerate() {
                        let z = ring.galois_index(j, orb.0, x);
                        dst[z] = pr.add(dst[z], src[o * rl + row]);
                    }
                });
            }
        }
    }

    /// `u` modulo `Q P` with `u_0 + u_1 s_X = P (c_2 s_Z + c_3 s_X s_Z) + t N`.
    pub(crate) fn relin_accumulate(&self, c2: &[Vec<u64>], c3: &[Vec<u64>]) -> QpPair {
        let mut u = self.zero_qp(Shape::R2);
        match self.mode {
            RelinMode::HybridR2 => {
                self.ks_acc_r2key(&self.mod_up(c2, Shape::R2), self.keys.k_z.as_ref().expect("s_Z key"), &mut u)
            }
            RelinMode::GaloisBsgs => self.untwist_s_z(c2, &mut u),
        }
        self.ks_acc_r2key(&self.mod_up(c3, Shape::R2), &self.keys.k_xz, &mut u);
        u
    }

    /// One `Switch_big` pass removing `c_2 s_Z` and `c_3 s_X s_Z` over all of `R2`; both inner products share
    /// one `ModDown`.
    pub fn relinearize(&self, tc: TensorCt) -> Ct2 {
        let u = self.relin_accumulate(&tc.c[2], &tc.c[3]);
        let [c0, c1, _, _] = tc.c;
        let mut d = [c0, c1];
        add_parts(self.ring, &mut d, &self.mod_down_pair(u, Shape::R2));
        Ct2 { d }
    }

    /// Relinearization for a rank-`r` intermediate: the inner products run over `R2`, but only the first `r`
    /// `Z`-coefficients of the accumulators (and of `c_0, c_1`) are kept, and `ModDown` runs on those `r`
    /// `R` elements. Returns the `r` left-operand ciphertexts; bit-identical to `extract_left(relinearize(.))`.
    pub fn relinearize_extract(&self, tc: TensorCt, r: usize) -> RVecCt {
        let ring = self.ring;
        let u = self.relin_accumulate(&tc.c[2], &tc.c[3]);
        let u: QpPair = u.map(|uc| uc.iter().enumerate().map(|(j, v)| ring.extract_cols(j, v, r)).collect());
        let ks = self.mod_down_pair(u, Shape::RVec(r));
        let [c0, c1, _, _] = tc.c;
        let mut d: QpPair = [c0, c1].map(|cc| cc.iter().enumerate().map(|(j, v)| ring.extract_cols(j, v, r)).collect());
        add_parts(ring, &mut d, &ks);
        let [b, a] = d;
        RVecCt { k: r, b, a, seed_a: None }
    }

    /// [`Self::relinearize_extract`] on a [`TensorCtRank`]; bit-identical to it on the full tensor.
    pub fn relinearize_extract_rank(&self, tc: TensorCtRank) -> RVecCt {
        let ring = self.ring;
        let r = tc.r;
        let [c2, c3] = tc.c23;
        let u = self.relin_accumulate(&c2, &c3);
        drop((c2, c3));
        let u: QpPair = u.map(|uc| uc.iter().enumerate().map(|(j, v)| ring.extract_cols(j, v, r)).collect());
        let ks = self.mod_down_pair(u, Shape::RVec(r));
        let mut d = tc.c01;
        add_parts(ring, &mut d, &ks);
        let [b, a] = d;
        RVecCt { k: r, b, a, seed_a: None }
    }

    /// `ct + sum_{s in steps} sigma^s(ct)`: one `ModUp` of `d_1` (hoisted across the automorphisms) and one
    /// `ModDown` of the summed inner products.
    fn add_automorphisms(&self, d: &QpPair, shape: Shape, steps: &[usize]) -> QpPair {
        let ring = self.ring;
        let digits = self.mod_up(&d[1], shape);
        let mut u = self.zero_qp(shape);
        for &st in steps {
            self.ks_acc_rkey(&digits, shape, st, |_| Some(self.sigma_key(st)), &mut u);
        }
        drop(digits);
        let mut out = d.clone();
        for &st in steps {
            let rot: Vec<Vec<u64>> = d[0]
                .iter()
                .map(|v| {
                    let mut v = v.clone();
                    ring.sigma_slots(&mut v, st, shape);
                    v
                })
                .collect();
            add_parts(ring, &mut out, &[rot, vec![vec![0u64; shape.len(ring)]; d[0].len()]]);
        }
        add_parts(ring, &mut out, &self.mod_down_pair(u, shape));
        out
    }

    fn sigma_key(&self, step: usize) -> &KsKey {
        let ki = TRACE_STEPS.iter().position(|&s| s == step).expect("no key for this automorphism");
        &self.keys.k_sigma[ki]
    }

    /// `Tr_{O_W / Z}` slotwise, `(1 + s^9)(1 + s^3 + s^6)(1 + s + s^2)`: three hoisted key-switch passes.
    fn trace_parts(&self, d: &QpPair, shape: Shape) -> QpPair {
        let acc = self.add_automorphisms(d, shape, &[9]);
        let acc = self.add_automorphisms(&acc, shape, &[3, 6]);
        self.add_automorphisms(&acc, shape, &[1, 2])
    }

    /// Trace of an `R2` ciphertext: every slot ends up holding the sum of all 18.
    pub fn trace_w(&self, ct: &Ct2) -> Ct2 {
        Ct2 { d: self.trace_parts(&ct.d, Shape::R2) }
    }

    /// Trace of `k` `R`-ciphertexts (the `R`-sized keys act on each element alone).
    pub fn trace_w_rvec(&self, ct: &RVecCt) -> RVecCt {
        let [b, a] = self.trace_parts(&[ct.b.clone(), ct.a.clone()], Shape::RVec(ct.k));
        RVecCt { k: ct.k, b, a, seed_a: None }
    }

    /// The first `r` `Z`-coefficients of `d_0 + d_1 s_X` as `r` left-operand ciphertexts.
    pub fn extract_left(&self, ct: &Ct2, r: usize) -> RVecCt {
        let ring = self.ring;
        let [b, a] = ct.d.clone().map(|c| c.iter().enumerate().map(|(j, v)| ring.extract_cols(j, v, r)).collect());
        RVecCt { k: r, b, a, seed_a: None }
    }

    /// `(u - delta) / (P q_1)` modulo `q_0`, `delta = t [u t^{-1}]_{P q_1}`: drops `q_1` and `P` in one pass.
    /// Returns the coefficient domain (Montgomery residues modulo `q_0`).
    fn mod_down_to_q0(&self, mut u: Vec<Vec<u64>>) -> Vec<u64> {
        let ring = self.ring;
        let t = self.t();
        let sp = ring.sp();
        assert_eq!((ring.l, sp), (2, 2), "the output path runs on the deployed two-prime chain");
        let (q0, q1, p) = (ring.pr[0].p, ring.pr[1].p, ring.pr[sp].p);
        let (pr0, pr1, pp) = (&ring.pr[0], &ring.pr[1], &ring.pr[sp]);
        let mut r1 = std::mem::take(&mut u[1]);
        ring.inv_r2(1, &mut r1);
        let mut rp = std::mem::take(&mut u[sp]);
        ring.inv_r2(sp, &mut rp);
        // `v = [u t^{-1}]_{P q_1}` by CRT from its residues, centered, then `delta = t v` reduced modulo `q_0`
        // without leaving Montgomery form: `v = a + P h - [v > P q_1 / 2] P q_1`.
        let (c0, c1, cp) = (pr0.ctx(), pr1.ctx(), pp.ctx());
        let tinv_p = cp.to_mont(invmod(t % p, p));
        let tinv_q1 = c1.to_mont(invmod(t % q1, q1));
        let pinv_q1 = c1.to_mont(invmod(p % q1, q1));
        let half = (p as u128 * q1 as u128) / 2;
        let p_q0 = c0.to_mont(p % q0);
        let pq1_q0 = c0.to_mont(((p as u128 * q1 as u128) % q0 as u128) as u64);
        let tm0 = c0.to_mont(t % q0);
        // `a < P < q_0, q_1` and `h < q_1 < 2^64`, so `x r2` is a valid `redc` input for every target prime.
        debug_assert!(p < q0 && p < q1);
        let delta: Vec<u64> = par_map_index(rp.len(), |i| {
            let a = cp.from_mont(pp.mul(rp[i], tinv_p));
            let b = pr1.mul(r1[i], tinv_q1);
            let h = c1.from_mont(pr1.mul(pr1.sub(b, c1.mul(a, c1.r2)), pinv_q1));
            let mut v = pr0.add(c0.mul(a, c0.r2), pr0.mul(c0.mul(h, c0.r2), p_q0));
            if a as u128 + p as u128 * h as u128 > half {
                v = pr0.sub(v, pq1_q0);
            }
            pr0.mul(v, tm0)
        });
        drop((r1, rp));
        let inv = pr0.ctx().to_mont(invmod(((p as u128 * q1 as u128) % q0 as u128) as u64, q0));
        let mut v = std::mem::take(&mut u[0]);
        ring.inv_r2(0, &mut v);
        ring.par_zip2(&mut v, &delta, |d, s| *d = pr0.mul(pr0.sub(*d, s), inv));
        v
    }

    /// BGV switch `q_0 -> q_out` of coefficient-domain Montgomery residues: `c' = (q_out c - delta) / q_0`
    /// with `delta = t [q_out c t^{-1}]_{q_0}`, so `delta = q_out c (mod q_0)`, `delta = 0 (mod t)` and
    /// `|delta| <= t q_0 / 2`. Modulo `q_out` the term `q_out c` vanishes: `c' = -t q_0^{-1} w`,
    /// `w = [q_out t^{-1} c]_{q_0}`. Returns canonical residues modulo `q_out`.
    fn switch_q0_to_out(&self, v: &[u64]) -> Vec<u64> {
        let (pr0, po) = (&self.ring.pr[0], &self.ring.pr[self.ring.out_idx()]);
        let (q0, qo, t) = (pr0.p, po.p, self.t());
        let k0 = pr0.ctx().to_mont(mulmod(qo % q0, invmod(t % q0, q0), q0));
        let ko = po.ctx().to_mont(mulmod(qo - t % qo, invmod(q0 % qo, qo), qo));
        par_map_slice(v, |&c| po.ctx().from_mont(po.mul(po.from_i64(pr0.centered(pr0.mul(c, k0))), ko)))
    }

    /// Final relinearization fused with the output modulus switch: the stage-2 tensor `(c_0, .., c_3)` modulo `Q`
    /// becomes `(d_0, d_1)` modulo `q_0` (one `ModDown` by `P q_1`), then modulo `q_out` (coefficient domain).
    pub fn relin_switch_out(&self, tc: TensorCt) -> OutCt {
        let ring = self.ring;
        let mut u = self.relin_accumulate(&tc.c[2], &tc.c[3]);
        let [c0, c1, _, _] = tc.c;
        for (uc, cc) in u.iter_mut().zip([c0, c1]) {
            for j in 0..ring.l {
                let pr = &ring.pr[j];
                let pm = pr.ctx().to_mont(ring.pr[ring.sp()].p % pr.p);
                ring.par_zip2(&mut uc[j], &cc[j], |d, s| *d = pr.add(*d, pr.mul(s, pm)));
            }
        }
        let [u0, u1] = u;
        OutCt { d: [u0, u1].map(|uc| self.switch_q0_to_out(&self.mod_down_to_q0(uc))) }
    }

    /// Decrypts an [`OutCt`]: slot values `[l][x][z]` and `log2 max|integer modulo q_out|`.
    pub fn decrypt_out(&self, ct: &OutCt) -> (Vec<i64>, f64) {
        let ring = self.ring;
        let (n, nn) = (ring.n, ring.n * ring.n);
        let out = ring.out_idx();
        let pr = &ring.pr[out];
        let s = &self.keys.sk.s_eval[out];
        assert!(ct.d.iter().all(|c| c.len() == ring.r2len()));
        let mut m: Vec<u64> = par_map_slice(&ct.d[1], |&v| pr.ctx().to_mont(v));
        ring.fwd_r2(out, &mut m);
        par_chunks_mut(&mut m, n, |row, dst| {
            let sv = s[row];
            for d in dst {
                *d = pr.mul(*d, sv);
            }
        });
        ring.inv_r2(out, &mut m);
        ring.par_zip2(&mut m, &ct.d[0], |d, c| *d = pr.add(*d, pr.ctx().to_mont(c)));
        let t = self.t();
        // The message is `q_out (q_0 q_1)^{-1} m` modulo `t`; undo the factor.
        let fix = mulmod(mulmod(ring.pr[0].p % t, ring.pr[1].p % t, t), invmod(pr.p % t, t), t) as i64;
        let mx = par_map(m.len().div_ceil(1 << 14), |c| {
            m[c << 14..((c + 1) << 14).min(m.len())].iter().map(|&v| pr.centered(v).unsigned_abs()).max().unwrap_or(0)
        })
        .into_iter()
        .max()
        .unwrap_or(0);
        let ti = t as i64;
        // `|v mod t|, fix < t < 2^21`, so the product fits.
        let coef: Vec<i64> = par_map_slice(&m, |&v| (pr.centered(v) % ti) * fix % ti);
        (self.tm.decode(&coef, nn), if mx == 0 { 0.0 } else { (mx as f64).log2() })
    }

    /// Decrypts a 2- or 4-component `R2` ciphertext: slot values `[l][x][z]` and `log2 max|noise + message|`.
    pub fn decrypt_r2(&self, comps: &[&Vec<Vec<u64>>]) -> (Vec<i64>, f64) {
        let ring = self.ring;
        let (n, nn) = (ring.n, ring.n * ring.n);
        assert!(comps.len() == 2 || comps.len() == 4);
        let res: Vec<Vec<u64>> = (0..ring.l)
            .map(|j| {
                let pr = &ring.pr[j];
                let s = &self.keys.sk.s_eval[j];
                let mut m = vec![0u64; ring.r2len()];
                par_chunks_mut(&mut m, nn, |l, plane| {
                    for (xz, d) in plane.iter_mut().enumerate() {
                        let idx = l * nn + xz;
                        let (sx, sz) = (s[l * n + xz / n], s[l * n + xz % n]);
                        let mut v = pr.add(comps[0][j][idx], pr.mul(comps[1][j][idx], sx));
                        if comps.len() == 4 {
                            v = pr.add(v, pr.mul(pr.add(comps[2][j][idx], pr.mul(comps[3][j][idx], sx)), sz));
                        }
                        *d = v;
                    }
                });
                ring.inv_r2(j, &mut m);
                m.iter().map(|&v| pr.ctx().from_mont(v)).collect()
            })
            .collect();
        let (coef, noise) = self.crt_center_mod_t(&res[0], &res[1]);
        (self.tm.decode(&coef, nn), noise)
    }

    pub fn decrypt_rvec(&self, ct: &RVecCt) -> (Vec<i64>, f64) {
        let ring = self.ring;
        let rl = ring.rlen();
        let res: Vec<Vec<u64>> = (0..ring.l)
            .map(|j| {
                let pr = &ring.pr[j];
                let mut out = vec![0u64; ct.k * rl];
                par_chunks_mut(&mut out, rl, |kk, dst| {
                    let mut m: Vec<u64> = (0..rl)
                        .map(|i| pr.add(ct.b[j][kk * rl + i], pr.mul(ct.a[j][kk * rl + i], self.keys.sk.s_eval[j][i])))
                        .collect();
                    ring.inv_r(j, &mut m);
                    for (d, v) in dst.iter_mut().zip(m) {
                        *d = pr.ctx().from_mont(v);
                    }
                });
                out
            })
            .collect();
        let (coef, noise) = self.crt_center_mod_t(&res[0], &res[1]);
        let slots = (0..ct.k).flat_map(|kk| self.tm.decode(&coef[kk * rl..(kk + 1) * rl], ring.n)).collect();
        (slots, noise)
    }

    fn crt_center_mod_t(&self, r0: &[u64], r1: &[u64]) -> (Vec<i64>, f64) {
        assert_eq!(self.ring.l, 2, "two-prime CRT decryption of the deployed chain");
        let (q0, q1) = (self.ring.pr[0].p, self.ring.pr[1].p);
        let q0inv = invmod(q0 % q1, q1);
        let qq = q0 as u128 * q1 as u128;
        let t = self.t() as i128;
        let pairs = par_map(r0.len().div_ceil(1 << 14), |c| {
            let (s, e) = (c << 14, ((c + 1) << 14).min(r0.len()));
            let mut mx = 0u128;
            let v: Vec<i64> = (s..e)
                .map(|i| {
                    let h = mulmod((r1[i] + q1 - r0[i] % q1) % q1, q0inv, q1);
                    let x = r0[i] as u128 + q0 as u128 * h as u128;
                    let xc = if x > qq / 2 { x as i128 - qq as i128 } else { x as i128 };
                    mx = mx.max(xc.unsigned_abs());
                    xc.rem_euclid(t) as i64
                })
                .collect();
            (v, mx)
        });
        let mx = pairs.iter().map(|p| p.1).max().unwrap_or(0);
        let mut out = Vec::with_capacity(r0.len());
        for (v, _) in pairs {
            out.extend(v);
        }
        (out, if mx == 0 { 0.0 } else { (mx as f64).log2() })
    }

    pub fn encode_x(&self, x: &[i8], sh: &LoraShape) -> Vec<i64> {
        let (n, rl) = (self.ring.n, self.ring.rlen());
        let mut v = vec![0i64; sh.k1 * rl];
        for kk in 0..sh.k1 {
            for l in 0..DEG_W {
                let col = l * sh.k1 + kk;
                if col < sh.k_in {
                    for tok in 0..sh.t_tok {
                        v[kk * rl + l * n + tok] = x[tok * sh.k_in + col] as i64;
                    }
                }
            }
        }
        v
    }

    pub fn encode_a(&self, a: &[i8], sh: &LoraShape) -> Vec<i64> {
        let (n, rl) = (self.ring.n, self.ring.rlen());
        let mut v = vec![0i64; sh.k1 * rl];
        for kk in 0..sh.k1 {
            for l in 0..DEG_W {
                let row = l * sh.k1 + kk;
                if row < sh.k_in {
                    for j in 0..sh.r {
                        v[kk * rl + l * n + j] = a[row * sh.r + j] as i64;
                    }
                }
            }
        }
        v
    }

    pub fn encode_b(&self, b: &[i8], sh: &LoraShape) -> Vec<i64> {
        let (n, rl) = (self.ring.n, self.ring.rlen());
        let mut v = vec![0i64; sh.r * rl];
        for j in 0..sh.r {
            for col in 0..sh.n_out {
                v[j * rl + (col / n) * n + col % n] = b[j * sh.n_out + col] as i64;
            }
        }
        v
    }

    /// Output `T x N_out` from decrypted slots `[l][x][z]`.
    pub fn decode_out(&self, slots: &[i64], sh: &LoraShape) -> Vec<i64> {
        let n = self.ring.n;
        let mut out = vec![0i64; sh.t_tok * sh.n_out];
        for tok in 0..sh.t_tok {
            for col in 0..sh.n_out {
                out[tok * sh.n_out + col] = slots[((col / n) * n + tok) * n + col % n];
            }
        }
        out
    }

    /// Worst-case bounds of this instance; see [`noise_bound`].
    pub fn lora_noise_bound_log2(&self, sh: &LoraShape) -> NoiseBound {
        noise_bound(self.ring.n, self.t(), self.ring.gamma_w, self.mode, sh)
    }

    /// Asserts the worst-case noise of every stage fits its modulus.
    pub fn check_noise(&self, sh: &LoraShape) -> NoiseBound {
        let b = self.lora_noise_bound_log2(sh);
        let (lq, lq0, lqo) = ((self.ring.q_data() as f64).log2(), (self.ring.pr[0].p as f64).log2(), (self.ring.pr[self.ring.out_idx()].p as f64).log2());
        assert!(b.stage2 < lq - 1.0, "worst-case stage-2 noise 2^{:.1} exceeds Q / 2", b.stage2);
        assert!(b.out_q0 < lq0 - 1.0, "worst-case output noise 2^{:.1} exceeds q_0 / 2", b.out_q0);
        assert!(b.out < lqo - 1.0, "worst-case output noise 2^{:.1} exceeds q_out / 2", b.out);
        b
    }

    /// Stage 1, rank-`r` relinearization, trace over `R`-ciphertexts, stage 2, and the fused final
    /// relinearization / modulus switch. The result decrypts ([`Self::decrypt_out`]) to `X A B mod t`.
    pub fn lora_forward(&self, ct_x: &RVecCt, ct_a: &RVecCt, ct_b: &RVecCt, sh: &LoraShape) -> OutCt {
        self.check_noise(sh);
        let left = self.relinearize_extract_rank(self.tensor_rank(ct_x, ct_a, sh.r));
        let left = self.trace_w_rvec(&left);
        self.relin_switch_out(self.tensor(&left, ct_b))
    }
}

/// Worst-case `l_inf` bounds per stage (`|e| <= 1`, centered messages `<= t / 2`, digits `<= q_i / 2`,
/// `ModDown` rounding `<= t / 2` per coefficient of both components).
///
/// The switch `q_0 -> q_out` scales the noise by `q_out / q_0` and adds one more rounding
/// `(delta_0 + delta_1 s) / q_0`, at most `t / 2 (1 + n gamma_W)`. That rounding (`2^36.9` at `n = 512`), not the
/// `2^43.9` before the switch, sets the floor: `q_out > 2^37.903` leaves the output below `q_out / 2`.
pub fn noise_bound(n: usize, t: u64, gamma_w: u64, mode: RelinMode, sh: &LoraShape) -> NoiseBound {
    noise_bound_left(n, t, gamma_w, mode, sh, 1.5 * t as f64)
}

/// [`noise_bound`] with the left operand's coefficients bounded by `left` instead of a fresh `1.5 t`.
pub fn noise_bound_left(n: usize, t: u64, gamma_w: u64, mode: RelinMode, sh: &LoraShape, left: f64) -> NoiseBound {
    let (t, n, g) = (t as f64, n as f64, gamma_w as f64);
    let lq = 2usize;
    let qmax = RNS_PRIMES[..lq].iter().copied().max().unwrap() as f64;
    let (p, q1) = (RNS_PRIMES[lq] as f64, RNS_PRIMES[1] as f64);
    let fresh = 1.5 * t;
    let b1 = sh.k1 as f64 * g * left * fresh;
    let round = t * (0.5 + 0.5 * n * g);
    // One hybrid key switch before its final rounding: digits times key noise over `exp` monomials, `/ P`.
    let digit = |exp: f64| t * lq as f64 * (qmax / 2.0) * exp * g / p;
    let c2_term = match mode {
        RelinMode::HybridR2 => digit(n * n),
        // Per orbit, in units of `t n`: baby and giant digit terms, plus the baby `ModDown` rounding times
        // `s`; reassembly sums `n` orbits.
        RelinMode::GaloisBsgs => t * n * (2.0 * lq as f64 * (qmax / 2.0) * n * g / p + 0.5 * (1.0 + n * g)),
    };
    let c3_term = digit(n * n);
    let b_relin = b1 + c2_term + c3_term + round;
    let ks_r = digit(n) + round;
    let c1 = 2.0 * b_relin + ks_r;
    let c2 = 3.0 * c1 + 2.0 * ks_r;
    let c3 = 3.0 * c2 + 2.0 * ks_r;
    let b2 = sh.r as f64 * g * c3 * fresh;
    let out_q0 = (b2 + c2_term + c3_term) / q1 + round;
    let out = out_q0 * Q_OUT as f64 / RNS_PRIMES[0] as f64 + round;
    NoiseBound {
        stage1: b1.log2(),
        relin: b_relin.log2(),
        trace: c3.log2(),
        stage2: b2.log2(),
        out_q0: out_q0.log2(),
        out: out.log2(),
    }
}

/// `out[i][j] = sum_k lm[i][k] rm[j][k] mod p` (Montgomery inputs and output; `lm`, `rm` row-major over `k`).
pub(crate) fn mod_gemm_abt(pr: &PrimeRing, lm: &[u64], rm: &[u64], rows: usize, cols: usize, kdim: usize, out: &mut [u64]) {
    const RB: usize = 2;
    const CB: usize = 4;
    debug_assert!(rows.is_multiple_of(RB) && cols.is_multiple_of(CB));
    let ctx = pr.ctx();
    let p = pr.p;
    for i0 in (0..rows).step_by(RB) {
        for j0 in (0..cols).step_by(CB) {
            let mut res = [[0u64; CB]; RB];
            for k0 in (0..kdim).step_by(GEMM_KCHUNK) {
                let k1 = (k0 + GEMM_KCHUNK).min(kdim);
                let mut acc = [[0u128; CB]; RB];
                let la: [&[u64]; RB] = std::array::from_fn(|r| &lm[(i0 + r) * kdim + k0..(i0 + r) * kdim + k1]);
                let rb: [&[u64]; CB] = std::array::from_fn(|c| &rm[(j0 + c) * kdim + k0..(j0 + c) * kdim + k1]);
                for kk in 0..k1 - k0 {
                    let bv: [u64; CB] = std::array::from_fn(|c| rb[c][kk]);
                    for r in 0..RB {
                        let av = la[r][kk] as u128;
                        for c in 0..CB {
                            acc[r][c] += av * bv[c] as u128;
                        }
                    }
                }
                for r in 0..RB {
                    for c in 0..CB {
                        let s = res[r][c] + ctx.redc(acc[r][c]);
                        res[r][c] = if s >= p { s - p } else { s };
                    }
                }
            }
            for r in 0..RB {
                out[(i0 + r) * cols + j0..(i0 + r) * cols + j0 + CB].copy_from_slice(&res[r]);
            }
        }
    }
}

/// Exact integer CRT of two centered residue vectors modulo `T_PRIMES[0] * T_PRIMES[1]`.
pub fn crt_t(r0: &[i64], r1: &[i64]) -> Vec<i64> {
    let (t0, t1) = (T_PRIMES[0] as i128, T_PRIMES[1] as i128);
    let inv = invmod(T_PRIMES[0] % T_PRIMES[1], T_PRIMES[1]) as i128;
    let tt = t0 * t1;
    r0.iter()
        .zip(r1)
        .map(|(&a, &b)| {
            let h = ((b as i128 - a as i128) * inv).rem_euclid(t1);
            let v = (a as i128 + t0 * h).rem_euclid(tt);
            (if v > tt / 2 { v - tt } else { v }) as i64
        })
        .collect()
}
// ---------------------------------------------------------------------------------------------------------------
// Prime-power plaintext slots and leveled BGV over a chain: the arithmetic of the exact refresh.

/// `a^{-1} mod m` for any odd modulus `m` and unit `a` (extended Euclid).
pub fn inv_mod_any(a: u64, m: u64) -> u64 {
    let (mut r0, mut r1) = (m as i128, (a % m) as i128);
    let (mut s0, mut s1) = (0i128, 1i128);
    while r1 != 0 {
        let q = r0 / r1;
        (r0, r1) = (r1, r0 - q * r1);
        (s0, s1) = (s1, s0 - q * s1);
    }
    assert_eq!(r0, 1, "{a} is not a unit modulo {m}");
    s0.rem_euclid(m as i128) as u64
}

/// Characteristic polynomial of an integer matrix modulo `m` (Faddeev-LeVerrier; needs `1..=18` invertible mod
/// `m`). Coefficients low to high, monic.
fn charpoly_mod(c: &[[i64; DEG_W]; DEG_W], m: u64) -> Vec<u64> {
    let cm: Vec<Vec<u64>> = c.iter().map(|r| r.iter().map(|&v| v.rem_euclid(m as i64) as u64).collect()).collect();
    let mut coef = vec![0u64; DEG_W + 1];
    coef[DEG_W] = 1;
    let mut mk = vec![vec![0u64; DEG_W]; DEG_W];
    for k in 1..=DEG_W {
        // M_k = C M_{k-1} + c_{n-k+1} I
        let mut next = vec![vec![0u64; DEG_W]; DEG_W];
        for i in 0..DEG_W {
            for j in 0..DEG_W {
                let mut acc = 0u64;
                for l in 0..DEG_W {
                    acc = (acc + mulmod(cm[i][l], mk[l][j], m)) % m;
                }
                next[i][j] = acc;
            }
            next[i][i] = (next[i][i] + coef[DEG_W - k + 1]) % m;
        }
        mk = next;
        // c_{n-k} = -tr(C M_k) / k
        let mut tr = 0u64;
        for i in 0..DEG_W {
            for l in 0..DEG_W {
                tr = (tr + mulmod(cm[i][l], mk[l][i], m)) % m;
            }
        }
        coef[DEG_W - k] = mulmod(m - tr % m, inv_mod_any(k as u64, m), m) % m;
    }
    coef
}

fn poly_eval_mod(f: &[u64], x: u64, m: u64) -> u64 {
    f.iter().rev().fold(0u64, |acc, &c| (mulmod(acc, x, m) + c) % m)
}

/// One root modulo the prime `p` of `f` (which splits into distinct linear factors), by Cantor-Zassenhaus.
fn some_root_mod_p(f: &[u64], p: u64) -> u64 {
    fn trim(mut v: Vec<u64>) -> Vec<u64> {
        while v.len() > 1 && *v.last().unwrap() == 0 {
            v.pop();
        }
        v
    }
    fn monic(v: Vec<u64>, p: u64) -> Vec<u64> {
        let inv = invmod(*v.last().unwrap(), p);
        v.iter().map(|&c| mulmod(c, inv, p)).collect()
    }
    fn divrem(a: &[u64], b: &[u64], p: u64) -> (Vec<u64>, Vec<u64>) {
        let (mut r, db) = (a.to_vec(), b.len() - 1);
        if r.len() <= db {
            return (vec![0], trim(r));
        }
        let mut q = vec![0u64; r.len() - db];
        let inv = invmod(b[db], p);
        for top in (db..r.len()).rev() {
            let c = mulmod(r[top], inv, p);
            q[top - db] = c;
            for i in 0..=db {
                r[top - db + i] = (r[top - db + i] + p - mulmod(c, b[i], p)) % p;
            }
        }
        r.truncate(db.max(1));
        (trim(q), trim(r))
    }
    fn mulm(a: &[u64], b: &[u64], g: &[u64], p: u64) -> Vec<u64> {
        let mut r = vec![0u64; a.len() + b.len() - 1];
        for (i, &x) in a.iter().enumerate() {
            for (j, &y) in b.iter().enumerate() {
                r[i + j] = (r[i + j] + mulmod(x, y, p)) % p;
            }
        }
        divrem(&r, g, p).1
    }
    fn gcd(a: &[u64], b: &[u64], p: u64) -> Vec<u64> {
        let (mut a, mut b) = (trim(a.to_vec()), trim(b.to_vec()));
        while !(b.len() == 1 && b[0] == 0) {
            let r = divrem(&a, &b, p).1;
            (a, b) = (b, r);
        }
        monic(a, p)
    }
    let mut g = monic(trim(f.to_vec()), p);
    let mut shift = 1u64;
    while g.len() > 2 {
        let (mut acc, mut base, mut e) = (vec![1u64], divrem(&[shift % p, 1], &g, p).1, (p - 1) / 2);
        while e > 0 {
            if e & 1 == 1 {
                acc = mulm(&acc, &base, &g, p);
            }
            base = mulm(&base, &base, &g, p);
            e >>= 1;
        }
        acc[0] = (acc[0] + p - 1) % p;
        let d = gcd(&g, &acc, p);
        if d.len() > 1 && d.len() < g.len() {
            let q = monic(divrem(&g, &d, p).0, p);
            g = if d.len() <= q.len() { d } else { q };
        }
        shift += 1;
        assert!(shift < 1000, "root finding did not converge");
    }
    (p - mulmod(g[0], invmod(g[1], p), p)) % p
}

/// `W`-slot matrices modulo `t = p^e` for a prime `p` that splits completely in `O_W` (`p mod 127` in `<2>`):
/// `fwd[l][w] = phi_l(eta_w) = v_{(l + w) mod 18}`, where `v_k = phi(eta_k)` for one ring homomorphism
/// `phi: O_W -> Z / p^e` and `phi_l = phi o sigma^l`. `v` is the eigenvector of multiplication by `eta_0` (in the
/// normal basis, from [`normal_basis_mul_table`]) for a root of its characteristic polynomial, lifted to `p^e`
/// by Newton's method, normalized by `sum_k v_k = phi(-1) = -1`.
pub fn w_slot_matrices_prime_power(p: u64, e: u32) -> ([[u64; DEG_W]; DEG_W], [[u64; DEG_W]; DEG_W]) {
    let t = p.checked_pow(e).expect("p^e overflows u64");
    assert!(is_prime_u64(p) && p > DEG_W as u64 && [1u64, 2, 4, 8, 16, 32, 64].contains(&(p % 127)), "p must split in O_W");
    let table = normal_basis_mul_table();
    let c0: [[i64; DEG_W]; DEG_W] = std::array::from_fn(|b| table[0][b]);
    let chi_t = charpoly_mod(&c0, t);
    let chi_p: Vec<u64> = chi_t.iter().map(|&c| c % p).collect();
    let mut r = some_root_mod_p(&chi_p, p);
    let dchi: Vec<u64> = (1..chi_t.len()).map(|i| mulmod(chi_t[i], i as u64 % t, t)).collect();
    for _ in 0..e.max(1) {
        let fr = poly_eval_mod(&chi_t, r, t);
        let dr = poly_eval_mod(&dchi, r, t);
        r = (r + t - mulmod(fr, inv_mod_any(dr, t), t)) % t;
    }
    assert_eq!(poly_eval_mod(&chi_t, r, t), 0);
    // Solve (C0 - r I) v = 0, sum v = -1 modulo t with unit pivots.
    let mut rows: Vec<Vec<u64>> = (0..DEG_W)
        .map(|b| {
            let mut row: Vec<u64> = (0..DEG_W).map(|k| c0[b][k].rem_euclid(t as i64) as u64).collect();
            row[b] = (row[b] + t - r) % t;
            row.push(0);
            row
        })
        .collect();
    let mut ones = vec![1u64; DEG_W];
    ones.push(t - 1);
    rows.push(ones);
    let mut piv_row = 0;
    for col in 0..DEG_W {
        let pr = (piv_row..rows.len()).find(|&i| rows[i][col] % p != 0).expect("rank deficient modulo p");
        rows.swap(piv_row, pr);
        let inv = inv_mod_any(rows[piv_row][col], t);
        for k in 0..=DEG_W {
            rows[piv_row][k] = mulmod(rows[piv_row][k], inv, t);
        }
        for i in 0..rows.len() {
            if i != piv_row && rows[i][col] != 0 {
                let f = rows[i][col];
                for k in 0..=DEG_W {
                    rows[i][k] = (rows[i][k] + t - mulmod(f, rows[piv_row][k], t)) % t;
                }
            }
        }
        piv_row += 1;
    }
    assert!(rows[DEG_W].iter().all(|&v| v == 0), "inconsistent eigen-system");
    let v: Vec<u64> = (0..DEG_W).map(|k| rows[k][DEG_W]).collect();
    for a in 0..DEG_W {
        for b in 0..DEG_W {
            let rhs = (0..DEG_W).fold(0u64, |acc, k| (acc + mulmod(table[a][b][k].rem_euclid(t as i64) as u64, v[k], t)) % t);
            assert_eq!(mulmod(v[a], v[b], t), rhs, "phi is not a ring homomorphism");
        }
    }
    let fwd: [[u64; DEG_W]; DEG_W] = std::array::from_fn(|l| std::array::from_fn(|w| v[(l + w) % DEG_W]));
    (fwd, invert_mod_any(&fwd, p, t))
}

/// Inverse of an 18 x 18 matrix modulo `t = p^k` (unit pivots).
fn invert_mod_any(m: &[[u64; DEG_W]; DEG_W], p: u64, t: u64) -> [[u64; DEG_W]; DEG_W] {
    let mut a = *m;
    let mut inv = [[0u64; DEG_W]; DEG_W];
    for (i, row) in inv.iter_mut().enumerate() {
        row[i] = 1;
    }
    for col in 0..DEG_W {
        let piv = (col..DEG_W).find(|&r| a[r][col] % p != 0).expect("matrix not invertible modulo p");
        a.swap(piv, col);
        inv.swap(piv, col);
        let pinv = inv_mod_any(a[col][col], t);
        for k in 0..DEG_W {
            a[col][k] = mulmod(a[col][k], pinv, t);
            inv[col][k] = mulmod(inv[col][k], pinv, t);
        }
        for r in 0..DEG_W {
            if r != col && a[r][col] != 0 {
                let f = a[r][col];
                for k in 0..DEG_W {
                    a[r][k] = (a[r][k] + t - mulmod(f, a[col][k], t)) % t;
                    inv[r][k] = (inv[r][k] + t - mulmod(f, inv[col][k], t)) % t;
                }
            }
        }
    }
    inv
}

/// A leveled BGV ciphertext of one `R` element: `(b, a)` in the evaluation domain over the data primes
/// `0..level`, plaintext modulus `t`, decrypting to `scale * mu (mod t)` for the message `mu`. `bound` is `log2` of
/// a worst-case bound on the centered integer `b + a s` (message plus noise), tracked through every operation.
#[derive(Clone)]
pub struct LevelCt {
    pub b: Vec<Vec<u64>>,
    pub a: Vec<Vec<u64>>,
    pub t: u64,
    pub scale: u64,
    pub bound: f64,
}

impl LevelCt {
    pub fn level(&self) -> usize {
        self.b.len()
    }
}

/// Evaluation keys of the leveled path for one secret: relinearization (`s^2`) and automorphism keys
/// `(X -> X^h, W -> sigma^rot(W))`, all with noise multiple `t_key` and digit structure `layout`.
pub struct LevelKeys {
    pub sk: SecretKey,
    pub t_key: u64,
    pub layout: KsLayout,
    pub relin: KsKey,
    pub autos: std::collections::BTreeMap<(usize, usize), KsKey>,
}

fn log2_add(a: f64, b: f64) -> f64 {
    let (hi, lo) = if a > b { (a, b) } else { (b, a) };
    if lo == f64::NEG_INFINITY { hi } else { hi + (1.0 + (lo - hi).exp2()).log2() }
}

impl LevelKeys {
    pub fn gen(ring: &C127Ring, sk: SecretKey, t_key: u64, layout: KsLayout, autos: &[(usize, usize)], seeds: &SeedSource) -> Self {
        let s2: Vec<Vec<u64>> = (0..ring.pr.len())
            .map(|j| sk.s_eval[j].iter().map(|&v| ring.pr[j].mul(v, v)).collect())
            .collect();
        let relin = KsKey::gen_layout(ring, &sk, t_key, &s2, KeyShape::R, layout.clone(), seeds, b"level/relin");
        let autos = autos
            .iter()
            .map(|&(h, rot)| {
                let tgt = sk.automorphism(ring, h, rot);
                let label = format!("level/auto/{h}/{rot}");
                ((h, rot), KsKey::gen_layout(ring, &sk, t_key, &tgt, KeyShape::R, layout.clone(), seeds, label.as_bytes()))
            })
            .collect();
        Self { sk, t_key, layout, relin, autos }
    }

    pub fn bytes(&self, ring: &C127Ring) -> usize {
        self.relin.bytes(ring) + self.autos.values().map(|k| k.bytes(ring)).sum::<usize>()
    }
}

impl C127Ring {
    /// `n gamma_W`: `|x y|_inf <= n gamma_W |x|_inf |y|_inf` in the basis `X^x eta_w`.
    pub fn mul_factor(&self) -> f64 {
        self.n as f64 * self.gamma_w as f64
    }

    /// Worst-case `|delta_0 + delta_1 s|_inf` of a rounding with `|delta_i|_inf <= t c / 2`, for `|s|_inf <= 1`.
    fn round_bound(&self, t: u64, c: f64) -> f64 {
        (t as f64 * c / 2.0 * (1.0 + self.mul_factor())).log2()
    }

    /// `log2` of the worst-case noise one key switch with `key` adds at level `lvl` for plaintext modulus `t`:
    /// the digits times the key noise divided by `P`, plus the `ModDown` rounding.
    pub fn ks_bound(&self, key: &KsKey, lvl: usize, t: u64, t_key: u64) -> f64 {
        let digits = self.ks_digit_log2(key, lvl, t_key);
        log2_add(digits, self.round_bound(t, 2.0 * key.rounding_factor()))
    }

    /// Log2 of the digit error alone, before modulus-down rounding.
    pub(crate) fn ks_digit_log2(&self, key: &KsKey, lvl: usize, t_key: u64) -> f64 {
        let lp: f64 = key.layout.specials.iter().map(|&j| (self.pr[j].p as f64).log2()).sum();
        let mut acc = f64::NEG_INFINITY;
        for (s, e) in key.layout.at(lvl) {
            let lgroup: f64 = (s..e).map(|j| (self.pr[j].p as f64).log2()).sum();
            let digit = lgroup + ((e - s) as f64 / 2.0).log2();
            acc = log2_add(acc, digit + (t_key as f64).log2() + self.mul_factor().log2() - lp);
        }
        acc
    }

    /// Plaintext coefficients (centered or canonical residues modulo `t`, layout `[w n + x]`) in the evaluation
    /// domain modulo each of the ring primes `primes`.
    pub fn encode_plain(&self, coeffs: &[u64], t: u64, primes: &[usize]) -> Vec<Vec<u64>> {
        assert_eq!(coeffs.len(), self.rlen());
        primes
            .iter()
            .map(|&j| {
                let pr = &self.pr[j];
                let mut v: Vec<u64> = coeffs.iter().map(|&c| pr.from_i128(center_mod(c, t))).collect();
                self.fwd_r(j, &mut v);
                v
            })
            .collect()
    }

    /// Encrypts the plaintext `coeffs` (residues modulo `t`, layout `[w n + x]`) at level `lvl` with scale 1,
    /// enforcing [`C127_SAMPLE_CAP`] and domain-separating `(t, batch_id)` into both `seed_a` and `seed_e`.
    pub fn try_level_encrypt(&self, sk: &SecretKey, coeffs: &[u64], t: u64, lvl: usize, seeds: &SeedSource) -> Result<LevelCt, SampleCapExceeded> {
        let rl = self.rlen();
        assert!(coeffs.len() == rl && lvl >= 1 && lvl <= self.l);
        sk.charge_samples(rl as u64)?;
        let batch = sk.next_batch();
        let (raw_a, mut raw_e) = (seeds.draw(b"c127level/seed_a"), seeds.draw(b"c127level/seed_e"));
        let mut ha = Ts::new(ds::SEED);
        ha.absorb(&raw_a).absorb(b"c127level/batch_a").absorb_u64(t).absorb_u64(batch);
        let seed_a = ha.digest();
        let mut he = Ts::new(ds::NOISE);
        he.absorb(&raw_e).absorb(b"c127level/batch_e").absorb_u64(t).absorb_u64(batch).absorb(&seed_a);
        let mut seed_e = he.digest();
        zeroize_slice(&mut raw_e, 0u8);
        let mut e = vec![0i64; rl];
        cbd1(&mut stream(ds::NOISE, &seed_e, b"c127level_e", &[t, batch]), &mut e);
        zeroize_slice(&mut seed_e, 0u8);
        let mut m: Vec<i128> = coeffs.iter().zip(&e).map(|(&c, &ev)| center_mod(c, t) + t as i128 * ev as i128).collect();
        zeroize_slice(&mut e, 0i64);
        let a = RVecCt::expand_a_level(self, &seed_a, 1, lvl);
        let b = (0..lvl)
            .map(|j| {
                let pr = &self.pr[j];
                let mut c: Vec<u64> = m.iter().map(|&v| pr.from_i128(v)).collect();
                self.fwd_r(j, &mut c);
                let out: Vec<u64> = c.iter().zip(&a[j]).zip(&sk.s_eval[j]).map(|((&cv, &av), &sv)| pr.sub(cv, pr.mul(av, sv))).collect();
                zeroize_slice(&mut c, 0u64);
                out
            })
            .collect();
        zeroize_slice(&mut m, 0i128);
        Ok(LevelCt { b, a, t, scale: 1, bound: (1.5 * t as f64).log2() })
    }

    /// Encrypts the plaintext `coeffs` (residues modulo `t`, layout `[w n + x]`) at level `lvl` with scale 1.
    pub fn level_encrypt(&self, sk: &SecretKey, coeffs: &[u64], t: u64, lvl: usize, seeds: &SeedSource) -> LevelCt {
        self.try_level_encrypt(sk, coeffs, t, lvl, seeds).expect("C127 SecretKey sample cap exceeded")
    }

    /// Exact decryption: the message `mu = scale^{-1} (b + a s) mod t` (canonical residues, layout `[w n + x]`)
    /// and `log2 max |b + a s|` over the coefficients, the integer reconstructed from all `level` residues by
    /// Garner's mixed-radix CRT and centered modulo `q_0 ... q_{level-1}`.
    pub fn level_decrypt(&self, sk: &SecretKey, ct: &LevelCt) -> (Vec<u64>, f64) {
        let (lvl, rl, t) = (ct.level(), self.rlen(), ct.t);
        let res: Vec<Vec<u64>> = (0..lvl)
            .map(|j| {
                let pr = &self.pr[j];
                let mut m: Vec<u64> = (0..rl).map(|i| pr.add(ct.b[j][i], pr.mul(ct.a[j][i], sk.s_eval[j][i]))).collect();
                self.inv_r(j, &mut m);
                m.iter().map(|&v| pr.ctx().from_mont(v)).collect()
            })
            .collect();
        let q: Vec<u64> = self.pr[..lvl].iter().map(|p| p.p).collect();
        // `prefix[j][i] = q_0 ... q_{i-1} mod q_j` and `mod t`.
        let prefix = |m: u64| -> Vec<u64> {
            let mut v = vec![1u64 % m; lvl + 1];
            for i in 0..lvl {
                v[i + 1] = mulmod(v[i], q[i] % m, m);
            }
            v
        };
        let pre_q: Vec<Vec<u64>> = q.iter().map(|&m| prefix(m)).collect();
        let pre_t = prefix(t);
        let inv_pre: Vec<u64> = (0..lvl).map(|j| invmod(pre_q[j][j], q[j])).collect();
        let garner = |r: &dyn Fn(usize) -> u64| -> Vec<u64> {
            let mut v = vec![0u64; lvl];
            for j in 0..lvl {
                let mut acc = 0u64;
                for i in 0..j {
                    acc = (acc + mulmod(v[i] % q[j], pre_q[j][i], q[j])) % q[j];
                }
                v[j] = mulmod((r(j) + q[j] - acc) % q[j], inv_pre[j], q[j]);
            }
            v
        };
        // `(Q - 1) / 2 = -2^{-1} mod q_j`.
        let half = garner(&|j| q[j] - invmod(2, q[j]));
        let magnitude = |v: &[u64]| -> f64 {
            match (0..lvl).rev().find(|&i| v[i] != 0) {
                None => f64::NEG_INFINITY,
                Some(top) => {
                    let lower = if top > 0 { v[top - 1] as f64 / q[top - 1] as f64 } else { 0.0 };
                    (v[top] as f64 + lower).log2() + q[..top].iter().map(|&x| (x as f64).log2()).sum::<f64>()
                }
            }
        };
        let sinv = inv_mod_any(ct.scale % t, t);
        let out = par_map_index(rl, |i| {
            let v = garner(&|j| res[j][i]);
            let above = (0..lvl).rev().find(|&k| v[k] != half[k]).is_some_and(|k| v[k] > half[k]);
            let (xt, mag) = if above {
                let neg = garner(&|j| (q[j] - res[j][i]) % q[j]);
                let nt = (0..lvl).fold(0u64, |acc, k| (acc + mulmod(neg[k] % t, pre_t[k], t)) % t);
                ((t - nt) % t, magnitude(&neg))
            } else {
                ((0..lvl).fold(0u64, |acc, k| (acc + mulmod(v[k] % t, pre_t[k], t)) % t), magnitude(&v))
            };
            (mulmod(xt, sinv, t), mag)
        });
        let mx = out.iter().map(|o| o.1).fold(f64::NEG_INFINITY, f64::max);
        (out.into_iter().map(|o| o.0).collect(), mx)
    }

    fn level_check(&self, ct: &LevelCt) {
        assert!(ct.bound < self.log2_q(ct.level()) - 1.0, "noise bound 2^{:.1} exceeds Q / 2 at level {}", ct.bound, ct.level());
    }

    /// `x += y` (same level, plaintext modulus and scale).
    pub fn level_add(&self, x: &mut LevelCt, y: &LevelCt) {
        assert!(x.level() == y.level() && x.t == y.t && x.scale == y.scale, "operands differ in level, modulus or scale");
        let mut d = [std::mem::take(&mut x.b), std::mem::take(&mut x.a)];
        add_parts(self, &mut d, &[y.b.clone(), y.a.clone()]);
        [x.b, x.a] = d;
        x.bound = log2_add(x.bound, y.bound);
    }

    /// `mu -> c mu` for a constant `c` modulo `t` (applied to the ciphertext as its centered representative).
    pub fn level_mul_const(&self, x: &mut LevelCt, c: u64) {
        let cc = center_mod(c, x.t);
        for (j, (bj, aj)) in x.b.iter_mut().zip(x.a.iter_mut()).enumerate() {
            let pr = &self.pr[j];
            let k = pr.from_i128(cc);
            for v in bj.iter_mut().chain(aj.iter_mut()) {
                *v = pr.mul(*v, k);
            }
        }
        x.bound += (cc.unsigned_abs().max(1) as f64).log2();
    }

    /// `mu -> mu + c` for a constant `c` modulo `t` (the constant ring element `c`).
    pub fn level_add_const(&self, x: &mut LevelCt, c: u64) {
        let v = center_mod(mulmod(c % x.t, x.scale % x.t, x.t), x.t);
        for (j, bj) in x.b.iter_mut().enumerate() {
            let pr = &self.pr[j];
            let k = pr.from_i128(v);
            for e in bj.iter_mut() {
                *e = pr.add(*e, k);
            }
        }
        x.bound = log2_add(x.bound, (v.unsigned_abs().max(1) as f64).log2());
    }

    /// `mu -> pt mu` for a plaintext given by its coefficients (residues modulo `t`).
    pub fn level_mul_plain(&self, x: &mut LevelCt, coeffs: &[u64]) {
        let pt = self.encode_plain(coeffs, x.t, &(0..x.level()).collect::<Vec<_>>());
        for (j, (bj, aj)) in x.b.iter_mut().zip(x.a.iter_mut()).enumerate() {
            let pr = &self.pr[j];
            for ((bv, av), &pv) in bj.iter_mut().zip(aj.iter_mut()).zip(&pt[j]) {
                *bv = pr.mul(*bv, pv);
                *av = pr.mul(*av, pv);
            }
        }
        x.bound += plain_log2_inf(coeffs, x.t) + self.mul_factor().log2();
    }

    /// BGV modulus switch dropping the last data prime `q`: `c' = (c - delta) / q`, `delta = t [c t^{-1}]_q`
    /// (the same `ModDown` as key switching, with `q` as `P`). The plaintext becomes `q^{-1} mu`, recorded in
    /// `scale`.
    pub fn level_mod_switch(&self, x: &mut LevelCt) {
        let lvl = x.level();
        assert!(lvl >= 2, "no prime left to drop");
        let q = self.pr[lvl - 1].p;
        let sh = Shape::RVec(1);
        x.b = self.mod_down(std::mem::take(&mut x.b), sh, x.t, &[lvl - 1]);
        x.a = self.mod_down(std::mem::take(&mut x.a), sh, x.t, &[lvl - 1]);
        x.scale = mulmod(x.scale % x.t, inv_mod_any(q % x.t, x.t), x.t);
        x.bound = log2_add(x.bound - (q as f64).log2(), self.round_bound(x.t, 1.0));
    }

    /// Drops primes while that lowers the bound by more than one bit, stopping at `min_level`.
    pub fn level_reduce(&self, x: &mut LevelCt, min_level: usize) {
        while x.level() > min_level.max(1) {
            let q = (self.pr[x.level() - 1].p as f64).log2();
            if log2_add(x.bound - q, self.round_bound(x.t, 1.0)) > x.bound - 1.0 {
                break;
            }
            self.level_mod_switch(x);
        }
    }

    /// Switches `x` down to level `lvl`.
    pub fn level_to(&self, x: &mut LevelCt, lvl: usize) {
        assert!(x.level() >= lvl, "cannot raise a level");
        while x.level() > lvl {
            self.level_mod_switch(x);
        }
    }

    /// `(b + v_0, v_1)` with `v_0 + v_1 s = c s' + noise`, `key` switching `s'` to `s`.
    fn level_switch_part(&self, c: &[Vec<u64>], key: &KsKey, t: u64) -> QpPair {
        let sh = Shape::RVec(1);
        let lvl = c.len();
        let digits = self.mod_up(c, sh, &key.layout);
        let mut u = self.zero_qp(sh, lvl, key.layout.specials.len());
        self.ks_acc_rkey(&digits, sh, (1, 0), |_| Some(key), &mut u);
        let [u0, u1] = u;
        [self.mod_down(u0, sh, t, &key.layout.specials), self.mod_down(u1, sh, t, &key.layout.specials)]
    }

    /// Key switch of the whole ciphertext with `key` (from the key's source secret to its target secret).
    pub fn level_key_switch(&self, x: &LevelCt, key: &KsKey, t_key: u64) -> LevelCt {
        assert_eq!(t_key % x.t, 0, "key noise must be a multiple of the plaintext modulus");
        let v = self.level_switch_part(&x.a, key, x.t);
        let mut d = [x.b.clone(), vec![vec![0u64; self.rlen()]; x.level()]];
        add_parts(self, &mut d, &v);
        let [b, a] = d;
        LevelCt { b, a, t: x.t, scale: x.scale, bound: log2_add(x.bound, self.ks_bound(key, x.level(), x.t, t_key)) }
    }

    /// `x y` with relinearization by the `s^2` key; operands are first brought to a common level.
    pub fn level_mul(&self, x: &LevelCt, y: &LevelCt, keys: &LevelKeys) -> LevelCt {
        assert_eq!(x.t, y.t);
        let (mut x, mut y) = (x.clone(), y.clone());
        let lvl = x.level().min(y.level());
        self.level_to(&mut x, lvl);
        self.level_to(&mut y, lvl);
        let rl = self.rlen();
        let mut d0 = vec![vec![0u64; rl]; lvl];
        let mut d1 = vec![vec![0u64; rl]; lvl];
        let mut d2 = vec![vec![0u64; rl]; lvl];
        for j in 0..lvl {
            let pr = &self.pr[j];
            for i in 0..rl {
                let (b1, a1, b2, a2) = (x.b[j][i], x.a[j][i], y.b[j][i], y.a[j][i]);
                d0[j][i] = pr.mul(b1, b2);
                d1[j][i] = pr.add(pr.mul(b1, a2), pr.mul(a1, b2));
                d2[j][i] = pr.mul(a1, a2);
            }
        }
        assert_eq!(keys.t_key % x.t, 0);
        let v = self.level_switch_part(&d2, &keys.relin, x.t);
        let mut d = [d0, d1];
        add_parts(self, &mut d, &v);
        let [b, a] = d;
        let prod = x.bound + y.bound + self.mul_factor().log2();
        let out = LevelCt {
            b,
            a,
            t: x.t,
            scale: mulmod(x.scale % x.t, y.scale % x.t, x.t),
            bound: log2_add(prod, self.ks_bound(&keys.relin, lvl, x.t, keys.t_key)),
        };
        self.level_check(&out);
        out
    }

    /// The automorphism `(X -> X^h, W -> sigma^rot(W))` of the message, switched back to `s`.
    pub fn level_auto(&self, x: &LevelCt, (h, rot): (usize, usize), keys: &LevelKeys) -> LevelCt {
        if (h % (2 * self.n), rot % DEG_W) == (1, 0) {
            return x.clone();
        }
        let key = keys.autos.get(&(h, rot)).unwrap_or_else(|| panic!("no key for the automorphism ({h}, {rot})"));
        let perm = |v: &[Vec<u64>]| -> Vec<Vec<u64>> { v.iter().enumerate().map(|(j, e)| self.automorphism_eval(j, e, h, rot)).collect() };
        let y = LevelCt { b: perm(&x.b), a: perm(&x.a), t: x.t, scale: x.scale, bound: x.bound };
        self.level_key_switch(&y, key, keys.t_key)
    }

    /// `sum_i pt_i tau_i(x)` for automorphisms `tau_i = (h_i, rot_i)` and plaintexts `pt_i` (coefficients modulo
    /// `t`), hoisted: one `ModUp` of `a`, one key inner product per non-identity term, each multiplied by its
    /// plaintext over `Q P`, and one `ModDown` for the sum, so every term's key-switch noise is scaled by its
    /// plaintext before a single rounding.
    pub fn level_linear(&self, x: &LevelCt, terms: &[((usize, usize), Vec<u64>)], keys: &LevelKeys) -> LevelCt {
        let (lvl, sh, rl, t) = (x.level(), Shape::RVec(1), self.rlen(), x.t);
        assert_eq!(keys.t_key % t, 0);
        let lay = &keys.layout;
        let qp = lay.qp(lvl);
        let k = lay.specials.len();
        let ident = |a: (usize, usize)| (a.0 % (2 * self.n), a.1 % DEG_W) == (1, 0);
        let digits = terms.iter().any(|(a, _)| !ident(*a)).then(|| self.mod_up(&x.a, sh, lay));
        let mut u = self.zero_qp(sh, lvl, k);
        let mut bound = f64::NEG_INFINITY;
        let lp: Vec<u64> = qp.iter().map(|&j| lay.specials.iter().fold(1u64, |acc, &s| mulmod(acc, self.pr[s].p % self.pr[j].p, self.pr[j].p))).collect();
        for ((h, rot), coeffs) in terms {
            let (h, rot) = (*h, *rot);
            let pt = self.encode_plain(coeffs, t, &qp);
            let ptb = plain_log2_inf(coeffs, t) + self.mul_factor().log2();
            // b part: pt tau(b) P over the data primes; a part for the identity: pt a P.
            for j in 0..lvl {
                let pr = &self.pr[j];
                let pm = pr.ctx().to_mont(lp[j]);
                let tb = self.automorphism_eval(j, &x.b[j], h, rot);
                for (o, (&bv, &pv)) in u[0][j].iter_mut().zip(tb.iter().zip(&pt[j])) {
                    *o = pr.add(*o, pr.mul(pr.mul(bv, pv), pm));
                }
                if ident((h, rot)) {
                    for (o, (&av, &pv)) in u[1][j].iter_mut().zip(x.a[j].iter().zip(&pt[j])) {
                        *o = pr.add(*o, pr.mul(pr.mul(av, pv), pm));
                    }
                }
            }
            if ident((h, rot)) {
                bound = log2_add(bound, ptb + x.bound);
                continue;
            }
            let key = keys.autos.get(&(h, rot)).unwrap_or_else(|| panic!("no key for the automorphism ({h}, {rot})"));
            let mut tmp = self.zero_qp(sh, lvl, k);
            self.ks_acc_rkey(digits.as_ref().unwrap(), sh, (h, rot), |_| Some(key), &mut tmp);
            for (uc, tc) in u.iter_mut().zip(&tmp) {
                for (pos, &j) in qp.iter().enumerate() {
                    let pr = &self.pr[j];
                    for ((o, &tv), &pv) in uc[pos].iter_mut().zip(&tc[pos]).zip(&pt[pos]) {
                        *o = pr.add(*o, pr.mul(tv, pv));
                    }
                }
            }
            // Key noise before the shared rounding: the digit term of `ks_bound` without its own rounding.
            let lpk: f64 = key.layout.specials.iter().map(|&j| (self.pr[j].p as f64).log2()).sum();
            let mut dig = f64::NEG_INFINITY;
            for (s, e) in key.layout.at(lvl) {
                let lg: f64 = (s..e).map(|j| (self.pr[j].p as f64).log2()).sum::<f64>() + ((e - s) as f64 / 2.0).log2();
                dig = log2_add(dig, lg + (keys.t_key as f64).log2() + self.mul_factor().log2() - lpk);
            }
            bound = log2_add(bound, ptb + log2_add(x.bound, dig));
        }
        let [u0, u1] = u;
        let b = self.mod_down(u0, sh, t, &lay.specials);
        let a = self.mod_down(u1, sh, t, &lay.specials);
        let _ = rl;
        let out = LevelCt { b, a, t, scale: x.scale, bound: log2_add(bound, self.round_bound(t, k as f64)) };
        self.level_check(&out);
        out
    }
}

/// Centered representative of `c mod t` as an `i128`.
pub fn center_mod(c: u64, t: u64) -> i128 {
    let r = c % t;
    if r > t / 2 { r as i128 - t as i128 } else { r as i128 }
}

/// `log2` of the largest centered coefficient (at least 1).
pub fn plain_log2_inf(coeffs: &[u64], t: u64) -> f64 {
    (coeffs.iter().map(|&c| center_mod(c, t).unsigned_abs()).max().unwrap_or(1).max(1) as f64).log2()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn is_prime(n: u64) -> bool {
        if n < 2 {
            return false;
        }
        let mut d = n - 1;
        let mut s = 0;
        while d % 2 == 0 {
            d /= 2;
            s += 1;
        }
        [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].iter().all(|&a| {
            if a % n == 0 {
                return true;
            }
            let mut x = powmod(a, d, n);
            if x == 1 || x == n - 1 {
                return true;
            }
            for _ in 1..s {
                x = mulmod(x, x, n);
                if x == n - 1 {
                    return true;
                }
            }
            false
        })
    }

    #[test]
    fn parameter_primes_split_and_are_ntt_friendly() {
        for p in RNS_PRIMES {
            assert!(is_prime(p) && (p - 1) % (127 * 2048) == 0 && p < 1 << 55);
        }
        assert!(is_prime(Q_OUT) && (Q_OUT - 1) % (127 * 2048) == 0 && Q_OUT < 1 << 38 && out_bits() == 38);
        for t in T_PRIMES {
            assert!(is_prime(t) && (t - 1) % 127 == 0);
        }
        // Exactness of the INT8 LoRA at `K = 5120`, `r = 32`.
        assert!(2.0 * 5120.0 * 32.0 * 127f64.powi(3) < (T_PRIMES[0] as f64) * (T_PRIMES[1] as f64));
    }

    #[test]
    fn slot_product_matches_normal_basis_table_and_shift_is_galois() {
        let p = RNS_PRIMES[0];
        let (fwd, inv) = slot_matrices(p);
        let table = normal_basis_mul_table();
        let to_slots = |c: &[i64; DEG_W]| -> [u64; DEG_W] {
            std::array::from_fn(|l| (0..DEG_W).fold(0, |a, w| (a + mulmod(fwd[l][w], c[w].rem_euclid(p as i64) as u64, p)) % p))
        };
        let x: [i64; DEG_W] = std::array::from_fn(|i| (i as i64 * 7) % 5 - 2);
        let y: [i64; DEG_W] = std::array::from_fn(|i| (i as i64 * 3) % 7 - 3);
        let mut xy = [0i64; DEG_W];
        for a in 0..DEG_W {
            for b in 0..DEG_W {
                for k in 0..DEG_W {
                    xy[k] += x[a] * y[b] * table[a][b][k];
                }
            }
        }
        let (sx, sy, sxy) = (to_slots(&x), to_slots(&y), to_slots(&xy));
        for l in 0..DEG_W {
            assert_eq!(mulmod(sx[l], sy[l], p), sxy[l]);
        }
        // `1 = -sum eta` maps to all-ones slots; the inverse matrix inverts.
        assert!(to_slots(&[-1; DEG_W]).iter().all(|&v| v == 1));
        for (l, row) in fwd.iter().enumerate() {
            for (k, _) in row.iter().enumerate() {
                let s = (0..DEG_W).fold(0, |a, w| (a + mulmod(fwd[l][w], inv[w][k], p)) % p);
                assert_eq!(s, (l == k) as u64);
            }
        }
        // Cyclic shift of normal-basis coefficients == slot rotation.
        let xs: [i64; DEG_W] = std::array::from_fn(|w| x[(w + DEG_W - 1) % DEG_W]);
        let sxs = to_slots(&xs);
        for l in 0..DEG_W {
            assert_eq!(sxs[l], sx[(l + 1) % DEG_W]);
        }
        assert!(gamma_w() >= 100 && gamma_w() < 1000, "gamma_W = {}", gamma_w());
    }

    #[test]
    fn fast_ntt_is_bit_identical_to_reference() {
        for n in [8usize, 64, 512] {
            for &p in &RNS_PRIMES {
                let pr = PrimeRing::new(p, n);
                let mut s = 0x9E37u64 ^ p;
                let x: Vec<u64> = (0..n)
                    .map(|_| {
                        s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                        (s >> 9) % p
                    })
                    .collect();
                let (mut a, mut b) = (x.clone(), x.clone());
                pr.ntt.forward(&mut a);
                pr.fntt.forward(&mut b);
                assert_eq!(a, b);
                pr.ntt.inverse(&mut a);
                pr.fntt.inverse(&mut b);
                assert_eq!(a, b);
                assert_eq!(b, x);
            }
        }
    }

    #[test]
    fn r2_transforms_round_trip_and_multiply_negacyclically() {
        let ring = C127Ring::new(8);
        let (n, j) = (ring.n, 1);
        let pr = &ring.pr[j];
        let coef: Vec<i64> = (0..ring.r2len()).map(|i| (i as i64 * 37) % 11 - 5).collect();
        let mut buf: Vec<u64> = coef.iter().map(|&v| pr.from_i64(v)).collect();
        ring.fwd_r2(j, &mut buf);
        ring.inv_r2(j, &mut buf);
        assert_eq!(buf.iter().map(|&v| pr.centered(v)).collect::<Vec<_>>(), coef);
        // `X^(n-1) * X = -1` and `Z^(n-1) * Z = -1` with constant `W`-part `1 = -sum eta`.
        let mono = |xe: usize, ze: usize| -> Vec<u64> {
            let mut c = vec![0i64; ring.r2len()];
            for w in 0..DEG_W {
                c[(w * n + xe) * n + ze] = -1;
            }
            let mut b: Vec<u64> = c.iter().map(|&v| pr.from_i64(v)).collect();
            ring.fwd_r2(j, &mut b);
            b
        };
        let (a, b) = (mono(n - 1, 2), mono(1, n - 1));
        let mut prod: Vec<u64> = a.iter().zip(&b).map(|(&x, &y)| pr.mul(x, y)).collect();
        ring.inv_r2(j, &mut prod);
        let got: Vec<i64> = prod.iter().map(|&v| pr.centered(v)).collect();
        for w in 0..DEG_W {
            for xz in 0..n * n {
                // `X^n Z^(n+1) = Z`, and `W`-part `1 * 1 = 1 = -sum eta`.
                let want = if xz == 1 { -1 } else { 0 };
                assert_eq!(got[w * n * n + xz], want, "w={w} xz={xz}");
            }
        }
    }

    fn rnd_i8(seed: &mut u64, len: usize) -> Vec<i8> {
        (0..len)
            .map(|_| {
                *seed ^= *seed << 13;
                *seed ^= *seed >> 7;
                *seed ^= *seed << 17;
                ((*seed % 255) as i16 - 127) as i8
            })
            .collect()
    }


    fn lora_case(ring: &C127Ring) -> (LoraShape, Vec<i8>, Vec<i8>, Vec<i8>, Vec<i64>, Vec<i64>) {
        let sh = LoraShape::new(ring.n, 10, 50, 4, 70);
        let mut s = 0x1234_5678u64;
        let (x, a, b) = (rnd_i8(&mut s, sh.t_tok * sh.k_in), rnd_i8(&mut s, sh.k_in * sh.r), rnd_i8(&mut s, sh.r * sh.n_out));
        let xa: Vec<i64> = (0..sh.t_tok * sh.r)
            .map(|i| (0..sh.k_in).map(|k| x[(i / sh.r) * sh.k_in + k] as i64 * a[k * sh.r + i % sh.r] as i64).sum())
            .collect();
        let want: Vec<i64> = (0..sh.t_tok * sh.n_out)
            .map(|i| (0..sh.r).map(|j| xa[(i / sh.n_out) * sh.r + j] * b[j * sh.n_out + i % sh.n_out] as i64).sum())
            .collect();
        (sh, x, a, b, xa, want)
    }

    #[test]
    fn ntt_exponents_partition_r2_into_galois_orbits() {
        let ring = C127Ring::new(16);
        let (n, two_n) = (ring.n, 2 * ring.n);
        let b5 = GaloisKeys::split(n);
        let mut gs: Vec<usize> = (0..n).map(|o| orbit_params(n, b5, o).0).collect();
        for o in 0..n {
            let (g, bi, m, big, big_inv) = orbit_params(n, b5, o);
            let (a, kb) = (bi / b5, bi % b5);
            let b = if a == 0 { pow5(kb, two_n) } else { two_n - pow5(kb, two_n) };
            assert_eq!((big * b) % two_n, g, "g = G b");
            assert_eq!((big * big_inv) % two_n, 1);
            assert!(bi < 2 * b5 && m < n / (2 * b5));
        }
        gs.sort();
        assert_eq!(gs, (1..two_n).step_by(2).collect::<Vec<_>>(), "orbits are indexed by all of (Z/2n)^*");
        for j in 0..=ring.l {
            let mut seen = vec![false; n * n];
            for &g in &gs {
                for x in 0..n {
                    let z = ring.galois_index(j, g, x);
                    assert!(!seen[x * n + z]);
                    seen[x * n + z] = true;
                }
            }
            assert!(seen.iter().all(|&v| v), "the n orbits partition the n x n evaluation points");
        }
    }

    #[test]
    fn galois_index_is_the_ring_automorphism() {
        let ring = C127Ring::new(16);
        let (n, two_n, rl) = (ring.n, 2 * ring.n, ring.rlen());
        let f: Vec<i64> = (0..rl).map(|i| (i as i64 * 29) % 13 - 6).collect();
        for h in [3usize, 5, 25, two_n - 1, two_n - 5] {
            // Coefficient domain: `X^x -> X^(h x mod 2n)`, a sign flip past `n`.
            let mut g = vec![0i64; rl];
            for w in 0..DEG_W {
                for x in 0..n {
                    let e = (h * x) % two_n;
                    let (pos, sign) = if e < n { (e, 1) } else { (e - n, -1) };
                    g[w * n + pos] += sign * f[w * n + x];
                }
            }
            for j in 0..=ring.l {
                let pr = &ring.pr[j];
                let (mut fe, mut ge): (Vec<u64>, Vec<u64>) =
                    (f.iter().map(|&v| pr.from_i64(v)).collect(), g.iter().map(|&v| pr.from_i64(v)).collect());
                ring.fwd_r(j, &mut fe);
                ring.fwd_r(j, &mut ge);
                for i in 0..rl {
                    assert_eq!(ge[i], fe[(i / n) * n + ring.galois_index(j, h, i % n)], "h={h} j={j}");
                }
            }
        }
    }

    #[test]
    fn ct_x_ct_lora_is_exact_in_both_relin_modes() {
        let ring = C127Ring::new(16);
        let n = ring.n;
        let seeds = SeedSource::FixedForBenchmark(b"c127-ctct-test");
        let (sh, x, a, b, xa, want) = lora_case(&ring);
        let mut relin_plain: Vec<Vec<i64>> = Vec::new();
        for mode in [RelinMode::HybridR2, RelinMode::GaloisBsgs] {
            let mut per_t = Vec::new();
            for (ti, &t) in T_PRIMES.iter().enumerate() {
                let fhe = C127CtCt::keygen(&ring, t, mode, &seeds);
                let ct_x = fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds);
                let ct_a = fhe.encrypt(&fhe.encode_a(&a, &sh), sh.k1, &seeds);
                let ct_b = fhe.encrypt(&fhe.encode_b(&b, &sh), sh.r, &seeds);
                assert_eq!(RVecCt::expand_a(&ring, ct_x.seed_a.as_ref().unwrap(), sh.k1), ct_x.a);
                let (dx, _) = fhe.decrypt_rvec(&ct_x);
                let tt = t as i64;
                assert!(dx.iter().zip(fhe.encode_x(&x, &sh)).all(|(&g, w)| (g - w).rem_euclid(tt) == 0));
                let bound = fhe.check_noise(&sh);

                // Stage 1: slot `l` of the tensor holds the partial product over inner block `l`.
                let tc = fhe.tensor(&ct_x, &ct_a);
                let (p1, noise1) = fhe.decrypt_r2(&[&tc.c[0], &tc.c[1], &tc.c[2], &tc.c[3]]);
                assert!(noise1 <= bound.stage1);
                for l in 0..DEG_W {
                    for tok in 0..sh.t_tok {
                        for j in 0..sh.r {
                            let w: i64 = (0..sh.k1)
                                .map(|kk| l * sh.k1 + kk)
                                .filter(|&k| k < sh.k_in)
                                .map(|k| x[tok * sh.k_in + k] as i64 * a[k * sh.r + j] as i64)
                                .sum();
                            assert_eq!((p1[(l * n + tok) * n + j] - w).rem_euclid(tt), 0);
                        }
                    }
                }
                // Falsifier: dropping `c_3` (the `a_u ⊛ a_v` trace) breaks decryption.
                let zero = vec![vec![0u64; ring.r2len()]; ring.l];
                let (bad, _) = fhe.decrypt_r2(&[&tc.c[0], &tc.c[1], &tc.c[2], &zero]);
                assert_ne!(bad, p1);

                let rl = fhe.relinearize(tc);
                let (p2, _) = fhe.decrypt_r2(&[&rl.d[0], &rl.d[1]]);
                assert_eq!(p2, p1, "relinearization changed the plaintext");
                // Rank-`r` relinearization is the full one followed by extraction, bit for bit.
                let left = fhe.relinearize_extract(fhe.tensor(&ct_x, &ct_a), sh.r);
                let left_ref = fhe.extract_left(&rl, sh.r);
                assert!(left.b == left_ref.b && left.a == left_ref.a, "relinearize_extract != extract_left(relinearize)");
                // The rank-`r` tensor (b_v as `Z`-coefficients) gives the same ciphertexts, bit for bit.
                let tr = fhe.tensor_rank(&ct_x, &ct_a, sh.r);
                let tc_full = fhe.tensor(&ct_x, &ct_a);
                for (h, c) in tr.c01.iter().enumerate() {
                    let want: Vec<Vec<u64>> = (0..ring.l).map(|j| ring.extract_cols(j, &tc_full.c[h][j], sh.r)).collect();
                    assert_eq!(c, &want, "c_{h} columns");
                }
                assert!(tr.c23[0] == tc_full.c[2] && tr.c23[1] == tc_full.c[3]);
                drop(tc_full);
                let left_rank = fhe.relinearize_extract_rank(tr);
                assert!(left_rank.b == left.b && left_rank.a == left.a, "relinearize_extract_rank != relinearize_extract");
                let (pl, noise_rl) = fhe.decrypt_rvec(&left);
                assert!(noise_rl <= bound.relin, "relin 2^{noise_rl:.1} above 2^{:.1}", bound.relin);
                if ti == 0 {
                    match mode {
                        RelinMode::HybridR2 => relin_plain.push(pl.clone()),
                        RelinMode::GaloisBsgs => assert_eq!(pl, relin_plain[0], "orbit untwist != hybrid key"),
                    }
                }
                // The trace on `r` `R`-ciphertexts is the `R2` trace followed by extraction, bit for bit.
                let tr_r = fhe.trace_w_rvec(&left);
                let tr_ref = fhe.extract_left(&fhe.trace_w(&rl), sh.r);
                assert!(tr_r.b == tr_ref.b && tr_r.a == tr_ref.a, "trace_w_rvec != extract_left(trace_w)");
                drop((rl, tr_ref, left_ref));
                let (p3, noise_tr) = fhe.decrypt_rvec(&tr_r);
                assert!(noise_tr <= bound.trace);
                let rln = ring.rlen();
                for zz in 0..sh.r {
                    for l in 0..DEG_W {
                        for tok in 0..sh.t_tok {
                            let got = p3[zz * rln + l * n + tok];
                            assert_eq!((got - xa[tok * sh.r + zz]).rem_euclid(tt), 0, "trace slot {l}");
                        }
                    }
                }
                let tc2 = fhe.tensor(&tr_r, &ct_b);
                let (_, noise2) = fhe.decrypt_r2(&[&tc2.c[0], &tc2.c[1], &tc2.c[2], &tc2.c[3]]);
                assert!(noise2 <= bound.stage2);
                let out = fhe.lora_forward(&ct_x, &ct_a, &ct_b, &sh);
                let wire = out.to_wire();
                assert_eq!(wire.len(), out.wire_bytes());
                assert_eq!(wire.len(), 2 * (ring.r2len() * 38).div_ceil(8), "two 38-bit components");
                assert_eq!(OutCt::from_wire(&wire, ring.r2len()).as_ref(), Ok(&out));
                let (slots, noise) = fhe.decrypt_out(&out);
                assert!(noise <= bound.out, "measured 2^{noise:.1} above worst-case 2^{:.1}", bound.out);
                per_t.push(fhe.decode_out(&slots, &sh));
                let want_t: Vec<i64> = want.iter().map(|v| v.rem_euclid(tt)).collect();
                assert_eq!(per_t[per_t.len() - 1].iter().map(|v| v.rem_euclid(tt)).collect::<Vec<_>>(), want_t);

                // Falsifier: the switch to `q_out` without the `t`-multiple correction (plain rounding of
                // `q_out c / q_0`) adds rounding that is not a multiple of `t` and breaks the plaintext.
                let tc2 = fhe.tensor(&fhe.trace_w_rvec(&fhe.relinearize_extract(fhe.tensor(&ct_x, &ct_a), sh.r)), &ct_b);
                let mut u = fhe.relin_accumulate(&tc2.c[2], &tc2.c[3]);
                let [c0, c1, _, _] = tc2.c;
                for (uc, cc) in u.iter_mut().zip([c0, c1]) {
                    for j in 0..ring.l {
                        let pr = &ring.pr[j];
                        let pm = pr.ctx().to_mont(ring.pr[ring.sp()].p % pr.p);
                        ring.par_zip2(&mut uc[j], &cc[j], |d, s| *d = pr.add(*d, pr.mul(s, pm)));
                    }
                }
                let [u0, u1] = u;
                let q0c = [fhe.mod_down_to_q0(u0), fhe.mod_down_to_q0(u1)];
                assert_eq!(q0c.clone().map(|c| fhe.switch_q0_to_out(&c)), out.d, "relin_switch_out is the two-step switch");
                let naive = OutCt {
                    d: q0c.map(|c| {
                        c.iter()
                            .map(|&v| {
                                let x = ring.pr[0].centered(v) as i128 * Q_OUT as i128;
                                let r = (x + (RNS_PRIMES[0] / 2) as i128).div_euclid(RNS_PRIMES[0] as i128);
                                r.rem_euclid(Q_OUT as i128) as u64
                            })
                            .collect()
                    }),
                };
                let (nv, _) = fhe.decrypt_out(&naive);
                assert_ne!(fhe.decode_out(&nv, &sh), per_t[per_t.len() - 1], "plain rounding kept the plaintext");

                // Falsifier: a different secret key decrypts to garbage.
                let other = C127CtCt::keygen(&ring, t, mode, &SeedSource::FixedForBenchmark(b"other-key"));
                let (wrong, _) = other.decrypt_out(&out);
                assert_ne!(other.decode_out(&wrong, &sh), per_t[per_t.len() - 1]);
                // Falsifier: `d_0` and `d_1` are live: one changed coefficient changes the message.
                for comp in 0..2 {
                    let mut tampered = out.clone();
                    tampered.d[comp][7] = (tampered.d[comp][7] + (1 << 30)) % Q_OUT;
                    let (tw, _) = fhe.decrypt_out(&tampered);
                    assert_ne!(fhe.decode_out(&tw, &sh), per_t[per_t.len() - 1], "component {comp}");
                }
                // Falsifier: the wire decoder rejects a non-canonical coefficient, a truncation and padding bits.
                let mut bad = wire.clone();
                bad[..5].fill(0xff);
                assert!(OutCt::from_wire(&bad, ring.r2len()).is_err());
                assert!(OutCt::from_wire(&wire[1..], ring.r2len()).is_err());
                // Three coefficients leave 6 padding bits per component.
                let small = OutCt { d: [vec![1, Q_OUT - 1, 12345], vec![Q_OUT - 2, 0, 7]] };
                let sw = small.to_wire();
                assert_eq!(OutCt::from_wire(&sw, 3).as_ref(), Ok(&small));
                let mut pad = sw.clone();
                pad[sw.len() / 2 - 1] |= 0x80;
                assert!(OutCt::from_wire(&pad, 3).is_err());
            }
            assert_eq!(crt_t(&per_t[0], &per_t[1]), want, "{mode:?}: CRT of the two plaintext moduli must equal X A B");
        }
    }

    #[test]
    fn orbit_untwist_rejects_wrong_keys_and_noise_not_divisible_by_n() {
        let ring = C127Ring::new(16);
        let seeds = SeedSource::FixedForBenchmark(b"c127-orbit-falsifier");
        let (sh, x, a, _, xa, _) = lora_case(&ring);
        let t = T_PRIMES[0];
        let mut fhe = C127CtCt::keygen(&ring, t, RelinMode::GaloisBsgs, &seeds);
        let ct_x = fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds);
        let ct_a = fhe.encrypt(&fhe.encode_a(&a, &sh), sh.k1, &seeds);
        let summed = |fhe: &C127CtCt| -> Vec<i64> {
            let (p, _) = fhe.decrypt_rvec(&fhe.trace_w_rvec(&fhe.relinearize_extract(fhe.tensor(&ct_x, &ct_a), sh.r)));
            p
        };
        let good = summed(&fhe);
        let (n, rln, tt) = (ring.n, ring.rlen(), t as i64);
        let matches = |p: &[i64]| {
            (0..sh.r).all(|zz| (0..sh.t_tok).all(|tok| (p[zz * rln + tok] - xa[tok * sh.r + zz]).rem_euclid(tt) == 0))
        };
        assert!(matches(&good));
        // Falsifier: one coefficient of a baby key, then of a giant key.
        let g = fhe.keys.galois.as_mut().unwrap();
        g.baby[1].b[0][0][3] = ring.pr[0].add(g.baby[1].b[0][0][3], ring.pr[0].ctx().to_mont(1 << 20));
        assert!(!matches(&summed(&fhe)), "tampered baby key went unnoticed");
        let fresh = C127CtCt::keygen(&ring, t, RelinMode::GaloisBsgs, &seeds);
        fhe.keys.galois = fresh.keys.galois;
        assert!(matches(&summed(&fhe)));
        let g = fhe.keys.galois.as_mut().unwrap();
        assert!(!g.giant.is_empty());
        g.giant[0].b[1][2][5] = ring.pr[2].add(g.giant[0].b[1][2][5], ring.pr[2].ctx().to_mont(1 << 40));
        assert!(!matches(&summed(&fhe)), "tampered giant key went unnoticed");
        // Falsifier: orbit keys whose noise is a multiple of `t` but not of `t n`. Reassembling `R2` divides the
        // orbit noise by `n` modulo `Q`, which destroys the plaintext.
        let two_n = 2 * n;
        let gk = fhe.keys.galois.as_mut().unwrap();
        let b5 = gk.b5;
        let sk = &fhe.keys.sk;
        gk.baby = (0..2 * b5)
            .map(|bi| {
                let (a, kb) = (bi / b5, bi % b5);
                let h = if a == 0 { pow5(kb, two_n) } else { two_n - pow5(kb, two_n) };
                KsKey::gen(&ring, sk, t, &sk.galois(&ring, h), KeyShape::R, &seeds, format!("baby{a}_{kb}").as_bytes())
            })
            .collect();
        gk.giant = (1..n / (2 * b5))
            .map(|m| KsKey::gen(&ring, sk, t, &sk.galois(&ring, pow5(b5 * m, two_n)), KeyShape::R, &seeds, format!("giant{m}").as_bytes()))
            .collect();
        assert!(!matches(&summed(&fhe)), "orbit noise must be a multiple of t n");
    }

    /// The slot transform as one strip per output plane (the layout before the in-place point-block version).
    fn slot_apply_by_plane(pr: &PrimeRing, mat: &[[u64; DEG_W]; DEG_W], buf: &mut Vec<u64>, plane: usize) {
        let src = &*buf;
        let chunk = plane.min(4096);
        let nb = plane / chunk;
        let mut out = vec![0u64; buf.len()];
        par_chunks_mut(&mut out, chunk, |idx, dst| {
            let (l, p0) = (idx / nb, (idx % nb) * chunk);
            for (k, d) in dst.iter_mut().enumerate() {
                let acc: u128 = (0..DEG_W).map(|w| mat[l][w] as u128 * src[w * plane + p0 + k] as u128).sum();
                *d = pr.ctx().redc(acc);
            }
        });
        *buf = out;
    }

    /// The `R2`-key inner product one `(digit, prime, component)` pass at a time, with one reduction per term
    /// (the layout before the fused version).
    fn ks_acc_r2key_by_digit(fhe: &C127CtCt, digits: &[Vec<Vec<u64>>], key: &KsKey, u: &mut QpPair) {
        let ring = fhe.ring;
        let n = ring.n;
        let rows_per = (4096 / n).max(1);
        for (i, di) in digits.iter().enumerate() {
            for (j, d) in di.iter().enumerate() {
                let pr = &ring.pr[j];
                let kb = &key.b[i][j];
                let [u0, u1] = u;
                par_chunks_mut(&mut u0[j], n * rows_per, |cidx, dst| {
                    let off = cidx * n * rows_per;
                    for (k, o) in dst.iter_mut().enumerate() {
                        *o = pr.add(*o, pr.mul(d[off + k], kb[off + k]));
                    }
                });
                par_chunks_mut(&mut u1[j], n * rows_per, |cidx, dst| {
                    let mut a = vec![0u64; dst.len()];
                    key.a_rows(ring, i, j, cidx * rows_per, &mut a);
                    let off = cidx * n * rows_per;
                    for (k, o) in dst.iter_mut().enumerate() {
                        *o = pr.add(*o, pr.mul(d[off + k], a[k]));
                    }
                });
            }
        }
    }

    #[test]
    fn fused_r2_key_inner_product_matches_per_digit() {
        let ring = C127Ring::new(32);
        let seeds = SeedSource::FixedForBenchmark(b"c127-ip");
        let fhe = C127CtCt::keygen(&ring, T_PRIMES[0], RelinMode::HybridR2, &seeds);
        let (sh, x, a, _, _, _) = lora_case(&ring);
        let tc = fhe.tensor(&fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds), &fhe.encrypt(&fhe.encode_a(&a, &sh), sh.k1, &seeds));
        let digits = fhe.mod_up(&tc.c[3], Shape::R2);
        let (mut got, mut want) = (fhe.zero_qp(Shape::R2), fhe.zero_qp(Shape::R2));
        for key in [&fhe.keys.k_xz, fhe.keys.k_z.as_ref().unwrap()] {
            fhe.ks_acc_r2key(&digits, key, &mut got);
            ks_acc_r2key_by_digit(&fhe, &digits, key, &mut want);
            assert!(got == want);
        }
    }

    /// The slot transform on one `R` element as 18 lazy `u128` MACs per output over a point block (the
    /// kernel before [`SlotConv`]), for timing.
    fn slot_block_by_matrix(pr: &PrimeRing, mat: &[[u64; DEG_W]; DEG_W], blk: &mut [u64], plane: usize) {
        for p0 in (0..plane).step_by(SLOT_BLOCK) {
            let len = SLOT_BLOCK.min(plane - p0);
            let tmp: [[u64; SLOT_BLOCK]; DEG_W] = std::array::from_fn(|w| {
                let mut t = [0u64; SLOT_BLOCK];
                t[..len].copy_from_slice(&blk[w * plane + p0..w * plane + p0 + len]);
                t
            });
            for (l, row) in mat.iter().enumerate() {
                let mut acc = [0u128; SLOT_BLOCK];
                for (&mw, tw) in row.iter().zip(&tmp) {
                    for (a, &x) in acc[..len].iter_mut().zip(&tw[..len]) {
                        *a += mw as u128 * x as u128;
                    }
                }
                for (d, &a) in blk[l * plane + p0..l * plane + p0 + len].iter_mut().zip(&acc[..len]) {
                    *d = pr.ctx().redc(a);
                }
            }
        }
    }

    #[test]
    fn slot_transform_matches_the_matrix_product() {
        let ring = C127Ring::new(64);
        let n = ring.n;
        for (j, pr) in ring.pr.iter().enumerate() {
            let mut st = stream(ds::KEYGEN, &[7u8; 32], b"slot-test", &[j as u64]);
            let mut v = vec![0u64; ring.r2len()];
            ring.uniform(&mut st, j, &mut v);
            for (inverse, mat) in [(false, &pr.fwd), (true, &pr.inv)] {
                let (mut got, mut want) = (v.clone(), v.clone());
                pr.slot_apply(inverse, &mut got, n * n);
                slot_apply_by_plane(pr, mat, &mut want, n * n);
                assert_eq!(got, want, "prime {j}");
                let mut blk = v[..ring.rlen()].to_vec();
                pr.slot_apply_block(inverse, &mut blk, n);
                let mut wb = v[..ring.rlen()].to_vec();
                slot_apply_by_plane(pr, mat, &mut wb, n);
                assert_eq!(blk, wb, "prime {j} (R)");
            }
        }
    }

    /// Phase timings of one `HybridR2` relinearization at `n = C127_PROF_N` (default `256`). Run with
    /// `cargo test --release --lib profile_relin_phases -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn profile_relin_phases() {
        use std::time::Instant;
        let n: usize = std::env::var("C127_PROF_N").ok().and_then(|v| v.parse().ok()).unwrap_or(256);
        let ring = C127Ring::new(n);
        let seeds = SeedSource::FixedForBenchmark(b"c127-prof");
        let fhe = C127CtCt::keygen(&ring, T_PRIMES[0], RelinMode::HybridR2, &seeds);
        let sh = LoraShape::new(n, n, 18 * 8, 8, 18 * n);
        let mut st = 1u64;
        let mut gen = |len: usize| -> Vec<i8> {
            (0..len)
                .map(|_| {
                    st ^= st << 13;
                    st ^= st >> 7;
                    st ^= st << 17;
                    ((st % 255) as i16 - 127) as i8
                })
                .collect()
        };
        let (x, a) = (gen(sh.t_tok * sh.k_in), gen(sh.k_in * sh.r));
        let ct_x = fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds);
        let ct_a = fhe.encrypt(&fhe.encode_a(&a, &sh), sh.k1, &seeds);
        let tc = fhe.tensor(&ct_x, &ct_a);
        // Minimum over 5 runs, in ms.
        let best = |f: &mut dyn FnMut()| -> f64 {
            (0..5)
                .map(|_| {
                    let t0 = Instant::now();
                    f();
                    t0.elapsed().as_secs_f64() * 1e3
                })
                .fold(f64::INFINITY, f64::min)
        };
        let mut v = tc.c[2][0].clone();
        let t_inv = best(&mut || ring.inv_r2(0, &mut v));
        let t_fwd = best(&mut || ring.fwd_r2(0, &mut v));
        let t_slot = best(&mut || ring.pr[0].slot_apply(false, &mut v, n * n));
        let t_slot_ref = best(&mut || slot_apply_by_plane(&ring.pr[0], &ring.pr[0].fwd, &mut v, n * n));
        let t_rows = best(&mut || ring.pr[0].ntt_rows(&mut v, false));
        // One thread, `n` `R` elements: the CRT convolution against 18 MACs per output.
        let mut blk = v.clone();
        let t_conv1 = best(&mut || blk.chunks_exact_mut(ring.rlen()).for_each(|b| ring.pr[0].slot_apply_block(false, b, n)));
        let t_mat1 = best(&mut || {
            blk.chunks_exact_mut(ring.rlen()).for_each(|b| slot_block_by_matrix(&ring.pr[0], &ring.pr[0].fwd, b, n))
        });
        let t_cols = best(&mut || ring.pr[0].ntt_cols(&mut v, false));
        let mut a = vec![0u64; ring.r2len()];
        let rp = (4096 / n).max(1);
        let t_xof = best(&mut || par_chunks_mut(&mut a, n * rp, |cidx, dst| fhe.keys.k_xz.a_rows(&ring, 0, 0, cidx * rp, dst)));
        let mut d2 = Vec::new();
        let t_modup = best(&mut || d2 = fhe.mod_up(&tc.c[2], Shape::R2));
        let t_ip = best(&mut || {
            let mut u = fhe.zero_qp(Shape::R2);
            fhe.ks_acc_r2key(&d2, fhe.keys.k_z.as_ref().unwrap(), &mut u);
        });
        let t_ip_ref = best(&mut || {
            let mut u = fhe.zero_qp(Shape::R2);
            ks_acc_r2key_by_digit(&fhe, &d2, fhe.keys.k_z.as_ref().unwrap(), &mut u);
        });
        let t_xof_bytes = best(&mut || {
            par_chunks_mut(&mut a, n * rp, |cidx, dst| {
                for (r, row) in dst.chunks_exact_mut(n).enumerate() {
                    let id = (cidx * rp + r) as u64;
                    let mut st = stream(ds::KEYGEN, &fhe.keys.k_xz.seed_a, b"c127ctct_ksk_a", &[0, 0, id]);
                    for v in row {
                        let mask = RNS_PRIMES[0].next_power_of_two() - 1;
                        *v = loop {
                            let b: [u8; 8] = std::array::from_fn(|_| st.next_byte());
                            let x = u64::from_le_bytes(b) & mask;
                            if x < RNS_PRIMES[0] {
                                break x;
                            }
                        };
                    }
                }
            })
        });
        let mut u = fhe.zero_qp(Shape::R2);
        fhe.ks_acc_r2key(&d2, fhe.keys.k_z.as_ref().unwrap(), &mut u);
        // The same inner product into accumulators that are already resident, and the cost of first-touching
        // a fresh `Q P` pair (6 `R2` buffers).
        let t_ip_warm = best(&mut || fhe.ks_acc_r2key(&d2, fhe.keys.k_z.as_ref().unwrap(), &mut u));
        let t_fault = best(&mut || {
            let mut z = fhe.zero_qp(Shape::R2);
            for c in z.iter_mut().flatten() {
                par_chunks_mut(c, 1 << 14, |_, ch| ch[0] = 1);
            }
            drop(z);
        });
        let t_down = best(&mut || drop(fhe.mod_down_pair(u.clone(), Shape::R2)));
        let t_relin = best(&mut || drop(fhe.relin_accumulate(&tc.c[2], &tc.c[3])));
        println!("one thread, {n} R elements: slot conv {t_conv1:.1} ms, 18-MAC matrix {t_mat1:.1} ms");
        println!(
            "n={n} threads={}: inv_r2 {t_inv:.1} fwd_r2 {t_fwd:.1} (slot {t_slot:.1}, by plane {t_slot_ref:.1}, rows {t_rows:.1} cols {t_cols:.1}) | \
             xof a (1 of 6 digit-prime rows) {t_xof:.1}, bytewise {t_xof_bytes:.1} | mod_up {t_modup:.1} | \
             inner product (1 key) {t_ip:.1}, per digit {t_ip_ref:.1}, resident {t_ip_warm:.1}, first touch {t_fault:.1} | \
             mod_down pair {t_down:.1} | relin_accumulate {t_relin:.1} ms",
            crate::par::num_threads()
        );
    }

    #[test]
    #[should_panic(expected = "exceeds")]
    fn check_noise_rejects_an_oversized_contraction() {
        let ring = C127Ring::new(16);
        let fhe = C127CtCt::keygen(&ring, T_PRIMES[0], RelinMode::HybridR2, &SeedSource::FixedForBenchmark(b"bound"));
        fhe.check_noise(&LoraShape::new(ring.n, 10, DEG_W << 22, 16, 70));
    }

    /// The worst-case chain of [`noise_bound`] in exact integers, every division rounded up; the same
    /// computation as `lean/Hfhss/C127OutputSwitch.lean` (`chain`, `fits`).
    fn exact_fits(qs: u128, t: u128, galois: bool) -> bool {
        let cd = |a: u128, b: u128| a.div_ceil(b);
        let (q0, q1, p) = (RNS_PRIMES[0] as u128, RNS_PRIMES[1] as u128, RNS_PRIMES[2] as u128);
        let (n, g, l, qmax) = (N_SECURE as u128, gamma_w() as u128, 2u128, q0.max(q1));
        let sh = LoraShape::new(N_SECURE, 512, 5120, 32, 5120);
        let fresh = cd(3 * t, 2);
        let b1 = sh.k1 as u128 * g * fresh * fresh;
        let rnd = cd(t * (1 + n * g), 2);
        let digit = |e: u128| cd(t * l * qmax * e * g, 2 * p);
        let c2 = if galois { cd(t * n * (2 * l * qmax * n * g + p * (1 + n * g)), 2 * p) } else { digit(n * n) };
        let c3 = digit(n * n);
        let br = b1 + c2 + c3 + rnd;
        let ks = digit(n) + rnd;
        let s3 = 3 * (3 * (2 * br + ks) + 2 * ks) + 2 * ks;
        let b2 = sh.r as u128 * g * s3 * fresh;
        let oq0 = cd(b2 + c2 + c3, q1) + rnd;
        2 * b2 < q0 * q1 && 2 * oq0 < q0 && 2 * (cd(oq0 * qs, q0) + rnd) < qs
    }

    #[test]
    fn output_switch_exact_bound_matches_lean() {
        assert_eq!(gamma_w(), 239);
        let all = |qs: u64| T_PRIMES.iter().all(|&t| [false, true].iter().all(|&gal| exact_fits(qs as u128, t as u128, gal)));
        assert!(all(Q_OUT));
        // Falsifier: the largest prime `= 1 mod 127 * 2048` below the threshold `2^37.903` does not fit.
        let below = 256_951_699_457u64;
        assert!(is_prime(below) && (below - 1) % (127 * 2048) == 0 && !all(below));
        // The f64 runtime bound agrees in direction at the deployed prime.
        let b = noise_bound(N_SECURE, T_PRIMES[0], gamma_w(), RelinMode::GaloisBsgs, &LoraShape::new(N_SECURE, 512, 5120, 32, 5120));
        assert!(b.out < (Q_OUT as f64).log2() - 1.0);
    }

    #[test]
    fn secure_parameters_fit_both_relin_modes() {
        let sh = LoraShape::new(N_SECURE, 512, 5120, 32, 5120);
        let (lq, lq0) = (((RNS_PRIMES[0] as f64) * (RNS_PRIMES[1] as f64)).log2(), (RNS_PRIMES[0] as f64).log2());
        let lqo = (Q_OUT as f64).log2();
        for mode in [RelinMode::HybridR2, RelinMode::GaloisBsgs] {
            for t in T_PRIMES {
                let b = noise_bound(N_SECURE, t, gamma_w(), mode, &sh);
                assert!(b.stage2 < lq - 1.0 && b.out_q0 < lq0 - 1.0 && b.out < lqo - 1.0, "{mode:?} t={t}: {b:?}");
                // Falsifier: the bound is tight to a bit; an output prime of half the size would not fit.
                assert!(b.out > lqo - 2.0, "{mode:?} t={t}: {b:?}");
                assert!(b.stage1 <= b.relin && b.relin < b.trace && b.trace < b.stage2);
            }
        }
        // Orbit keys: `2 b5` baby plus `n / (2 b5) - 1` giant `R` keys in place of one `R2` key.
        let b5 = GaloisKeys::split(N_SECURE);
        assert_eq!((2 * b5, N_SECURE / (2 * b5) - 1), (32, 15));
    }

    fn conv_case(sh: &LoraShape, taps: usize, seed: u64) -> (Vec<i8>, Vec<i64>) {
        let mut s = seed;
        let x = rnd_i8(&mut s, sh.t_tok * sh.k_in);
        let k: Vec<i64> = rnd_i8(&mut s, sh.k_in * taps).into_iter().map(|v| v as i64 % 9).collect();
        (x, k)
    }

    /// Kernels shared by the 18 channels of one ciphertext (constant across `W`-slots): their normal-basis
    /// lift is `-k` in every coefficient (all-ones slots are `-sum eta`), so the noise grows by `|k|`, not `t / 2`.
    /// Needs `k_in` a multiple of 18, or the empty slots of the last ciphertexts break the constancy.
    fn conv_case_shared(sh: &LoraShape, taps: usize, seed: u64) -> (Vec<i8>, Vec<i64>) {
        let (x, k) = conv_case(sh, taps, seed);
        let ks = (0..sh.k_in * taps).map(|i| k[((i / taps) % sh.k1) * taps + i % taps]).collect();
        (x, ks)
    }

    fn causal_conv_clear(x: &[i8], k: &[i64], sh: &LoraShape, taps: usize) -> Vec<i64> {
        (0..sh.t_tok * sh.k_in)
            .map(|i| {
                let (tok, c) = (i / sh.k_in, i % sh.k_in);
                (0..taps.min(tok + 1)).map(|tau| k[c * taps + tau] * x[(tok - tau) * sh.k_in + c] as i64).sum()
            })
            .collect()
    }

    fn conv_setup(ring: &C127Ring) -> (C127CtCt<'_>, SeedSource<'static>) {
        let seeds = SeedSource::FixedForBenchmark(b"c127-conv-test");
        (C127CtCt::keygen(ring, T_PRIMES[0], RelinMode::HybridR2, &seeds), seeds)
    }

    fn conv_slot(d: &[i64], sh: &LoraShape, n: usize, rl: usize, tok: usize, c: usize) -> i64 {
        d[(c % sh.k1) * rl + (c / sh.k1) * n + tok]
    }

    #[test]
    fn causal_conv_decrypts_to_the_per_channel_causal_convolution_and_runs_the_lora_pass() {
        let ring = C127Ring::new(16);
        let (n, rl) = (ring.n, ring.rlen());
        let (fhe, seeds) = conv_setup(&ring);
        let tt = fhe.t() as i64;
        // t_tok + taps - 1 = 16 = n: the longest kernel that does not wrap
        let (sh, taps) = (LoraShape::new(n, 10, 54, 4, 70), 7);
        let (x, k) = conv_case_shared(&sh, taps, 0xC0DE);
        let want = causal_conv_clear(&x, &k, &sh, taps);
        let fresh = fhe.fresh_operand(fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds), &sh);
        let y = fhe.causal_conv(&fresh, &k, &sh, taps).expect("fits");
        assert_eq!(y.support, n);
        let (d, noise) = fhe.decrypt_rvec(&y.ct);
        assert!(noise <= y.coeff_bound.log2(), "measured 2^{noise:.1} above the bound 2^{:.1}", y.coeff_bound.log2());
        // a shared kernel's lift is -k: the bound grows by taps gamma_W max|k| <= 7 * 239 * 8, not by t / 2
        assert!(y.coeff_bound <= 7.0 * 239.0 * 8.0 * fresh.coeff_bound);
        for tok in 0..sh.t_tok {
            for c in 0..sh.k_in {
                assert_eq!((conv_slot(&d, &sh, n, rl, tok, c) - want[tok * sh.k_in + c]).rem_euclid(tt), 0, "tok {tok} ch {c}");
            }
        }
        // the mixed operand through the whole private-LoRA pass: (conv X) A B
        let mut s = 0xA11CEu64;
        let (a, b) = (rnd_i8(&mut s, sh.k_in * sh.r), rnd_i8(&mut s, sh.r * sh.n_out));
        let ct_a = fhe.encrypt(&fhe.encode_a(&a, &sh), sh.k1, &seeds);
        let ct_b = fhe.encrypt(&fhe.encode_b(&b, &sh), sh.r, &seeds);
        let out = fhe.lora_forward_operand(&y, &ct_a, &ct_b, &sh).expect("a shared kernel fits at n = 16");
        let (slots, _) = fhe.decrypt_out(&out);
        let got = fhe.decode_out(&slots, &sh);
        for tok in 0..sh.t_tok {
            for col in 0..sh.n_out {
                let w: i64 = (0..sh.r)
                    .map(|j| (0..sh.k_in).map(|c| want[tok * sh.k_in + c] * a[c * sh.r + j] as i64).sum::<i64>() * b[j * sh.n_out + col] as i64)
                    .sum();
                assert_eq!((got[tok * sh.n_out + col] - w).rem_euclid(tt), 0, "tok {tok} col {col}");
            }
        }
    }

    #[test]
    fn causal_conv_refuses_a_kernel_that_would_wrap() {
        let ring = C127Ring::new(16);
        let (n, rl) = (ring.n, ring.rlen());
        let (fhe, seeds) = conv_setup(&ring);
        let (sh, taps) = (LoraShape::new(n, 10, 50, 4, 70), 8);
        let (x, k) = conv_case(&sh, taps, 0xC0DE);
        let fresh = fhe.fresh_operand(fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds), &sh);
        assert!(fhe.causal_conv(&fresh, &k, &sh, taps).is_err());
        // Without the check the same kernel wraps: token 9 times tap 7 lands on X^16 = -1, i.e. on token 0
        // with its sign flipped, and token 0 no longer decrypts to the causal convolution.
        let mut plain = vec![0i64; sh.k1 * rl];
        for c in 0..sh.k_in {
            for tau in 0..taps {
                plain[(c % sh.k1) * rl + (c / sh.k1) * n + tau] = k[c * taps + tau];
            }
        }
        let (d, _) = fhe.decrypt_rvec(&fhe.mul_plain_rvec(&fresh.ct, &plain));
        let want = causal_conv_clear(&x, &k, &sh, taps);
        let tt = fhe.t() as i64;
        // exactly the negacyclic value: (9, 7) is the only pair reaching degree 16, and X^16 = -1
        for c in 0..sh.k_in {
            let neg = want[c] - k[c * taps + 7] * x[9 * sh.k_in + c] as i64;
            assert_eq!((conv_slot(&d, &sh, n, rl, 0, c) - neg).rem_euclid(tt), 0, "ch {c}");
        }
        let wrapped = (0..sh.k_in).filter(|&c| (conv_slot(&d, &sh, n, rl, 0, c) - want[c]).rem_euclid(tt) != 0);
        assert!(wrapped.count() > sh.k_in / 2, "the wrap corrupts token 0 of most channels");
    }

    #[test]
    fn chained_causal_conv_is_refused_when_the_first_tail_would_wrap() {
        // Two convolutions that each fit t_tok alone: 10 + 7 - 1 = 16, then the 16-long support + 2 - 1 = 17.
        let ring = C127Ring::new(16);
        let (fhe, seeds) = conv_setup(&ring);
        let sh = LoraShape::new(ring.n, 10, 50, 4, 70);
        let (x, k7) = conv_case(&sh, 7, 1);
        let (_, k2) = conv_case(&sh, 2, 2);
        let fresh = fhe.fresh_operand(fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds), &sh);
        assert!(fhe.causal_conv(&fresh, &k2, &sh, 2).is_ok(), "the short kernel alone fits");
        let y = fhe.causal_conv(&fresh, &k7, &sh, 7).expect("fits");
        assert!(fhe.causal_conv(&y, &k2, &sh, 2).is_err());
    }

    #[test]
    fn causal_conv_refuses_malformed_inputs_within_the_support() {
        let ring = C127Ring::new(16);
        let (fhe, seeds) = conv_setup(&ring);
        let (sh, taps) = (LoraShape::new(ring.n, 10, 50, 4, 70), 3);
        let (x, k) = conv_case(&sh, taps, 3);
        let fresh = fhe.fresh_operand(fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds), &sh);
        assert!(fhe.causal_conv(&fresh, &k, &sh, taps).is_ok());
        assert!(fhe.causal_conv(&fresh, &k[1..], &sh, taps).is_err(), "kernel table one short");
        assert!(fhe.causal_conv(&fresh, &[], &sh, 0).is_err(), "zero taps");
        let other = LoraShape::new(ring.n, 10, 80, 4, 70);
        let (_, k_other) = conv_case(&other, taps, 3);
        assert!(fhe.causal_conv(&fresh, &k_other, &other, taps).is_err(), "ciphertext count from another shape");
    }

    #[test]
    fn lora_pass_refuses_an_operand_whose_noise_bound_does_not_fit() {
        // Repeated convolutions multiply the coefficient bound; the pass must refuse before it decrypts wrongly.
        let ring = C127Ring::new(16);
        let (fhe, seeds) = conv_setup(&ring);
        let sh = LoraShape::new(ring.n, 4, 54, 4, 70);
        let (x, k) = conv_case_shared(&sh, 2, 4);
        let mut y = fhe.fresh_operand(fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds), &sh);
        let mut s = 0xB0Bu64;
        let (a, b) = (rnd_i8(&mut s, sh.k_in * sh.r), rnd_i8(&mut s, sh.r * sh.n_out));
        let ct_a = fhe.encrypt(&fhe.encode_a(&a, &sh), sh.k1, &seeds);
        let ct_b = fhe.encrypt(&fhe.encode_b(&b, &sh), sh.r, &seeds);
        assert!(fhe.lora_forward_operand(&y, &ct_a, &ct_b, &sh).is_ok(), "a fresh operand fits");
        let first = fhe.causal_conv(&y, &k, &sh, 2).expect("fits");
        assert!(fhe.lora_forward_operand(&first, &ct_a, &ct_b, &sh).is_ok(), "one shared 2-tap kernel fits at n = 16");
        // a general per-channel kernel lifts to normal-basis coefficients up to t / 2: one is already too much
        let (_, kg) = conv_case(&sh, 2, 4);
        let general = fhe.causal_conv(&y, &kg, &sh, 2).expect("support fits");
        assert!(general.coeff_bound > 1e4 * first.coeff_bound);
        assert!(fhe.lora_forward_operand(&general, &ct_a, &ct_b, &sh).is_err());
        let mut refused = false;
        for _ in 0..8 {
            y = match fhe.causal_conv(&y, &k, &sh, 2) {
                Ok(v) => v,
                Err(_) => break,
            };
            if fhe.lora_forward_operand(&y, &ct_a, &ct_b, &sh).is_err() {
                refused = true;
                break;
            }
        }
        assert!(refused, "some depth of chained convolutions must exceed the budget");
    }


    #[test]
    fn deployed_parameters_leave_no_noise_room_for_a_convolution_before_the_pass() {
        // n = 512, K = 5120, r = 32: the fresh pass fits with about 9 bits to spare at stage 2. Even the
        // cheapest convolution, two taps of |k| <= 8 shared across W-slots, costs 2 * 239 * 8 = 2^11.9.
        let sh = LoraShape::new(N_SECURE, 512, 5120, 32, 5120);
        let lq = ((RNS_PRIMES[0] as f64) * (RNS_PRIMES[1] as f64)).log2();
        for t in T_PRIMES {
            let fresh = 1.5 * t as f64;
            let ok = noise_bound_left(N_SECURE, t, gamma_w(), RelinMode::HybridR2, &sh, fresh);
            assert!(ok.stage2 < lq - 1.0);
            let conv = noise_bound_left(N_SECURE, t, gamma_w(), RelinMode::HybridR2, &sh, fresh * 2.0 * gamma_w() as f64 * 8.0);
            assert!(conv.stage2 >= lq - 1.0, "t={t}: 2^{:.1}", conv.stage2);
        }
    }

    // ---- leveled BGV over a runtime chain (grouped digits, two special primes, plaintext modulus p^3) ----

    /// Test-sized parameters of the leveled path: `n = 16`, eight 54-bit data primes, two special primes, digits
    /// of two primes, plaintext prime `p = 2161` (`= 2 mod 127`, `= 1 mod 16`).
    const LV_P: u64 = 2161;

    fn lv_ring(n: usize, data: usize) -> C127Ring {
        let d = Chain::primes_below(n, 54, data, &[]);
        let sp = Chain::primes_below(n, 55, 2, &d);
        C127Ring::with_chain(n, &Chain { data: d, special: sp, out: None })
    }

    fn lv_keys(ring: &C127Ring, t_key: u64, autos: &[(usize, usize)]) -> LevelKeys {
        let seeds = SeedSource::FixedForBenchmark(b"c127-level-test");
        let sk = SecretKey::keygen(ring, &seeds);
        LevelKeys::gen(ring, sk, t_key, KsLayout::grouped(ring.l, 2, ring.specials.clone()), autos, &seeds)
    }

    fn lv_rand(seed: &mut u64, len: usize, t: u64) -> Vec<u64> {
        (0..len)
            .map(|_| {
                *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                (*seed >> 11) % t
            })
            .collect()
    }

    /// Plaintext product in `Z_t[X, W] / (X^n + 1, O_W)` from the definition (normal-basis table, negacyclic `X`).
    fn lv_ring_mul(a: &[u64], b: &[u64], n: usize, t: u64) -> Vec<u64> {
        let table = normal_basis_mul_table();
        let mut c = vec![0u64; DEG_W * n];
        for w1 in 0..DEG_W {
            for x1 in 0..n {
                let av = a[w1 * n + x1];
                if av == 0 {
                    continue;
                }
                for w2 in 0..DEG_W {
                    for x2 in 0..n {
                        let prod = mulmod(av, b[w2 * n + x2], t);
                        let (x, neg) = if x1 + x2 >= n { (x1 + x2 - n, true) } else { (x1 + x2, false) };
                        for k in 0..DEG_W {
                            let coef = table[w1][w2][k].rem_euclid(t as i64) as u64;
                            let v = mulmod(prod, coef, t);
                            let i = k * n + x;
                            c[i] = if neg { (c[i] + t - v) % t } else { (c[i] + v) % t };
                        }
                    }
                }
            }
        }
        c
    }

    /// `(X -> X^h, eta_w -> eta_{w + rot})` on plaintext coefficients.
    fn lv_ring_auto(a: &[u64], n: usize, t: u64, h: usize, rot: usize) -> Vec<u64> {
        let mut c = vec![0u64; DEG_W * n];
        for w in 0..DEG_W {
            for x in 0..n {
                let e = (h * x) % (2 * n);
                let (xx, neg) = if e >= n { (e - n, true) } else { (e, false) };
                let v = a[w * n + x];
                c[((w + rot) % DEG_W) * n + xx] = if neg { (t - v) % t } else { v };
            }
        }
        c
    }

    #[test]
    fn prime_power_w_slots_are_homomorphisms_and_agree_with_the_deployed_matrix() {
        // `t = 1 mod 127`: the eigenvector construction must give the deployed matrix up to the choice of
        // which embedding is slot 0 (a cyclic shift of the Hankel generator).
        let t = T_PRIMES[0];
        let (fwd, inv) = w_slot_matrices_prime_power(t, 1);
        let (dep, _) = slot_matrices(t);
        let shift = (0..DEG_W).find(|&s| (0..DEG_W).all(|k| fwd[0][k] == dep[0][(k + s) % DEG_W])).expect("not a shift of the deployed matrix");
        assert!(shift < DEG_W);
        for (p, e) in [(LV_P, 3u32), (1_032_193, 2), (1_032_193, 3)] {
            let tt = p.pow(e);
            let (f, i) = w_slot_matrices_prime_power(p, e);
            for r in 0..DEG_W {
                for c in 0..DEG_W {
                    let v = (0..DEG_W).fold(0u64, |acc, k| (acc + mulmod(f[r][k], i[k][c], tt)) % tt);
                    assert_eq!(v, (r == c) as u64, "fwd inv != I modulo {p}^{e}");
                }
            }
        }
        let _ = inv;
    }

    #[test]
    fn level_encrypt_decrypt_and_mod_switch_keep_the_plaintext_exact() {
        let ring = lv_ring(16, 8);
        let t = LV_P.pow(3);
        let keys = lv_keys(&ring, t, &[]);
        let mut seed = 7u64;
        let m = lv_rand(&mut seed, ring.rlen(), t);
        let mut ct = ring.level_encrypt(&keys.sk, &m, t, ring.l, &SeedSource::FixedForBenchmark(b"enc"));
        let (got, noise) = ring.level_decrypt(&keys.sk, &ct);
        assert_eq!(got, m);
        assert!(noise <= ct.bound + 1e-9);
        while ct.level() > 2 {
            ring.level_mod_switch(&mut ct);
            let (got, noise) = ring.level_decrypt(&keys.sk, &ct);
            assert_eq!(got, m, "plaintext changed at level {}", ct.level());
            assert!(noise <= ct.bound + 1e-9, "noise 2^{noise:.1} above the tracked bound 2^{:.1}", ct.bound);
        }
    }

    #[test]
    fn mod_switch_without_the_t_multiple_corrupts_the_plaintext() {
        let ring = lv_ring(16, 4);
        let t = LV_P.pow(3);
        let keys = lv_keys(&ring, t, &[]);
        let m = lv_rand(&mut 9u64, ring.rlen(), t);
        let mut ct = ring.level_encrypt(&keys.sk, &m, t, ring.l, &SeedSource::FixedForBenchmark(b"enc"));
        let lvl = ct.level();
        let q = ring.pr[lvl - 1].p;
        // Plain rounding (delta a multiple of 1, not of t): the plaintext is no longer q^{-1} m.
        ct.b = ring.mod_down(std::mem::take(&mut ct.b), Shape::RVec(1), 1, &[lvl - 1]);
        ct.a = ring.mod_down(std::mem::take(&mut ct.a), Shape::RVec(1), 1, &[lvl - 1]);
        ct.scale = inv_mod_any(q % t, t);
        assert_ne!(ring.level_decrypt(&keys.sk, &ct).0, m);
    }

    #[test]
    fn level_mul_is_the_ring_product_through_a_chain_of_squarings() {
        let ring = lv_ring(16, 8);
        let t = LV_P.pow(3);
        let keys = lv_keys(&ring, t, &[]);
        let mut seed = 11u64;
        let (m1, m2) = (lv_rand(&mut seed, ring.rlen(), t), lv_rand(&mut seed, ring.rlen(), t));
        let seeds = SeedSource::FixedForBenchmark(b"enc");
        let c1 = ring.level_encrypt(&keys.sk, &m1, t, ring.l, &seeds);
        let c2 = ring.level_encrypt(&keys.sk, &m2, t, ring.l, &SeedSource::FixedForBenchmark(b"enc2"));
        let mut acc = ring.level_mul(&c1, &c2, &keys);
        let mut want = lv_ring_mul(&m1, &m2, ring.n, t);
        for round in 0..2 {
            let (got, noise) = ring.level_decrypt(&keys.sk, &acc);
            assert_eq!(got, want, "product wrong after {round} squarings");
            assert!(noise <= acc.bound + 1e-9);
            ring.level_reduce(&mut acc, 1);
            acc = ring.level_mul(&acc, &acc, &keys);
            want = lv_ring_mul(&want, &want, ring.n, t);
        }
        // Relinearizing with an automorphism key in place of the `s^2` key gives a different plaintext.
        let mut wrong = lv_keys(&ring, t, &[(5, 0)]);
        wrong.relin = wrong.autos.remove(&(5, 0)).unwrap();
        let swapped = wrong;
        assert_ne!(ring.level_decrypt(&keys.sk, &ring.level_mul(&c1, &c2, &swapped)).0, lv_ring_mul(&m1, &m2, ring.n, t));
    }

    #[test]
    fn level_automorphisms_and_hoisted_linear_maps_match_the_plaintext_maps() {
        let ring = lv_ring(16, 6);
        let t = LV_P.pow(3);
        let autos = [(5, 0), (31, 0), (1, 3), (9, 7)];
        let keys = lv_keys(&ring, t, &autos);
        let mut seed = 13u64;
        let m = lv_rand(&mut seed, ring.rlen(), t);
        let ct = ring.level_encrypt(&keys.sk, &m, t, ring.l, &SeedSource::FixedForBenchmark(b"enc"));
        for &(h, rot) in &autos {
            let got = ring.level_decrypt(&keys.sk, &ring.level_auto(&ct, (h, rot), &keys)).0;
            assert_eq!(got, lv_ring_auto(&m, ring.n, t, h, rot), "automorphism ({h}, {rot})");
        }
        let terms: Vec<((usize, usize), Vec<u64>)> =
            [(1usize, 0usize), (5, 0), (9, 7)].iter().map(|&a| (a, lv_rand(&mut seed, ring.rlen(), t))).collect();
        let out = ring.level_linear(&ct, &terms, &keys);
        let mut want = vec![0u64; ring.rlen()];
        for ((h, rot), pt) in &terms {
            let term = lv_ring_mul(pt, &lv_ring_auto(&m, ring.n, t, *h, *rot), ring.n, t);
            for (w, v) in want.iter_mut().zip(term) {
                *w = (*w + v) % t;
            }
        }
        let (got, noise) = ring.level_decrypt(&keys.sk, &out);
        assert_eq!(got, want);
        assert!(noise <= out.bound + 1e-9);
        // An automorphism switched with another automorphism's key decrypts to something else.
        let mut wrong = lv_keys(&ring, t, &autos);
        let k31 = wrong.autos.remove(&(31, 0)).unwrap();
        wrong.autos.insert((5, 0), k31);
        assert_ne!(ring.level_decrypt(&keys.sk, &ring.level_auto(&ct, (5, 0), &wrong)).0, lv_ring_auto(&m, ring.n, t, 5, 0));
    }

    #[test]
    fn sparse_secret_has_exact_weight_and_switches_both_ways() {
        let ring = lv_ring(16, 4);
        let t = LV_P.pow(3);
        let seeds = SeedSource::FixedForBenchmark(b"sparse");
        let dense = lv_keys(&ring, t, &[]);
        let sparse = SecretKey::keygen_sparse(&ring, 32, &seeds);
        assert_eq!(sparse.s.iter().filter(|&&v| v != 0).count(), 32);
        assert_eq!(sparse.l1(), 32);
        let small = KsLayout { groups: vec![(0, 1), (1, 2)], specials: vec![ring.specials[0]] };
        let to_sparse = KsKey::gen_layout(&ring, &sparse, t, &dense.sk.s_eval, KeyShape::R, small, &seeds, b"enc/d2s");
        assert!(to_sparse.b[0].len() == 3 && to_sparse.primes() == vec![0, 1, ring.specials[0]]);
        let to_dense = KsKey::gen_layout(&ring, &dense.sk, t, &sparse.s_eval, KeyShape::R, dense.layout.clone(), &seeds, b"enc/s2d");
        let m = lv_rand(&mut 5u64, ring.rlen(), t);
        let mut ct = ring.level_encrypt(&dense.sk, &m, t, ring.l, &SeedSource::FixedForBenchmark(b"enc"));
        ring.level_to(&mut ct, 2);
        let cs = ring.level_key_switch(&ct, &to_sparse, t);
        assert_eq!(ring.level_decrypt(&sparse, &cs).0, m);
        assert_ne!(ring.level_decrypt(&dense.sk, &cs).0, m);
        let fresh = ring.level_encrypt(&sparse, &m, t, ring.l, &SeedSource::FixedForBenchmark(b"enc3"));
        assert_eq!(ring.level_decrypt(&dense.sk, &ring.level_key_switch(&fresh, &to_dense, t)).0, m);
    }

    /// Falsifier: two consecutive `encrypt` calls under `SeedSource::FixedForBenchmark` produce independent `(a, e)`
    /// (preventing two-time pad `b_x - b_a = m_x - m_a`), two distinct `T_PRIMES` instances produce independent
    /// `(s, a, e)`, and durable `RowLedger` persistence stops sample-cap exhaustion across key drop/reopen.
    #[test]
    fn fixed_benchmark_never_reuses_nonce_or_secret_across_batches_or_t_and_enforces_cap() {
        let ring = C127Ring::new(8);
        let rl = ring.rlen();
        let seeds = SeedSource::FixedForBenchmark(b"c127-nonce-reuse-check");
        let fhe0 = C127CtCt::keygen(&ring, T_PRIMES[0], RelinMode::HybridR2, &seeds);
        let fhe1 = C127CtCt::keygen(&ring, T_PRIMES[1], RelinMode::HybridR2, &seeds);

        // Distinct `t` instances must never share `s` or key-switching keys.
        assert_ne!(fhe0.keys.sk.s, fhe1.keys.sk.s, "T_PRIMES[0] and T_PRIMES[1] shared secret s!");
        assert_ne!(fhe0.keys.k_xz.seed_a, fhe1.keys.k_xz.seed_a, "distinct t shared k_xz seed_a!");

        // Two consecutive encryptions of distinct plaintexts under the same FixedForBenchmark seed
        // must draw independent `(seed_a, a, e)` so `b_x - b_a != m_x - m_a`.
        let m1: Vec<i64> = (0..rl).map(|i| (i as i64 % 17) - 8).collect();
        let m2: Vec<i64> = (0..rl).map(|i| ((i as i64 * 5) % 19) - 9).collect();
        let ct1 = fhe0.encrypt(&m1, 1, &seeds);
        let ct2 = fhe0.encrypt(&m2, 1, &seeds);
        assert_ne!(ct1.seed_a, ct2.seed_a, "two consecutive encrypts reused seed_a!");
        assert_ne!(ct1.a, ct2.a, "two consecutive encrypts reused public mask a!");

        // Verify `b_1 - b_2` does NOT equal `encode(m_1 - m_2)` in the evaluation domain (no two-time pad).
        let diff_slots: Vec<i64> = m1.iter().zip(&m2).map(|(x, y)| x - y).collect();
        let diff_coeffs = fhe0.tm.encode(&diff_slots, ring.n);
        let pr0 = &ring.pr[0];
        let mut diff_eval: Vec<u64> = diff_coeffs.iter().map(|&v| pr0.from_i64(v)).collect();
        ring.fwd_r(0, &mut diff_eval);
        let ct_b_diff: Vec<u64> = ct1.b[0].iter().zip(&ct2.b[0]).map(|(&x, &y)| pr0.sub(x, y)).collect();
        assert_ne!(ct_b_diff, diff_eval, "two-time pad leaked m_1 - m_2 in cleartext!");

        // Cross-t encryption with the exact same FixedForBenchmark seed also produces independent `(a, e)`.
        let ct_t1 = fhe1.encrypt(&m1, 1, &seeds);
        assert_ne!(ct1.seed_a, ct_t1.seed_a, "distinct t instances reused seed_a!");
        assert_ne!(ct1.a, ct_t1.a, "distinct t instances reused public mask a!");

        // Durable `RowLedger` enforces C127_SAMPLE_CAP across drop/reopen.
        let dir = std::env::temp_dir().join(format!("c127-sk-ledger-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        {
            let durable_fhe = C127CtCt::keygen_durable(&ring, T_PRIMES[0], RelinMode::HybridR2, &dir, &seeds).unwrap();
            assert!(durable_fhe.keys.sk.is_durable());
            let rem = C127_SAMPLE_CAP - durable_fhe.keys.sk.samples_used() - rl as u64;
            durable_fhe.keys.sk.charge_samples(rem).unwrap();
            assert!(durable_fhe.try_encrypt(&m1, 1, &seeds).is_ok());
            assert_eq!(durable_fhe.keys.sk.samples_used(), C127_SAMPLE_CAP);
            let issued = durable_fhe.keys.sk.batches_issued();
            assert!(durable_fhe.try_encrypt(&m1, 1, &seeds).is_err());
            assert_eq!(durable_fhe.keys.sk.batches_issued(), issued, "refused encrypt must not advance batch");
        }
        assert!(C127CtCt::keygen_durable(&ring, T_PRIMES[0], RelinMode::HybridR2, &dir, &seeds).is_err());
        let reopened = SecretKey::keygen_durable(&ring, T_PRIMES[0], &dir, &seeds).unwrap();
        assert_eq!(reopened.samples_used(), C127_SAMPLE_CAP);
        let _ = std::fs::remove_dir_all(&dir);
    }

    #[test]
    fn server_key_family_charges_all_samples_before_drawing_any_keys() {
        use crate::c127_coeff_gemm::CkksServerKeys;
        let ring = C127Ring::with_chain(8, &Chain::rns30(8, 3, 1));
        let seeds = SeedSource::FixedForBenchmark(b"server-key-family-cap");
        let sk = SecretKey::keygen_with_tag(&ring, 1, &seeds);
        let cost = (ring.rlen() * ring.l * 2) as u64;
        sk.charge_samples(C127_SAMPLE_CAP - cost).unwrap();
        assert!(CkksServerKeys::try_gen(&ring, &sk, 2, &seeds).is_ok());
        assert_eq!(sk.samples_used(), C127_SAMPLE_CAP);
        let issued = sk.batches_issued();
        assert!(CkksServerKeys::try_gen(&ring, &sk, 2, &seeds).is_err());
        assert_eq!(sk.batches_issued(), issued);
    }

    #[test]
    fn kskey_gen_layout_never_reuses_mask_or_leaks_target_diff_on_repeated_label() {
        let chain = Chain::rns30(8, 3, 1);
        let ring = C127Ring::with_chain(8, &chain);
        let seeds = SeedSource::FixedForBenchmark(b"c127-ksk-nonce-reuse");
        let sk = SecretKey::keygen_with_tag(&ring, 99, &seeds);
        let lay = KsLayout::per_prime(&ring, ring.l);

        let t1 = sk.automorphism(&ring, 5, 0);
        let t2 = sk.automorphism(&ring, 5, 1);
        assert_ne!(t1[0], t2[0]);

        // Two switching keys generated with the EXACT same `(sk, seeds, label)` must advance `sk.next_batch()`
        // so neither `seed_a` nor `seed_e` repeats; otherwise `b_1[0][0] - b_2[0][0]` would equal `P * (t1 - t2) mod q_0`!
        let k1 = KsKey::gen_layout(&ring, &sk, 1, &t1, KeyShape::R, lay.clone(), &seeds, b"shared-ksk-label");
        let k2 = KsKey::gen_layout(&ring, &sk, 1, &t2, KeyShape::R, lay, &seeds, b"shared-ksk-label");
        assert_ne!(k1.seed_a, k2.seed_a, "KsKey::gen_layout reused seed_a across calls with identical label");
        assert_ne!(k1.a_r[0][0], k2.a_r[0][0], "KsKey::gen_layout reused public mask a_r");

        let pr0 = &ring.pr[0];
        let p_sp = ring.pr[ring.specials[0]].p;
        let g = pr0.ctx().to_mont(p_sp % pr0.p);
        let leaked_diff: Vec<u64> = t1[0]
            .iter()
            .zip(&t2[0])
            .map(|(&u, &v)| pr0.mul(g, pr0.sub(u, v)))
            .collect();
        let b_diff: Vec<u64> = k1.b[0][0]
            .iter()
            .zip(&k2.b[0][0])
            .map(|(&u, &v)| pr0.sub(u, v))
            .collect();
        assert_ne!(b_diff, leaked_diff, "two-time-pad on KsKey leaked P * (t1 - t2) in cleartext");
    }

    #[test]
    fn rvec_wire_bytes_tracks_active_rns_chain_and_level_and_zeroize_clears_slice() {
        // Deployed 54-bit chain keeps exact 14 B/coeff (`(54 + 54) / 8 = 13.5 -> 14`).
        let ring54 = C127Ring::new(8);
        let rl54 = ring54.rlen();
        let ct54 = RVecCt {
            k: 2,
            b: vec![vec![0u64; 2 * rl54]; 2],
            a: vec![vec![0u64; 2 * rl54]; 2],
            seed_a: Some([1u8; 32]),
        };
        assert_eq!(ct54.wire_bytes(&ring54), 32 + 2 * rl54 * q_bytes());

        // 30-bit chain at L = 6 (180 bits -> 23 B/coeff) shrinks monotonically as limbs are rescaled.
        let ring30 = C127Ring::with_chain(8, &Chain::rns30(8, 6, 2));
        let rl30 = ring30.rlen();
        let ct_l6 = RVecCt {
            k: 3,
            b: vec![vec![0u64; 3 * rl30]; 6],
            a: vec![vec![0u64; 3 * rl30]; 6],
            seed_a: None,
        };
        let ct_l2 = RVecCt {
            k: 3,
            b: vec![vec![0u64; 3 * rl30]; 2],
            a: vec![vec![0u64; 3 * rl30]; 2],
            seed_a: None,
        };
        let ct_l1 = RVecCt {
            k: 3,
            b: vec![vec![0u64; 3 * rl30]; 1],
            a: vec![vec![0u64; 3 * rl30]; 1],
            seed_a: None,
        };
        assert_eq!(ct_l6.wire_bytes(&ring30), 2 * 3 * rl30 * 23);
        assert_eq!(ct_l2.wire_bytes(&ring30), 2 * 3 * rl30 * 8);
        assert_eq!(ct_l1.wire_bytes(&ring30), 2 * 3 * rl30 * 4);
        assert!(ct_l1.wire_bytes(&ring30) < ct_l2.wire_bytes(&ring30));
        assert!(ct_l2.wire_bytes(&ring30) < ct_l6.wire_bytes(&ring30));

        let mut secret_buf = vec![1i8, -1, 1, -1, 1];
        zeroize_slice(&mut secret_buf, 0i8);
        assert!(secret_buf.iter().all(|&v| v == 0));
    }

    #[test]
    fn hybrid_r2_and_galois_eval_key_budgets_fit_under_c127_sample_cap() {
        let rl = (DEG_W * N_SECURE) as u64;
        let r2 = rl * (N_SECURE as u64);
        let b5 = GaloisKeys::split(N_SECURE).min(N_SECURE / 2) as u64;
        let hybrid_eval = (2 * r2 + TRACE_STEPS.len() as u64 * rl) * 2;
        let galois_eval = (r2 + (TRACE_STEPS.len() as u64 + 2 * b5 + (N_SECURE as u64) / (2 * b5) - 1) * rl) * 2;
        let rns30_eval = (2 * r2 + TRACE_STEPS.len() as u64 * rl) * 3;
        assert_eq!(hybrid_eval, 18_966_528);
        assert_eq!(galois_eval, 10_395_648);
        assert_eq!(rns30_eval, 28_449_792);
        // All three production evaluation-key families fit under C127_SAMPLE_CAP with room for ciphertexts.
        assert!(hybrid_eval + 1_024 * rl <= C127_SAMPLE_CAP);
        assert!(galois_eval + 2_048 * rl <= C127_SAMPLE_CAP);
        assert!(rns30_eval + 512 * rl <= C127_SAMPLE_CAP);
        // Arora-Ge degree-3 monomial count C(N + 3, 3) stays hundreds/thousands of times above C127_SAMPLE_CAP.
        let ag_4608: u128 = 4611u128 * 4610 * 4609 / 6;
        let ag_9216: u128 = 9219u128 * 9218 * 9217 / 6;
        assert!((C127_SAMPLE_CAP as u128) * 400 < ag_4608);
        assert!((C127_SAMPLE_CAP as u128) * 3_000 < ag_9216);
    }
}
