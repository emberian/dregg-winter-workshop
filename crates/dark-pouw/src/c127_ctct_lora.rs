// SPDX-License-Identifier: Apache-2.0 OR MIT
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
//! **Relinearization.** Hybrid key switching with one special prime `P` and RNS digits removes `c_2 s_Z`
//! (`R2` key for `s_Z`) and `c_3 s_X s_Z` (`R2` key for `s_X s_Z`). The `ModDown` correction
//! `delta = t [u t^{-1}]_P` keeps the plaintext modulo `t` unchanged.
//!
//! **Trace over `W`.** `sigma: zeta -> zeta^3` acts on slots as a cyclic shift. `Tr = (1 + s^9)(1 + s^3 + s^6)
//! (1 + s + s^2)` costs three hoisted key-switch passes (one `ModUp`, one `ModDown` each) with `R`-sized keys for
//! `sigma^{9, 3, 6, 1, 2}`.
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
//! [`C127CtCt::lora_forward`] asserts the final one is below `Q / 2`.
//!
//! **Security** (`spikes/c127_ctct_lwe_estimate.py`, core-SVP): RLWE of dimension `9,216`, uniform ternary
//! secret, CBD(1) noise, largest modulus `Q P` (`162` bits): primal and dual both above 128 bits classical.
//! Ring sizes below `N_SECURE` exist for tests only.

use crate::par::{par_chunks_mut, par_map};
use crate::xof::{ds, Digest, FieldStream, SeedSource, Ts};
use hfhss_benches::{Mont64Ctx, NegacyclicNtt};

pub const DEG_W: usize = 18;
/// Data primes `q_0, q_1` and special prime `P`: each `= 1 mod 127 * 2048` (54 bits).
pub const RNS_PRIMES: [u64; 3] = [18_014_398_506_876_929, 18_014_398_492_311_553, 18_014_398_489_710_593];
pub const L: usize = 2;
/// Plaintext primes, `= 1 mod 127` (21 bits each, product `> 2^41.9`).
pub const T_PRIMES: [u64; 2] = [2_096_009, 2_091_437];
pub const N_SECURE: usize = 512;
const GEMM_KCHUNK: usize = 512;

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
    tw: Vec<(u64, u64)>,
    itw: Vec<(u64, u64)>,
    ninv: (u64, u64),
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

pub struct PrimeRing {
    pub p: u64,
    pub ntt: NegacyclicNtt,
    pub fntt: FastNtt,
    fwd: [[u64; DEG_W]; DEG_W],
    inv: [[u64; DEG_W]; DEG_W],
}

impl PrimeRing {
    fn new(p: u64, n: usize) -> Self {
        let ntt = NegacyclicNtt::new(n, p);
        let (f, i) = slot_matrices(p);
        let c = ntt.ctx;
        let fntt = FastNtt::new(&ntt);
        Self { p, fwd: f.map(|r| r.map(|v| c.to_mont(v))), inv: i.map(|r| r.map(|v| c.to_mont(v))), ntt, fntt }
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

    /// `buf[l][.] <- sum_w mat[l][w] buf[w][.]` over `18` planes of `plane` points (`18 p^2 < p 2^64`).
    fn slot_apply(&self, mat: &[[u64; DEG_W]; DEG_W], buf: &mut Vec<u64>, plane: usize) {
        assert_eq!(buf.len(), DEG_W * plane);
        let nb = (plane / 4096).max(1);
        let chunk = plane / nb;
        let src = &*buf;
        let mut out = vec![0u64; buf.len()];
        par_chunks_mut(&mut out, chunk, |idx, dst| {
            let (l, p0) = (idx / nb, (idx % nb) * chunk);
            let mut acc = [0u128; 256];
            for s0 in (0..chunk).step_by(256) {
                let len = 256.min(chunk - s0);
                acc[..len].fill(0);
                for (w, &mw) in mat[l].iter().enumerate() {
                    let row = &src[w * plane + p0 + s0..w * plane + p0 + s0 + len];
                    for (a, &x) in acc[..len].iter_mut().zip(row) {
                        *a += mw as u128 * x as u128;
                    }
                }
                for (d, &a) in dst[s0..s0 + len].iter_mut().zip(&acc[..len]) {
                    *d = self.ctx().redc(a);
                }
            }
        });
        *buf = out;
    }

    /// Negacyclic NTT along each contiguous length-`n` row.
    fn ntt_rows(&self, buf: &mut [u64], inverse: bool) {
        let n = self.ntt.n;
        par_chunks_mut(buf, n * (4096 / n).max(1), |_, rows| {
            for row in rows.chunks_exact_mut(n) {
                if inverse { self.fntt.inverse(row) } else { self.fntt.forward(row) }
            }
        });
    }

    /// Negacyclic NTT along the row index of each `n x n` plane: whole-row butterflies, split into
    /// independent `COL_BLOCK`-wide column strips so all cores share every plane.
    fn ntt_cols(&self, buf: &mut [u64], inverse: bool) {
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
    const CH: usize = 1 << 14;
    let mut out = vec![U::default(); src.len()];
    par_chunks_mut(&mut out, CH, |c, dst| {
        for (d, x) in dst.iter_mut().zip(&src[c * CH..]) {
            *d = f(x);
        }
    });
    out
}

/// RNS context for `R` and `R2` at ring degree `n` (`n | 1024`).
pub struct C127Ring {
    pub n: usize,
    pub pr: Vec<PrimeRing>,
    pub gamma_w: u64,
}

impl C127Ring {
    pub fn new(n: usize) -> Self {
        assert!(n.is_power_of_two() && (4..=1024).contains(&n));
        Self { n, pr: RNS_PRIMES.iter().map(|&p| PrimeRing::new(p, n)).collect(), gamma_w: gamma_w() }
    }

    pub fn rlen(&self) -> usize {
        DEG_W * self.n
    }

    pub fn r2len(&self) -> usize {
        DEG_W * self.n * self.n
    }

    /// `Q = q_0 q_1`.
    pub fn q_data(&self) -> u128 {
        RNS_PRIMES[0] as u128 * RNS_PRIMES[1] as u128
    }

    pub fn fwd_r(&self, j: usize, buf: &mut Vec<u64>) {
        let pr = &self.pr[j];
        pr.slot_apply(&pr.fwd, buf, self.n);
        pr.ntt_rows(buf, false);
    }

    pub fn inv_r(&self, j: usize, buf: &mut Vec<u64>) {
        let pr = &self.pr[j];
        pr.ntt_rows(buf, true);
        pr.slot_apply(&pr.inv, buf, self.n);
    }

    pub fn fwd_r2(&self, j: usize, buf: &mut Vec<u64>) {
        let pr = &self.pr[j];
        pr.slot_apply(&pr.fwd, buf, self.n * self.n);
        pr.ntt_rows(buf, false);
        pr.ntt_cols(buf, false);
    }

    pub fn inv_r2(&self, j: usize, buf: &mut Vec<u64>) {
        let pr = &self.pr[j];
        pr.ntt_cols(buf, true);
        pr.ntt_rows(buf, true);
        pr.slot_apply(&pr.inv, buf, self.n * self.n);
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

pub struct SecretKey {
    pub s: Vec<i8>,
    pub s_eval: Vec<Vec<u64>>,
}

impl SecretKey {
    pub fn keygen(ring: &C127Ring, seeds: &SeedSource) -> Self {
        let seed = seeds.draw(b"c127ctct/sk");
        let mut st = stream(ds::KEYGEN, &seed, b"c127ctct_sk", &[]);
        let s: Vec<i8> = (0..ring.rlen()).map(|_| st.next_mod(3) as i8 - 1).collect();
        let s_eval = (0..=L)
            .map(|j| {
                let mut b: Vec<u64> = s.iter().map(|&v| ring.pr[j].from_i64(v as i64)).collect();
                ring.fwd_r(j, &mut b);
                b
            })
            .collect();
        Self { s, s_eval }
    }
}

/// `k` `R`-ciphertexts `(b_k, a_k)` in the evaluation domain, `[prime][k * 18n + l * n + x]`.
pub struct RVecCt {
    pub k: usize,
    pub b: Vec<Vec<u64>>,
    pub a: Vec<Vec<u64>>,
    /// `Some` when every `a_k` is the expansion of this public seed (only `b` travels).
    pub seed_a: Option<Digest>,
}

/// Bytes per `Z_Q` coefficient on the wire.
pub fn q_bytes() -> usize {
    (RNS_PRIMES[..L].iter().map(|p| 64 - p.leading_zeros() as usize).sum::<usize>()).div_ceil(8)
}

impl RVecCt {
    pub fn wire_bytes(&self, ring: &C127Ring) -> usize {
        let per = self.k * ring.rlen() * q_bytes();
        if self.seed_a.is_some() { 32 + per } else { 2 * per }
    }

    pub fn expand_a(ring: &C127Ring, seed_a: &Digest, k: usize) -> Vec<Vec<u64>> {
        (0..L)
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

/// `d_0 + d_1 s_X` over `R2`.
#[derive(Clone)]
pub struct Ct2 {
    pub d: [Vec<Vec<u64>>; 2],
}

impl Ct2 {
    fn add_assign(&mut self, ring: &C127Ring, o: &Ct2) {
        for (dc, oc) in self.d.iter_mut().zip(&o.d) {
            for j in 0..L {
                let pr = &ring.pr[j];
                ring.par_zip2(&mut dc[j], &oc[j], |d, s| *d = pr.add(*d, s));
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum KeyShape {
    R,
    R2,
}

/// Hybrid key-switching key to `s_X`: digit `i`, prime `j`: `b = -a s_X + t e + [j == i] (P mod q_i) s'`
/// modulo `q_0 q_1 P`, `a` expanded from `seed_a`.
pub struct KsKey {
    pub shape: KeyShape,
    pub seed_a: Digest,
    pub b: Vec<Vec<Vec<u64>>>,
}

impl KsKey {
    fn len(&self, ring: &C127Ring) -> usize {
        match self.shape {
            KeyShape::R => ring.rlen(),
            KeyShape::R2 => ring.r2len(),
        }
    }

    pub fn bytes(&self, ring: &C127Ring) -> usize {
        32 + L * (L + 1) * self.len(ring) * 7
    }

    /// `a` for digit `i`, prime `j`, `n` values per row (`R`: `18` rows; `R2`: `18 n` rows).
    fn a_rows(&self, ring: &C127Ring, i: usize, j: usize, row0: usize, out: &mut [u64]) {
        let n = ring.n;
        for (r, row) in out.chunks_exact_mut(n).enumerate() {
            let id = (row0 + r) as u64;
            ring.uniform(&mut stream(ds::KEYGEN, &self.seed_a, b"c127ctct_ksk_a", &[i as u64, j as u64, id]), j, row);
        }
    }

    fn gen(ring: &C127Ring, sk: &SecretKey, t: u64, target: &[Vec<u64>], shape: KeyShape, seeds: &SeedSource, label: &[u8]) -> Self {
        let n = ring.n;
        let seed_a = seeds.draw(&[b"c127ctct/ksk_a/".as_slice(), label].concat());
        let seed_e = seeds.draw(&[b"c127ctct/ksk_e/".as_slice(), label].concat());
        let len = match shape {
            KeyShape::R => ring.rlen(),
            KeyShape::R2 => ring.r2len(),
        };
        let mut key = KsKey { shape, seed_a, b: Vec::new() };
        let b = (0..L)
            .map(|i| {
                (0..=L)
                    .map(|j| {
                        let pr = &ring.pr[j];
                        let mut e = vec![0u64; len];
                        par_chunks_mut(&mut e, n, |row, dst| {
                            let mut tmp = vec![0i64; n];
                            cbd1(&mut stream(ds::NOISE, &seed_e, b"c127ctct_ksk_e", &[i as u64, row as u64]), &mut tmp);
                            for (d, &v) in dst.iter_mut().zip(&tmp) {
                                *d = pr.from_i64(t as i64 * v);
                            }
                        });
                        match shape {
                            KeyShape::R => ring.fwd_r(j, &mut e),
                            KeyShape::R2 => ring.fwd_r2(j, &mut e),
                        }
                        let s = &sk.s_eval[j];
                        let gadget = (j == i).then(|| pr.ctx().to_mont(RNS_PRIMES[L] % pr.p));
                        par_chunks_mut(&mut e, n, |row, dst| {
                            let mut a = vec![0u64; n];
                            key.a_rows(ring, i, j, row, &mut a);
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
        key.b = b;
        key
    }
}

/// Every key one plaintext modulus `t` needs.
pub struct CtCtKeys {
    pub sk: SecretKey,
    pub k_z: KsKey,
    pub k_xz: KsKey,
    /// `sigma^j` for `j` in [`TRACE_STEPS`].
    pub k_sigma: [KsKey; 5],
}

pub const TRACE_STEPS: [usize; 5] = [9, 3, 6, 1, 2];

/// Rotate the `18` slot planes left by `j` (`sigma^j`, `zeta -> zeta^(3^j)`).
fn sigma_planes(v: &mut [u64], j: usize, plane: usize) {
    v.rotate_left((j % DEG_W) * plane);
}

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

pub struct C127CtCt<'r> {
    pub ring: &'r C127Ring,
    pub tm: TMod,
    pub keys: CtCtKeys,
}

impl<'r> C127CtCt<'r> {
    pub fn keygen(ring: &'r C127Ring, t: u64, seeds: &SeedSource) -> Self {
        assert!(T_PRIMES.contains(&t) || ring.n < N_SECURE);
        let sk = SecretKey::keygen(ring, seeds);
        let (n, nn) = (ring.n, ring.n * ring.n);
        let sz: Vec<Vec<u64>> =
            (0..=L).map(|j| (0..ring.r2len()).map(|idx| sk.s_eval[j][(idx / nn) * n + idx % n]).collect()).collect();
        let sxz: Vec<Vec<u64>> = (0..=L)
            .map(|j| {
                let pr = &ring.pr[j];
                (0..ring.r2len()).map(|idx| pr.mul(sz[j][idx], sk.s_eval[j][idx / n])).collect()
            })
            .collect();
        let k_z = KsKey::gen(ring, &sk, t, &sz, KeyShape::R2, seeds, b"z");
        let k_xz = KsKey::gen(ring, &sk, t, &sxz, KeyShape::R2, seeds, b"xz");
        let k_sigma = TRACE_STEPS.map(|st| {
            let tgt: Vec<Vec<u64>> = sk
                .s_eval
                .iter()
                .map(|s| {
                    let mut v = s.clone();
                    sigma_planes(&mut v, st, n);
                    v
                })
                .collect();
            KsKey::gen(ring, &sk, t, &tgt, KeyShape::R, seeds, format!("sigma{st}").as_bytes())
        });
        Self { ring, tm: TMod::new(t), keys: CtCtKeys { sk, k_z, k_xz, k_sigma } }
    }

    pub fn t(&self) -> u64 {
        self.tm.t
    }

    /// Encrypts `k` messages given in slot form `slots[kk][l][x]` (values taken modulo `t`).
    pub fn encrypt(&self, slots: &[i64], k: usize, seeds: &SeedSource) -> RVecCt {
        let ring = self.ring;
        let (n, rl, t) = (ring.n, ring.rlen(), self.t() as i64);
        assert_eq!(slots.len(), k * rl);
        let (seed_a, seed_e) = (seeds.draw(b"c127ctct/seed_a"), seeds.draw(b"c127ctct/seed_e"));
        let coeffs: Vec<Vec<i64>> = par_map(k, |kk| {
            let mut e = vec![0i64; rl];
            cbd1(&mut stream(ds::NOISE, &seed_e, b"c127ctct_e", &[kk as u64]), &mut e);
            let m = self.tm.encode(&slots[kk * rl..(kk + 1) * rl], n);
            m.iter().zip(&e).map(|(&m, &e)| m + t * e).collect()
        });
        let a = RVecCt::expand_a(ring, &seed_a, k);
        let b = (0..L)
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
                });
                b
            })
            .collect();
        RVecCt { k, b, a, seed_a: Some(seed_a) }
    }

    /// `left ⊛ right`: per `(prime, slot)` the `(2n x K) * (K x 2n)` product of `[b_u; a_u]` and `[b_v, a_v]`.
    pub fn tensor(&self, left: &RVecCt, right: &RVecCt) -> TensorCt {
        let ring = self.ring;
        let (n, rl, kdim) = (ring.n, ring.rlen(), left.k);
        assert_eq!(right.k, kdim);
        let (nn, n2) = (n * n, 2 * n);
        let mut c: [Vec<Vec<u64>>; 4] = std::array::from_fn(|_| vec![vec![0u64; ring.r2len()]; L]);
        let planes = par_map(L * DEG_W, |jl| {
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

    fn mod_down(&self, mut u: Vec<Vec<u64>>) -> Vec<Vec<u64>> {
        let ring = self.ring;
        let t = self.t();
        let pp = &ring.pr[L];
        let mut r = std::mem::take(&mut u[L]);
        ring.inv_r2(L, &mut r);
        let tinv = pp.ctx().to_mont(invmod(t % pp.p, pp.p));
        let w: Vec<i64> = par_map_slice(&r, |&v| pp.centered(pp.mul(v, tinv)));
        (0..L)
            .map(|j| {
                let pr = &ring.pr[j];
                let tm = pr.ctx().to_mont(t);
                let pinv = pr.ctx().to_mont(invmod(RNS_PRIMES[L] % pr.p, pr.p));
                let mut delta: Vec<u64> = par_map_slice(&w, |&wv| pr.mul(pr.from_i64(wv), tm));
                ring.fwd_r2(j, &mut delta);
                let mut v = std::mem::take(&mut u[j]);
                ring.par_zip2(&mut v, &delta, |d, s| *d = pr.mul(pr.sub(*d, s), pinv));
                v
            })
            .collect()
    }

    /// RNS digits `[c]_{q_i}` (centered) in the evaluation domain modulo every prime of `Q P`: `[i][j]`.
    fn mod_up(&self, c: &[Vec<u64>]) -> Vec<Vec<Vec<u64>>> {
        let ring = self.ring;
        (0..L)
            .map(|i| {
                let mut coef = c[i].clone();
                ring.inv_r2(i, &mut coef);
                let pri = &ring.pr[i];
                let digit: Vec<i64> = par_map_slice(&coef, |&v| pri.centered(v));
                (0..=L)
                    .map(|j| {
                        if j == i {
                            return c[i].clone();
                        }
                        let pr = &ring.pr[j];
                        let mut d: Vec<u64> = par_map_slice(&digit, |&v| pr.from_i64(v));
                        ring.fwd_r2(j, &mut d);
                        d
                    })
                    .collect()
            })
            .collect()
    }

    fn zero_qp(&self) -> [Vec<Vec<u64>>; 2] {
        std::array::from_fn(|_| vec![vec![0u64; self.ring.r2len()]; L + 1])
    }

    /// `u_0 += <sigma^rot(digits), b>`, `u_1 += <sigma^rot(digits), a>` modulo `Q P` (`rot` rotates slot planes,
    /// so digits decomposed once serve every automorphism of the same ciphertext).
    fn ks_accumulate(&self, digits: &[Vec<Vec<u64>>], rot: usize, key: &KsKey, u: &mut [Vec<Vec<u64>>; 2]) {
        let ring = self.ring;
        let n = ring.n;
        let rows_per = (4096 / n).max(1);
        let src_row = |row: usize| ((row / n + rot) % DEG_W) * n + row % n;
        for (i, di) in digits.iter().enumerate() {
            for (j, d) in di.iter().enumerate() {
                let pr = &ring.pr[j];
                let kb = &key.b[i][j];
                let a_r = (key.shape == KeyShape::R).then(|| {
                    let mut a = vec![0u64; ring.rlen()];
                    key.a_rows(ring, i, j, 0, &mut a);
                    a
                });
                let [u0, u1] = u;
                par_chunks_mut(&mut u0[j], n * rows_per, |cidx, dst| {
                    for (rr, drow) in dst.chunks_exact_mut(n).enumerate() {
                        let row = cidx * rows_per + rr;
                        let dr = &d[src_row(row) * n..(src_row(row) + 1) * n];
                        match key.shape {
                            KeyShape::R2 => {
                                for ((o, &dv), &kv) in drow.iter_mut().zip(dr).zip(&kb[row * n..(row + 1) * n]) {
                                    *o = pr.add(*o, pr.mul(dv, kv));
                                }
                            }
                            KeyShape::R => {
                                let kv = kb[row];
                                for (o, &dv) in drow.iter_mut().zip(dr) {
                                    *o = pr.add(*o, pr.mul(dv, kv));
                                }
                            }
                        }
                    }
                });
                par_chunks_mut(&mut u1[j], n * rows_per, |cidx, dst| {
                    let mut a = vec![0u64; n * rows_per];
                    if key.shape == KeyShape::R2 {
                        key.a_rows(ring, i, j, cidx * rows_per, &mut a[..dst.len()]);
                    }
                    for (rr, drow) in dst.chunks_exact_mut(n).enumerate() {
                        let row = cidx * rows_per + rr;
                        let dr = &d[src_row(row) * n..(src_row(row) + 1) * n];
                        match &a_r {
                            Some(ar) => {
                                let av = ar[row];
                                for (o, &dv) in drow.iter_mut().zip(dr) {
                                    *o = pr.add(*o, pr.mul(dv, av));
                                }
                            }
                            None => {
                                for ((o, &dv), &av) in drow.iter_mut().zip(dr).zip(&a[rr * n..(rr + 1) * n]) {
                                    *o = pr.add(*o, pr.mul(dv, av));
                                }
                            }
                        }
                    }
                });
            }
        }
    }

    fn mod_down_pair(&self, u: [Vec<Vec<u64>>; 2]) -> Ct2 {
        let [u0, u1] = u;
        Ct2 { d: [self.mod_down(u0), self.mod_down(u1)] }
    }

    /// `(v_0, v_1)` with `v_0 + v_1 s_X = c s' + t N (mod Q)` for the key's target `s'`.
    pub fn key_switch(&self, c: &[Vec<u64>], key: &KsKey) -> Ct2 {
        let mut u = self.zero_qp();
        self.ks_accumulate(&self.mod_up(c), 0, key, &mut u);
        self.mod_down_pair(u)
    }

    /// One `Switch_big` pass removing `c_2 s_Z` and `c_3 s_X s_Z`: both inner products share one `ModDown`.
    pub fn relinearize(&self, tc: TensorCt) -> Ct2 {
        let mut u = self.zero_qp();
        self.ks_accumulate(&self.mod_up(&tc.c[2]), 0, &self.keys.k_z, &mut u);
        self.ks_accumulate(&self.mod_up(&tc.c[3]), 0, &self.keys.k_xz, &mut u);
        let [c0, c1, _, _] = tc.c;
        let mut out = Ct2 { d: [c0, c1] };
        out.add_assign(self.ring, &self.mod_down_pair(u));
        out
    }

    fn sigma_key(&self, step: usize) -> &KsKey {
        let ki = TRACE_STEPS.iter().position(|&s| s == step).expect("no key for this automorphism");
        &self.keys.k_sigma[ki]
    }

    fn rotated(&self, d: &[Vec<u64>], step: usize) -> Vec<Vec<u64>> {
        let nn = self.ring.n * self.ring.n;
        d.iter()
            .map(|v| {
                let mut v = v.clone();
                sigma_planes(&mut v, step, nn);
                v
            })
            .collect()
    }

    /// `ct + sum_{s in steps} sigma^s(ct)`: one `ModUp` of `d_1` (hoisted across the automorphisms) and one
    /// `ModDown` of the summed inner products.
    pub fn add_automorphisms(&self, ct: &Ct2, steps: &[usize]) -> Ct2 {
        let digits = self.mod_up(&ct.d[1]);
        let mut u = self.zero_qp();
        for &st in steps {
            self.ks_accumulate(&digits, st, self.sigma_key(st), &mut u);
        }
        let mut out = ct.clone();
        for &st in steps {
            let r = Ct2 { d: [self.rotated(&ct.d[0], st), vec![vec![0u64; self.ring.r2len()]; L]] };
            out.add_assign(self.ring, &r);
        }
        out.add_assign(self.ring, &self.mod_down_pair(u));
        out
    }

    /// `Tr_{O_W / Z}` applied slotwise, `(1 + s^9)(1 + s^3 + s^6)(1 + s + s^2)`: every slot ends up holding the
    /// sum of all 18. Three hoisted key-switch passes.
    pub fn trace_w(&self, ct: &Ct2) -> Ct2 {
        let acc = self.add_automorphisms(ct, &[9]);
        let acc = self.add_automorphisms(&acc, &[3, 6]);
        self.add_automorphisms(&acc, &[1, 2])
    }

    /// The first `r` `Z`-coefficients of `d_0 + d_1 s_X` as `r` left-operand ciphertexts.
    pub fn extract_left(&self, ct: &Ct2, r: usize) -> RVecCt {
        let ring = self.ring;
        let (n, rl) = (ring.n, ring.rlen());
        assert!(r <= n);
        let mut parts: [Vec<Vec<u64>>; 2] = std::array::from_fn(|_| Vec::with_capacity(L));
        for (pi, comp) in ct.d.iter().enumerate() {
            for (j, cj) in comp.iter().enumerate() {
                let mut zc = cj.clone();
                ring.pr[j].ntt_rows(&mut zc, true);
                let mut out = vec![0u64; r * rl];
                par_chunks_mut(&mut out, rl, |zz, dst| {
                    for (row, d) in dst.iter_mut().enumerate() {
                        *d = zc[row * n + zz];
                    }
                });
                parts[pi].push(out);
            }
        }
        let [b, a] = parts;
        RVecCt { k: r, b, a, seed_a: None }
    }

    /// Decrypts a 2- or 4-component `R2` ciphertext: slot values `[l][x][z]` and `log2 max|noise + message|`.
    pub fn decrypt_r2(&self, comps: &[&Vec<Vec<u64>>]) -> (Vec<i64>, f64) {
        let ring = self.ring;
        let (n, nn) = (ring.n, ring.n * ring.n);
        assert!(comps.len() == 2 || comps.len() == 4);
        let res: Vec<Vec<u64>> = (0..L)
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
        let res: Vec<Vec<u64>> = (0..L)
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
        let (q0, q1) = (RNS_PRIMES[0], RNS_PRIMES[1]);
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

    /// Worst-case `log2 |.|_inf` of the integer behind each decryption: after stage 1, relinearization,
    /// trace, and stage 2 (`|e| <= 1`, centered messages `<= t / 2`, digits `<= q_i / 2`).
    pub fn lora_noise_bound_log2(&self, sh: &LoraShape) -> [f64; 4] {
        let ring = self.ring;
        let (t, n, g) = (self.t() as f64, ring.n as f64, ring.gamma_w as f64);
        let qmax = RNS_PRIMES[..L].iter().copied().max().unwrap() as f64;
        let p = RNS_PRIMES[L] as f64;
        let fresh = 1.5 * t;
        let b1 = sh.k1 as f64 * g * fresh * fresh;
        let ks = |exp: f64| t * (L as f64 * (qmax / 2.0) * exp * g / p + 0.5 + 0.5 * n * g);
        let (ks_r2, ks_r) = (ks(n * n), ks(n));
        let b_relin = b1 + 2.0 * ks_r2;
        let c1 = 2.0 * b_relin + ks_r;
        let c2 = 3.0 * c1 + 2.0 * ks_r;
        let c3 = 3.0 * c2 + 2.0 * ks_r;
        let b2 = sh.r as f64 * g * c3 * fresh;
        [b1.log2(), b_relin.log2(), c3.log2(), b2.log2()]
    }

    /// Stage 1, relinearize, trace, re-layout, stage 2. The returned tensor decrypts to `X A B mod t`.
    pub fn lora_forward(&self, ct_x: &RVecCt, ct_a: &RVecCt, ct_b: &RVecCt, sh: &LoraShape) -> TensorCt {
        let bound = self.lora_noise_bound_log2(sh)[3];
        assert!(bound < (self.ring.q_data() as f64).log2() - 1.0, "worst-case noise 2^{bound:.1} exceeds Q / 2");
        let xa = self.relinearize(self.tensor(ct_x, ct_a));
        let xa = self.trace_w(&xa);
        let left = self.extract_left(&xa, sh.r);
        self.tensor(&left, ct_b)
    }
}

/// `out[i][j] = sum_k lm[i][k] rm[j][k] mod p` (Montgomery inputs and output; `lm`, `rm` row-major over `k`).
fn mod_gemm_abt(pr: &PrimeRing, lm: &[u64], rm: &[u64], rows: usize, cols: usize, kdim: usize, out: &mut [u64]) {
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

    #[test]
    fn ct_x_ct_tensor_relin_trace_and_lora_are_exact() {
        let ring = C127Ring::new(16);
        let seeds = SeedSource::FixedForBenchmark(b"c127-ctct-test");
        let sh = LoraShape::new(ring.n, 10, 50, 4, 70);
        let mut s = 0x1234_5678u64;
        let (x, a, b) = (rnd_i8(&mut s, sh.t_tok * sh.k_in), rnd_i8(&mut s, sh.k_in * sh.r), rnd_i8(&mut s, sh.r * sh.n_out));
        let xa: Vec<i64> = (0..sh.t_tok * sh.r)
            .map(|i| (0..sh.k_in).map(|k| x[(i / sh.r) * sh.k_in + k] as i64 * a[k * sh.r + i % sh.r] as i64).sum())
            .collect();
        let want: Vec<i64> = (0..sh.t_tok * sh.n_out)
            .map(|i| (0..sh.r).map(|j| xa[(i / sh.n_out) * sh.r + j] * b[j * sh.n_out + i % sh.n_out] as i64).sum())
            .collect();
        let mut per_t = Vec::new();
        for &t in &T_PRIMES {
            let fhe = C127CtCt::keygen(&ring, t, &seeds);
            let ct_x = fhe.encrypt(&fhe.encode_x(&x, &sh), sh.k1, &seeds);
            let ct_a = fhe.encrypt(&fhe.encode_a(&a, &sh), sh.k1, &seeds);
            let ct_b = fhe.encrypt(&fhe.encode_b(&b, &sh), sh.r, &seeds);
            assert_eq!(RVecCt::expand_a(&ring, ct_x.seed_a.as_ref().unwrap(), sh.k1), ct_x.a);
            let (dx, _) = fhe.decrypt_rvec(&ct_x);
            let tt = t as i64;
            assert!(dx.iter().zip(fhe.encode_x(&x, &sh)).all(|(&g, w)| (g - w).rem_euclid(tt) == 0));

            // Stage 1: slot `l` of the tensor holds the partial product over inner block `l`.
            let tc = fhe.tensor(&ct_x, &ct_a);
            let (p1, _) = fhe.decrypt_r2(&[&tc.c[0], &tc.c[1], &tc.c[2], &tc.c[3]]);
            let n = ring.n;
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
            // #tooth: dropping `c_3` (the `a_u ⊛ a_v` trace) breaks decryption.
            let zero = vec![vec![0u64; ring.r2len()]; L];
            let (bad, _) = fhe.decrypt_r2(&[&tc.c[0], &tc.c[1], &tc.c[2], &zero]);
            assert_ne!(bad, p1);

            let rl = fhe.relinearize(tc);
            let (p2, _) = fhe.decrypt_r2(&[&rl.d[0], &rl.d[1]]);
            assert_eq!(p2, p1, "relinearization changed the plaintext");
            let tr = fhe.trace_w(&rl);
            let (p3, _) = fhe.decrypt_r2(&[&tr.d[0], &tr.d[1]]);
            for l in 0..DEG_W {
                for tok in 0..sh.t_tok {
                    for j in 0..sh.r {
                        assert_eq!((p3[(l * n + tok) * n + j] - xa[tok * sh.r + j]).rem_euclid(tt), 0, "trace slot {l}");
                    }
                }
            }
            let out = fhe.lora_forward(&ct_x, &ct_a, &ct_b, &sh);
            let (slots, noise) = fhe.decrypt_r2(&[&out.c[0], &out.c[1], &out.c[2], &out.c[3]]);
            let bound = fhe.lora_noise_bound_log2(&sh);
            assert!(noise <= bound[3], "measured 2^{noise:.1} above worst-case 2^{:.1}", bound[3]);
            per_t.push(fhe.decode_out(&slots, &sh));

            // #tooth: a different secret key decrypts to garbage.
            let other = C127CtCt::keygen(&ring, t, &SeedSource::FixedForBenchmark(b"other-key"));
            let (wrong, _) = other.decrypt_r2(&[&out.c[0], &out.c[1], &out.c[2], &out.c[3]]);
            assert_ne!(other.decode_out(&wrong, &sh), per_t[per_t.len() - 1]);
        }
        assert_eq!(crt_t(&per_t[0], &per_t[1]), want, "CRT of the two plaintext moduli must equal X A B exactly");
    }
}
