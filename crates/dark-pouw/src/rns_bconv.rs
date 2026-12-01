// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Fast RNS basis conversion with a centred lift, the reference for the GPU kernels `bconv.comp` (64-bit words)
//! and `bconv_i8.comp` (byte-sliced packed int8 dot products).
//!
//! From residues `x_i` modulo `q_0 .. q_{alpha-1}` (product `Q`, `q̂_i = Q / q_i`) to residues modulo
//! `p_0 .. p_{beta-1}`:
//!
//! ```text
//!   c_i = centred_{q_i}(x_i q̂_i^{-1} mod q_i)  in  (-q_i / 2, q_i / 2]
//!   y_j = sum_i c_i (q̂_i mod p_j)  mod p_j
//! ```
//!
//! `y_j` is congruent to `x + e Q` for a small integer `e` (the usual fast conversion: it is not the exact CRT
//! value). With `alpha = 1` it is `centred_{q_0}(x) mod p_j`, the digit extension of C127's `ModUp`
//! (`C127CtCt::mod_up`); [`Bconv::matches_c127_digit_extension`] checks that.
//!
//! The kernels use the offset form `c'_i = (x_i q̂_i^{-1} + h_i) mod q_i` in `[0, q_i)` with
//! `h_i = (q_i - 1) / 2`, so `c_i = c'_i - h_i` and `y_j = sum_i c'_i M_ij - H_j` with `H_j = sum_i h_i M_ij`.
//! The sum of products is one GEMM-shaped contraction over `alpha` of non-negative words, which is what the
//! int8 path byte-slices. `lean/Hfhss/RnsBconvBytes.lean` states the arithmetic it rests on.
//!
//! Residues here are canonical integers (not Montgomery form).

/// Largest number of source primes the kernels accept: the offset sum `sum_i c'_i M'_ij` must stay below
/// `p_j 2^64` for one Montgomery reduction (primes below `2^55`: `alpha 2^55 <= 2^61`), and one invocation keeps its `c'` words in
/// 32 KiB of workgroup memory.
pub const MAX_ALPHA: usize = 64;

fn mulmod(a: u64, b: u64, m: u64) -> u64 {
    ((a as u128 * b as u128) % m as u128) as u64
}

fn powmod(mut a: u64, mut e: u64, m: u64) -> u64 {
    let mut r = 1u64 % m;
    a %= m;
    while e > 0 {
        if e & 1 == 1 {
            r = mulmod(r, a, m);
        }
        a = mulmod(a, a, m);
        e >>= 1;
    }
    r
}

/// Deterministic Miller-Rabin for 64-bit integers.
pub fn is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    for p in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        if n % p == 0 {
            return n == p;
        }
    }
    let (mut d, mut s) = (n - 1, 0);
    while d % 2 == 0 {
        d /= 2;
        s += 1;
    }
    'witness: for a in [2u64, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37] {
        let mut x = powmod(a, d, n);
        if x == 1 || x == n - 1 {
            continue;
        }
        for _ in 1..s {
            x = mulmod(x, x, n);
            if x == n - 1 {
                continue 'witness;
            }
        }
        return false;
    }
    true
}

/// The `count` largest primes below `2^bits`, descending.
pub fn primes_below(bits: u32, count: usize) -> Vec<u64> {
    let mut out = Vec::with_capacity(count);
    let mut c = (1u64 << bits) - 1;
    while out.len() < count {
        if is_prime(c) {
            out.push(c);
        }
        c -= 2;
    }
    out
}

/// `-m^{-1} mod 2^64` for odd `m`.
fn neg_inv64(m: u64) -> u64 {
    let mut inv = 1u64;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(m.wrapping_mul(inv)));
    }
    inv.wrapping_neg()
}

fn to_mont(a: u64, m: u64) -> u64 {
    (((a as u128) << 64) % m as u128) as u64
}

/// A basis conversion `q -> p` and its device tables.
pub struct Bconv {
    pub q: Vec<u64>,
    pub p: Vec<u64>,
    /// `q̂_i^{-1} mod q_i`.
    qhat_inv: Vec<u64>,
    /// `M_ij = q̂_i mod p_j`, `[j][i]`.
    m: Vec<Vec<u64>>,
}

impl Bconv {
    pub fn new(q: &[u64], p: &[u64]) -> Self {
        assert!(!q.is_empty() && q.len() <= MAX_ALPHA && !p.is_empty());
        for &x in q.iter().chain(p) {
            assert!(x % 2 == 1 && x < 1 << 55 && is_prime(x), "{x} is not an odd prime below 2^55");
        }
        let qhat_mod = |i: usize, m: u64| q.iter().enumerate().filter(|&(k, _)| k != i).fold(1u64 % m, |acc, (_, &qk)| mulmod(acc, qk, m));
        let qhat_inv = (0..q.len()).map(|i| powmod(qhat_mod(i, q[i]), q[i] - 2, q[i])).collect();
        let m = p.iter().map(|&pj| (0..q.len()).map(|i| qhat_mod(i, pj)).collect()).collect();
        Self { q: q.to_vec(), p: p.to_vec(), qhat_inv, m }
    }

    pub fn alpha(&self) -> usize {
        self.q.len()
    }

    pub fn beta(&self) -> usize {
        self.p.len()
    }

    /// `x`: `alpha` limbs of `npts` canonical residues, limb-major. Returns `beta` limbs, limb-major.
    pub fn convert(&self, x: &[u64], npts: usize) -> Vec<u64> {
        assert_eq!(x.len(), self.alpha() * npts);
        let mut y = vec![0u64; self.beta() * npts];
        for g in 0..npts {
            let c: Vec<i128> = (0..self.alpha())
                .map(|i| {
                    let qi = self.q[i];
                    let v = mulmod(x[i * npts + g], self.qhat_inv[i], qi);
                    if v <= (qi - 1) / 2 { v as i128 } else { v as i128 - qi as i128 }
                })
                .collect();
            for j in 0..self.beta() {
                let s: i128 = c.iter().zip(&self.m[j]).map(|(&ci, &mij)| ci * mij as i128).sum();
                y[j * npts + g] = s.rem_euclid(self.p[j] as i128) as u64;
            }
        }
        y
    }

    /// Word offsets in [`Self::table`]: per source prime `(q, -q^{-1} mod 2^64, q̂^{-1} 2^64 mod q, h)` from 0,
    /// per target prime `(p, -p^{-1} mod 2^64, H)` from `4 alpha`, then `M'_ij = M_ij 2^64 mod p_j` as `[j][i]`.
    pub fn table(&self) -> Vec<u64> {
        let (a, b) = (self.alpha(), self.beta());
        let mut t = Vec::with_capacity(4 * a + 3 * b + a * b);
        for i in 0..a {
            let qi = self.q[i];
            t.extend([qi, neg_inv64(qi), to_mont(self.qhat_inv[i], qi), (qi - 1) / 2]);
        }
        for j in 0..b {
            let pj = self.p[j];
            let h = (0..a).fold(0u64, |acc, i| (acc + mulmod((self.q[i] - 1) / 2, self.m[j][i], pj)) % pj);
            t.extend([pj, neg_inv64(pj), h]);
        }
        for j in 0..b {
            t.extend(self.m[j].iter().map(|&mij| to_mont(mij, self.p[j])));
        }
        t
    }

    /// The bytes of `M'_ij` packed for the int8 kernel: word `[j][v][k]` holds byte `v` of `M'_{4k+t, j}` in
    /// byte `t` (zero past `alpha`), `k < ceil(alpha / 4)`.
    pub fn byte_table(&self) -> Vec<u32> {
        let (a, b, a4) = (self.alpha(), self.beta(), self.alpha().div_ceil(4));
        let t = self.table();
        let mp = |i: usize, j: usize| if i < a { t[4 * a + 3 * b + j * a + i] } else { 0 };
        let mut w = vec![0u32; b * 7 * a4];
        for j in 0..b {
            for v in 0..7 {
                for k in 0..a4 {
                    w[(j * 7 + v) * a4 + k] = (0..4).fold(0u32, |acc, tt| acc | (((mp(4 * k + tt, j) >> (8 * v)) & 0xFF) as u32) << (8 * tt));
                }
            }
        }
        w
    }

    /// With `alpha = 1`, the conversion is C127's `ModUp` digit extension (`centred_{q_0}(x) mod p_j`), on
    /// canonical residues. Checks that on `x` against `PrimeRing::centered` / `from_i64` of the scheme's primes.
    pub fn matches_c127_digit_extension(ring: &crate::c127_ctct_lora::C127Ring, i: usize, x: &[u64]) -> bool {
        let targets: Vec<usize> = (0..ring.l).chain(ring.specials.iter().copied()).filter(|&j| j != i).collect();
        let bc = Self::new(&[ring.pr[i].p], &targets.iter().map(|&j| ring.pr[j].p).collect::<Vec<_>>());
        let y = bc.convert(x, x.len());
        let pri = &ring.pr[i];
        targets.iter().enumerate().all(|(t, &j)| {
            let prj = &ring.pr[j];
            x.iter().enumerate().all(|(g, &v)| {
                let c = pri.centered(pri.ctx().to_mont(v));
                prj.ctx().from_mont(prj.from_i64(c)) == y[t * x.len() + g]
            })
        })
    }
}
