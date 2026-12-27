// SPDX-License-Identifier: AGPL-3.0-or-later
//! Portable Shoup-multiplier negacyclic NTT (`Ntt62`) and radix-2 evaluation (`Fft62`) over
//! `Z_q` (`q < 2^62`), ported self-contained from `pqtr-arith/src/zq62.rs`.
//!
//! Zero `std`, zero `unsafe`, bit-identical to `pqtr-arith::zq62`.

use super::alloc::vec;
use super::alloc::vec::Vec;

/// `x - m` if `x >= m`, else `x`, without a branch on `x`.
#[inline(always)]
pub const fn csub(x: u64, m: u64) -> u64 {
    let (diff, borrow) = x.overflowing_sub(m);
    let keep = (borrow as u64).wrapping_neg();
    (x & keep) | (diff & !keep)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Zq62 {
    pub q: u64,
    pub two_q: u64,
    bits: u32,
    mu: u128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Factor {
    pub w: u64,
    pub shoup: u64,
}

impl Zq62 {
    pub const fn new(q: u64) -> Self {
        assert!(q > 2 && q < (1u64 << 62) && q & 1 == 1);
        let bits = 64 - q.leading_zeros();
        Self {
            q,
            two_q: 2 * q,
            bits,
            mu: (1u128 << (2 * bits)) / q as u128,
        }
    }

    pub const fn factor(self, w: u64) -> Factor {
        assert!(w < self.q);
        Factor {
            w,
            shoup: (((w as u128) << 64) / self.q as u128) as u64,
        }
    }

    #[inline(always)]
    pub const fn mul_lazy(self, f: Factor, y: u64) -> u64 {
        let hi = ((f.shoup as u128 * y as u128) >> 64) as u64;
        f.w.wrapping_mul(y).wrapping_sub(hi.wrapping_mul(self.q))
    }

    #[inline(always)]
    pub const fn mul_fixed(self, f: Factor, y: u64) -> u64 {
        csub(self.mul_lazy(f, y), self.q)
    }

    #[inline(always)]
    pub const fn reduce_wide(self, x: u128) -> u64 {
        let s = self.bits;
        let q_hat = ((x >> (s - 2)) * self.mu) >> (s + 2);
        let r = (x - q_hat * self.q as u128) as u64;
        csub(csub(r, self.q), self.q)
    }

    #[inline(always)]
    pub const fn mul(self, a: u64, b: u64) -> u64 {
        self.reduce_wide(a as u128 * b as u128)
    }

    pub const fn pow_public(self, mut base: u64, mut exp: u64) -> u64 {
        let mut acc = 1 % self.q;
        while exp != 0 {
            if exp & 1 == 1 {
                acc = self.mul(acc, base);
            }
            base = self.mul(base, base);
            exp >>= 1;
        }
        acc
    }

    pub const fn inv_public(self, a: u64) -> u64 {
        self.pow_public(a, self.q - 2)
    }

    #[inline(always)]
    const fn normalize4(self, x: u64) -> u64 {
        csub(csub(x, self.two_q), self.q)
    }
}

fn split(table: Vec<Factor>) -> (Vec<u64>, Vec<u64>) {
    table.into_iter().map(|f| (f.w, f.shoup)).unzip()
}

pub(crate) fn bit_reverse<T>(a: &mut [T]) {
    let n = a.len();
    debug_assert!(n.is_power_of_two());
    let shift = usize::BITS - n.trailing_zeros();
    for i in 0..n {
        let j = i.reverse_bits() >> shift;
        if i < j {
            a.swap(i, j);
        }
    }
}

/// Negacyclic NTT of `Z_q[X]/(X^d + 1)` for a power of two `d`.
#[derive(Clone, Debug)]
pub struct Ntt62 {
    zq: Zq62,
    d: usize,
    zw: Vec<u64>,
    zs: Vec<u64>,
    zw_inv: Vec<u64>,
    zs_inv: Vec<u64>,
    inv_d: Factor,
}

impl Ntt62 {
    pub fn new(q: u64, d: usize, psi: u64) -> Self {
        let zq = Zq62::new(q);
        assert!(d.is_power_of_two() && d >= 2);
        assert!(
            zq.pow_public(psi, d as u64) == q - 1,
            "psi is a primitive 2d-th root"
        );
        let log_d = d.trailing_zeros();
        let mut pows = Vec::with_capacity(d);
        let mut cur = 1u64;
        for _ in 0..d {
            pows.push(cur);
            cur = zq.mul(cur, psi);
        }
        let at = |k: usize| pows[k.reverse_bits() >> (usize::BITS - log_d)];
        let (zw, zs) = split((0..d).map(|k| zq.factor(at(k))).collect());
        let (zw_inv, zs_inv) = split((0..d).map(|k| zq.factor(zq.inv_public(at(k)))).collect());
        Self {
            zq,
            d,
            zw,
            zs,
            zw_inv,
            zs_inv,
            inv_d: zq.factor(zq.inv_public(d as u64 % q)),
        }
    }

    pub fn forward(&self, a: &mut [u64]) {
        assert_eq!(a.len(), self.d);
        let zq = self.zq;
        let (mut k, mut len) = (1usize, self.d / 2);
        while len >= 1 {
            for block in a.chunks_exact_mut(2 * len) {
                let zeta = Factor {
                    w: self.zw[k],
                    shoup: self.zs[k],
                };
                k += 1;
                let (lo, hi) = block.split_at_mut(len);
                for (x, y) in lo.iter_mut().zip(hi) {
                    let u = csub(*x, zq.two_q);
                    let t = zq.mul_lazy(zeta, *y);
                    *x = u + t;
                    *y = u + zq.two_q - t;
                }
            }
            len >>= 1;
        }
        for x in a {
            *x = zq.normalize4(*x);
        }
    }

    pub fn inverse(&self, a: &mut [u64]) {
        assert_eq!(a.len(), self.d);
        let zq = self.zq;
        let mut len = 1usize;
        while len < self.d {
            for (k, block) in (self.d / (2 * len)..).zip(a.chunks_exact_mut(2 * len)) {
                let zeta = Factor {
                    w: self.zw_inv[k],
                    shoup: self.zs_inv[k],
                };
                let (lo, hi) = block.split_at_mut(len);
                for (x, y) in lo.iter_mut().zip(hi) {
                    let (u, v) = (*x, *y);
                    *x = csub(u + v, zq.two_q);
                    *y = zq.mul_lazy(zeta, u + zq.two_q - v);
                }
            }
            len <<= 1;
        }
        for x in a {
            *x = zq.mul_fixed(self.inv_d, *x);
        }
    }
}

/// Radix-2 evaluation of a polynomial at all powers of `omega` (order `n`).
#[derive(Clone, Debug)]
pub struct Fft62 {
    zq: Zq62,
    n: usize,
    lw: Vec<u64>,
    ls: Vec<u64>,
}

impl Fft62 {
    pub fn new(q: u64, n: usize, omega: u64) -> Self {
        let zq = Zq62::new(q);
        assert!(n.is_power_of_two() && n >= 2);
        assert!(
            zq.pow_public(omega, n as u64 / 2) == q - 1,
            "omega is a primitive n-th root"
        );
        let mut pows = Vec::with_capacity(n / 2);
        let mut cur = 1u64;
        for _ in 0..n / 2 {
            pows.push(cur);
            cur = zq.mul(cur, omega);
        }
        let mut layers = vec![Factor::default(); n];
        let mut len = 1;
        while len < n {
            for j in 0..len {
                layers[len + j] = zq.factor(pows[j * (n / (2 * len))]);
            }
            len <<= 1;
        }
        let (lw, ls) = split(layers);
        Self { zq, n, lw, ls }
    }

    pub fn n(&self) -> usize {
        self.n
    }

    pub fn evaluate(&self, a: &mut [u64]) {
        assert_eq!(a.len(), self.n);
        bit_reverse(a);
        let zq = self.zq;
        let mut len = 1usize;
        while len < self.n {
            let (tw, ts) = (&self.lw[len..2 * len], &self.ls[len..2 * len]);
            for block in a.chunks_exact_mut(2 * len) {
                let (lo, hi) = block.split_at_mut(len);
                for (((x, y), &w), &shoup) in lo.iter_mut().zip(hi).zip(tw).zip(ts) {
                    let w = Factor { w, shoup };
                    let u = csub(*x, zq.two_q);
                    let t = zq.mul_lazy(w, *y);
                    *x = u + t;
                    *y = u + zq.two_q - t;
                }
            }
            len <<= 1;
        }
        for x in a {
            *x = zq.normalize4(*x);
        }
    }
}
