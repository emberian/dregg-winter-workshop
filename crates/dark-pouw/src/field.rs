// SPDX-License-Identifier: Apache-2.0 OR MIT
//! All-prime 8-bit Ozaki-II moduli (`PRIMES18` for `p61` up to `K <= 8192`; `PRIMES9_Q28` for
//! `q28` up to `K <= 4096`), constant-time Barrett reduction, and `GL_r(F_p)` invertibility test.

/// The 18 largest primes `< 256`. Every plane is a true prime field `GF(p_t)` with zero
/// non-trivial zero divisors (`prod = 2^137.711 > 2 * 8192 * ((p61 - 1) / 2)^2`).
pub const PRIMES18: [u32; 18] = [
    251, 241, 239, 233, 229, 227, 223, 211, 199, 197, 193, 191, 181, 179, 173, 167, 163, 157,
];
pub const NUM_PLANES: usize = PRIMES18.len();
pub const P_MIN: u32 = 157;

/// 9-prime basis covering `Q28 = 268,435,399` centered GEMMs up to `K = 4096` (`2^70.47 > 2^67`).
pub const PRIMES9_Q28: [u32; 9] = [251, 241, 239, 233, 229, 227, 223, 211, 199];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Prime {
    pub p: u32,
    mu: u64,
}

impl Prime {
    pub const fn new(p: u32) -> Self {
        Self { p, mu: (1u64 << 32) / (p as u64) }
    }

    /// Exact `x mod p` for all `x: u32`.
    #[inline(always)]
    pub fn red(&self, x: u32) -> u32 {
        let q = (((x as u64) * self.mu) >> 32) as u32;
        let r = x.wrapping_sub(q.wrapping_mul(self.p));
        if r >= self.p { r - self.p } else { r }
    }

    #[inline(always)]
    pub fn add(&self, a: u32, b: u32) -> u32 {
        let s = a + b;
        if s >= self.p { s - self.p } else { s }
    }

    #[inline(always)]
    pub fn sub(&self, a: u32, b: u32) -> u32 {
        if a >= b { a - b } else { a + self.p - b }
    }

    #[inline(always)]
    pub fn mul(&self, a: u32, b: u32) -> u32 {
        self.red(a * b)
    }

    pub fn pow(&self, mut b: u32, mut e: u32) -> u32 {
        let mut acc = 1u32;
        b = self.red(b);
        while e > 0 {
            if e & 1 == 1 {
                acc = self.mul(acc, b);
            }
            b = self.mul(b, b);
            e >>= 1;
        }
        acc
    }

    #[inline]
    pub fn inv(&self, a: u32) -> u32 {
        let rem = self.red(a);
        assert!(rem != 0, "zero is not invertible in GF(p)");
        self.pow(rem, self.p - 2)
    }

    #[inline(always)]
    pub fn from_i64(&self, x: i64) -> u32 {
        x.rem_euclid(self.p as i64) as u32
    }
}

pub fn is_prime_u32(p: u32) -> bool {
    p >= 2 && (2..p).take_while(|d| d * d <= p).all(|d| p % d != 0)
}

/// Fast Gaussian elimination check for `m in GL_r(GF(p))` (`m` row-major `r x r`, entries `< p`).
pub fn is_invertible(m: &[u32], r: usize, f: &Prime) -> bool {
    assert_eq!(m.len(), r * r);
    let mut a: Vec<u32> = m.to_vec();
    let p = f.p;
    for col in 0..r {
        let Some(piv) = (col..r).find(|&row| f.red(a[row * r + col]) != 0) else {
            return false;
        };
        if piv != col {
            for k in col..r {
                a.swap(piv * r + k, col * r + k);
            }
        }
        let piv_val = f.red(a[col * r + col]);
        a[col * r + col] = piv_val;
        for k in (col + 1)..r {
            a[col * r + k] = f.red(a[col * r + k]);
        }
        let inv = f.inv(piv_val);
        let p_minus_piv_inv = p - inv;
        let (head, tail) = a.split_at_mut((col + 1) * r);
        let piv_tail = &head[col * r + col + 1..(col + 1) * r];
        for row_slice in tail.chunks_exact_mut(r) {
            let entry = f.red(row_slice[col]);
            if entry == 0 {
                continue;
            }
            let neg_factor = f.mul(entry, p_minus_piv_inv);
            // Disjoint `noalias` slice zip unlocks 8-wide AVX2 `vpmulld + vpaddd` with 0 Barrett steps.
            for (dst, &src) in row_slice[col + 1..].iter_mut().zip(piv_tail) {
                *dst += neg_factor * src;
            }
        }
    }
    true
}
