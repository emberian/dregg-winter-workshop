// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Division-free exact reduction modulo a constant `q < 2^48` (Barrett, HAC 14.42).
//!
//! With `k = bitlen(q)` and `mu = floor(2^(2k) / q)`, every `x < 2^(2k)` reduces with one
//! `u64 x u64 -> u128` multiply, one multiply-low and at most two conditional subtractions.

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Barrett {
    q: u64,
    mu: u64,
    k: u32,
}

impl Barrett {
    pub const fn new(q: u64) -> Self {
        assert!(q > 1 && q < (1u64 << 48));
        let k = 64 - q.leading_zeros();
        let mu = ((1u128 << (2 * k)) / q as u128) as u64;
        Self { q, mu, k }
    }

    pub const fn modulus(&self) -> u64 {
        self.q
    }

    /// Largest `|x|` accepted by [`Self::reduce_u128`] / [`Self::reduce_i128`] is `2^(2k) - 1`.
    pub const fn input_bits(&self) -> u32 {
        2 * self.k
    }

    /// Barrett quotient estimate's remainder, in `[0, 3q)`.
    #[inline(always)]
    pub const fn raw_remainder(&self, x: u128) -> u64 {
        debug_assert!(x >> (2 * self.k) == 0);
        let q1 = (x >> (self.k - 1)) as u64;
        let q3 = ((q1 as u128 * self.mu as u128) >> (self.k + 1)) as u64;
        (x as u64).wrapping_sub(q3.wrapping_mul(self.q))
    }

    #[inline(always)]
    pub const fn reduce_u128(&self, x: u128) -> u64 {
        let mut r = self.raw_remainder(x);
        r = if r >= self.q { r - self.q } else { r };
        if r >= self.q { r - self.q } else { r }
    }

    /// `x mod q` in `[0, q)` for `|x| < 2^(2k)`.
    #[inline(always)]
    pub const fn reduce_i128(&self, x: i128) -> u64 {
        let r = self.reduce_u128(x.unsigned_abs());
        if x < 0 && r != 0 { self.q - r } else { r }
    }

    #[inline(always)]
    pub const fn reduce_i64(&self, x: i64) -> u64 {
        self.reduce_i128(x as i128)
    }
}
