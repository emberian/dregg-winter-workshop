// SPDX-License-Identifier: AGPL-3.0-or-later
//! Constant-time modular arithmetic over `Z_q` (`2^50 < q < 2^62`) via 128-bit Barrett reduction.
//!
//! Ported self-contained from `pqtr-c1/src/field.rs` (`no_std`/`alloc`-only, `#![forbid(unsafe_code)]`).
//! No hardware `/` or `%` instruction is executed on field elements outside one-time public
//! [`ModCtx::new`] initialization.

use super::alloc::vec;
use super::alloc::vec::Vec;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ModCtx {
    pub q: u64,
    pub q_bits: u32,
    barrett_mu: u128,
}

#[inline]
pub(crate) const fn ct_sub_q(x: u64, q: u64) -> u64 {
    let (diff, borrow) = x.overflowing_sub(q);
    let mask = (borrow as u64).wrapping_neg();
    (x & mask) | (diff & !mask)
}

impl ModCtx {
    pub const fn new(q: u64) -> Self {
        assert!(q > (1u64 << 50) && q < (1u64 << 62) && (q & 1) == 1);
        Self::of(q)
    }

    const fn of(q: u64) -> Self {
        let q_bits = 64 - q.leading_zeros();
        let barrett_mu = (1u128 << (2 * q_bits)) / (q as u128);
        Self {
            q,
            q_bits,
            barrett_mu,
        }
    }

    #[inline]
    pub const fn add(self, a: u64, b: u64) -> u64 {
        ct_sub_q(a + b, self.q)
    }

    #[inline]
    pub const fn sub(self, a: u64, b: u64) -> u64 {
        let (diff, borrow) = a.overflowing_sub(b);
        let mask = (borrow as u64).wrapping_neg();
        diff.wrapping_add(self.q & mask)
    }

    #[inline]
    pub const fn neg(self, a: u64) -> u64 {
        let nz = ((a != 0) as u64).wrapping_neg();
        self.q.wrapping_sub(a) & nz
    }

    /// Constant-time 128-bit Barrett reduction for `x < q^2 < 2^(2 * q_bits)`.
    #[inline]
    pub const fn reduce_u128(self, x: u128) -> u64 {
        let s = self.q_bits;
        let x_hi = x >> (s - 2);
        let q_hat = (x_hi * self.barrett_mu) >> (s + 2);
        let r = (x - q_hat * (self.q as u128)) as u64;
        ct_sub_q(ct_sub_q(r, self.q), self.q)
    }

    #[inline]
    pub const fn reduce_u64(self, x: u64) -> u64 {
        self.reduce_u128(x as u128)
    }

    #[inline]
    pub const fn mul(self, a: u64, b: u64) -> u64 {
        self.reduce_u128((a as u128) * (b as u128))
    }

    /// Constant-time modular exponentiation `base^exp mod q` scanning all `bits` bits of `exp`.
    #[inline]
    pub const fn pow_ct(self, mut base: u64, exp: u64, bits: u32) -> u64 {
        let mut acc = 1u64;
        let mut i = 0u32;
        while i < bits {
            let bit = (exp >> i) & 1;
            let mask = bit.wrapping_neg();
            let prod = self.mul(acc, base);
            acc = (prod & mask) | (acc & !mask);
            base = self.mul(base, base);
            i += 1;
        }
        acc
    }

    /// Constant-time modular inverse `a^(q - 2) mod q` (`None` iff `a == 0`).
    #[inline]
    pub const fn inv(self, a: u64) -> Option<u64> {
        if a == 0 {
            return None;
        }
        Some(self.pow_ct(a, self.q - 2, self.q_bits))
    }

    /// Branchless centered lift to `[-(q - 1)/2, (q - 1)/2]`.
    #[inline]
    pub const fn to_centered(self, a: u64) -> i64 {
        let half = self.q >> 1;
        let (_, gt_half) = half.overflowing_sub(a);
        let mask = (gt_half as u64).wrapping_neg();
        (a as i64).wrapping_sub((self.q & mask) as i64)
    }

    /// Branchless map from centered integer `v` with `|v| < q` into `[0, q)`.
    #[inline]
    pub const fn from_centered(self, v: i64) -> u64 {
        let neg_mask = ((v >> 63) as u64) & self.q;
        (v as u64).wrapping_add(neg_mask)
    }

    /// `Decomp_beta` (2026/021 Algorithm 1) with `beta = 2^beta_bits`:
    /// `c0 = sgn(c) * round_half_up(|c| / beta)`, `c1 = c - c0 * beta`, on the centred
    /// representative. Ties round away from zero, so the map is odd and `E[c0] = 0`.
    #[inline]
    pub const fn decomp_beta(self, c: u64, beta_bits: u32) -> (i64, i64) {
        let centered = self.to_centered(c);
        let sign_mask = centered >> 63;
        let abs = (centered ^ sign_mask) - sign_mask;
        let half_beta = 1i64 << (beta_bits - 1);
        let c0_abs = (abs + half_beta) >> beta_bits;
        let c0 = (c0_abs ^ sign_mask) - sign_mask;
        let c1 = centered - (c0 << beta_bits);
        (c0, c1)
    }

    /// Constant-time modular bit-dropping `floor((c + 2^(nu - 1)) / 2^nu)` wrapping `[q - 2^(nu-1), q)` to `0`.
    #[inline]
    pub const fn bit_drop(self, c: u64, nu: u32) -> u64 {
        if nu == 0 {
            return c;
        }
        let rounded = (c + (1u64 << (nu - 1))) >> nu;
        let lifted = rounded << nu;
        let (_, lt_q) = lifted.overflowing_sub(self.q);
        let keep_mask = (lt_q as u64).wrapping_neg();
        rounded & keep_mask
    }

    #[inline]
    pub const fn bit_lift(self, dropped: u64, nu: u32) -> u64 {
        dropped << nu
    }

    /// Batch Montgomery inversion of nonzero elements (`None` if any entry is 0).
    pub fn batch_inv(self, xs: &[u64]) -> Option<Vec<u64>> {
        if xs.is_empty() {
            return Some(Vec::new());
        }
        let mut prefix = Vec::with_capacity(xs.len());
        let mut acc = 1u64;
        for &x in xs {
            if x == 0 {
                return None;
            }
            prefix.push(acc);
            acc = self.mul(acc, x);
        }
        let mut inv_acc = self.inv(acc)?;
        let mut out = vec![0u64; xs.len()];
        for i in (0..xs.len()).rev() {
            out[i] = self.mul(inv_acc, prefix[i]);
            inv_acc = self.mul(inv_acc, xs[i]);
        }
        Some(out)
    }
}
