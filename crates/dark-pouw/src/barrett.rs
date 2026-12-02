// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Division-free exact reduction modulo a constant `q < 2^48` (Barrett, HAC 14.42).
//!
//! With `k = bitlen(q)` and `mu = floor(2^(2k) / q)`, every `x < 2^(2k)` reduces with one
//! `u64 x u64 -> u128` multiply, one multiply-low and at most two conditional subtractions;
//! `i128::rem_euclid` by a runtime-opaque `i128` instead lowers to the `__modti3` software routine.

#[derive(Clone, Copy, Debug)]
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

    /// Barrett quotient estimate's remainder, `x - floor(floor(x / 2^(k-1)) * mu / 2^(k+1)) * q` in `[0, 3q)`.
    #[inline(always)]
    fn raw_remainder(&self, x: u128) -> u64 {
        debug_assert!(x >> (2 * self.k) == 0);
        let q1 = (x >> (self.k - 1)) as u64;
        let q3 = ((q1 as u128 * self.mu as u128) >> (self.k + 1)) as u64;
        (x as u64).wrapping_sub(q3.wrapping_mul(self.q))
    }

    #[inline(always)]
    pub fn reduce_u128(&self, x: u128) -> u64 {
        let mut r = self.raw_remainder(x);
        r = if r >= self.q { r - self.q } else { r };
        if r >= self.q { r - self.q } else { r }
    }

    /// `x mod q` in `[0, q)` for `|x| < 2^(2k)`.
    #[inline(always)]
    pub fn reduce_i128(&self, x: i128) -> u64 {
        let r = self.reduce_u128(x.unsigned_abs());
        if x < 0 && r != 0 { self.q - r } else { r }
    }

    #[inline(always)]
    pub fn reduce_i64(&self, x: i64) -> u64 {
        self.reduce_i128(x as i128)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn barrett_matches_rem_euclid_on_edges_and_random_inputs() {
        // Q_PT6, Q5, a 2^47 + small prime-free value, and tiny moduli where `k` is small.
        for q in [175_107_974_924_611u64, 771_400_770_593, (1 << 47) + 5, (1 << 48) - 1, 251, 3] {
            let b = Barrett::new(q);
            let lim: i128 = (1i128 << b.input_bits()) - 1;
            let mut edges: Vec<i128> = vec![0, 1, -1, lim, -lim, q as i128, -(q as i128), q as i128 - 1, 1 - q as i128];
            for m in [2i128, 3, 1 << 20, 1 << 40] {
                let v = m * q as i128;
                if v + 1 <= lim {
                    edges.extend([v, v - 1, v + 1, -v, -v - 1, -v + 1]);
                }
            }
            let mut s = 0x2545_F491_4F6C_DD1Du64 ^ q;
            for _ in 0..200_000 {
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                let hi = s;
                s ^= s << 13;
                s ^= s >> 7;
                s ^= s << 17;
                let raw = (((hi as u128) << 64) | s as u128) as i128;
                let shift = (s % b.input_bits() as u64) as u32;
                edges.push((raw >> (128 - b.input_bits())) >> shift);
            }
            for x in edges {
                assert!(x.unsigned_abs() <= lim as u128);
                assert_eq!(b.reduce_i128(x) as i128, x.rem_euclid(q as i128), "q={q} x={x}");
            }
        }
    }

    #[test]
    fn barrett_rejects_correction_steps_are_live_and_bounded() {
        // The raw remainder is always `< 3q`, and inputs needing one correction occur, so neither
        // conditional subtraction is dead code nor is a third one ever needed.
        let q = 175_107_974_924_611u64;
        let b = Barrett::new(q);
        let mut needs = [0usize; 3];
        let mut s = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..1_000_000 {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            let x = ((s as u128) << 32 | (s >> 7) as u128) & ((1u128 << b.input_bits()) - 1);
            let raw = b.raw_remainder(x);
            assert!(raw < 3 * q);
            needs[(raw / q) as usize] += 1;
        }
        assert!(needs[1] > 0, "{needs:?}");
        let x = (1u128 << b.input_bits()) - 1;
        assert!(b.raw_remainder(x) >= q && b.reduce_u128(x) as u128 == x % q as u128);
    }
}
