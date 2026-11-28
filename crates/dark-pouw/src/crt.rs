// SPDX-License-Identifier: Apache-2.0 OR MIT
//! 18-prime Garner CRT reconstruction (`U192`, exact centered integer recovery up to `K <= 8192`
//! over `p61`, direct `mod p61` projection, and BFV `round(2^tb * P / p61) mod p61` rescaling).

use crate::field::{Prime, NUM_PLANES, PRIMES18};
use hfhss_benches::{mul_p61, reduce_p61_lt_2p61sq, P61};

/// Little-endian 192-bit unsigned integer for exact `2^137.71` Garner reconstruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct U192(pub [u64; 3]);

impl Ord for U192 {
    fn cmp(&self, o: &Self) -> std::cmp::Ordering {
        (self.0[2], self.0[1], self.0[0]).cmp(&(o.0[2], o.0[1], o.0[0]))
    }
}

impl PartialOrd for U192 {
    fn partial_cmp(&self, o: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(o))
    }
}

impl U192 {
    #[inline]
    pub fn mul_small_add(self, m: u64, a: u64) -> Self {
        let mut carry = a as u128;
        let mut out = [0u64; 3];
        for (o, &l) in out.iter_mut().zip(&self.0) {
            let v = (l as u128) * (m as u128) + carry;
            *o = v as u64;
            carry = v >> 64;
        }
        assert_eq!(carry, 0, "U192 overflow");
        Self(out)
    }

    #[inline]
    pub fn sub(self, o: Self) -> Self {
        let mut out = [0u64; 3];
        let mut borrow = 0u64;
        for i in 0..3 {
            let (d1, b1) = self.0[i].overflowing_sub(o.0[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            out[i] = d2;
            borrow = (b1 | b2) as u64;
        }
        assert_eq!(borrow, 0, "U192 underflow");
        Self(out)
    }

    #[inline]
    pub fn shl(self, s: u32) -> Self {
        assert!(s < 64);
        if s == 0 {
            return self;
        }
        assert_eq!(self.0[2] >> (64 - s), 0, "U192 shift overflow");
        Self([
            self.0[0] << s,
            (self.0[1] << s) | (self.0[0] >> (64 - s)),
            (self.0[2] << s) | (self.0[1] >> (64 - s)),
        ])
    }

    #[inline]
    pub fn divrem(self, d: u64) -> (Self, u64) {
        let mut rem = 0u128;
        let mut q = [0u64; 3];
        for i in (0..3).rev() {
            let cur = (rem << 64) | (self.0[i] as u128);
            q[i] = (cur / (d as u128)) as u64;
            rem = cur % (d as u128);
        }
        (Self(q), rem as u64)
    }
}

pub struct Crt {
    pub primes: [Prime; NUM_PLANES],
    inv: [[u32; NUM_PLANES]; NUM_PLANES],
    weights_mod_p61: [u64; NUM_PLANES],
    modulus_mod_p61: u64,
    pub modulus: U192,
    pub half: U192,
}

impl Default for Crt {
    fn default() -> Self {
        Self::new()
    }
}

impl Crt {
    pub fn new() -> Self {
        let primes = PRIMES18.map(Prime::new);
        let mut inv = [[0u32; NUM_PLANES]; NUM_PLANES];
        let mut weights_mod_p61 = [1u64; NUM_PLANES];
        for k in 0..NUM_PLANES {
            if k > 0 {
                weights_mod_p61[k] = mul_p61(weights_mod_p61[k - 1], PRIMES18[k - 1] as u64);
            }
            for j in 0..k {
                inv[j][k] = primes[k].inv(PRIMES18[j] % PRIMES18[k]);
            }
        }
        let modulus_mod_p61 =
            mul_p61(weights_mod_p61[NUM_PLANES - 1], PRIMES18[NUM_PLANES - 1] as u64);
        let mut m = U192([1, 0, 0]);
        for &p in &PRIMES18 {
            m = m.mul_small_add(p as u64, 0);
        }
        let (half, _) = m.sub(U192([1, 0, 0])).divrem(2);
        Self { primes, inv, weights_mod_p61, modulus_mod_p61, modulus: m, half }
    }

    #[inline]
    fn mixed_radix(&self, res: &[u32; NUM_PLANES]) -> [u32; NUM_PLANES] {
        let mut v = *res;
        for j in 0..NUM_PLANES {
            let vj = v[j];
            for k in (j + 1)..NUM_PLANES {
                let f = &self.primes[k];
                let d = f.sub(v[k], f.red(vj));
                v[k] = f.mul(d, self.inv[j][k]);
            }
        }
        v
    }

    /// Exact centered integer reconstruction `(is_negative, |P|)` in `(-M/2, M/2]`.
    #[inline]
    pub fn reconstruct(&self, res: &[u32; NUM_PLANES]) -> (bool, U192) {
        let v = self.mixed_radix(res);
        let mut acc = U192([v[NUM_PLANES - 1] as u64, 0, 0]);
        for k in (0..NUM_PLANES - 1).rev() {
            acc = acc.mul_small_add(PRIMES18[k] as u64, v[k] as u64);
        }
        if acc > self.half {
            (true, self.modulus.sub(acc))
        } else {
            (false, acc)
        }
    }

    /// Fast multiplier-free `mod p61` projection of the centered integer `P in (-M/2, M/2]`.
    #[inline]
    pub fn to_mod_p61(&self, res: &[u32; NUM_PLANES]) -> u64 {
        let v = self.mixed_radix(res);
        let mut acc = U192([v[NUM_PLANES - 1] as u64, 0, 0]);
        for k in (0..NUM_PLANES - 1).rev() {
            acc = acc.mul_small_add(PRIMES18[k] as u64, v[k] as u64);
        }
        let mut mod_p: u128 = v[0] as u128;
        for (&vk, &w) in v[1..].iter().zip(&self.weights_mod_p61[1..]) {
            mod_p += (vk as u128) * (w as u128);
        }
        let u_p61 = reduce_p61_lt_2p61sq(mod_p);
        if acc > self.half {
            if u_p61 >= self.modulus_mod_p61 {
                u_p61 - self.modulus_mod_p61
            } else {
                u_p61 + P61 - self.modulus_mod_p61
            }
        } else {
            u_p61
        }
    }

    /// BFV tensor rescaling `round(2^tb * P / p61) mod p61` over exact centered `P`.
    #[inline]
    pub fn scale_round_p61(&self, res: &[u32; NUM_PLANES], tb: u32) -> u64 {
        let (neg, mag) = self.reconstruct(res);
        let x = mag.shl(tb).mul_small_add(1, (P61 - 1) / 2);
        let (s, _) = x.divrem(P61);
        let r = s.divrem(P61).1;
        if neg && r != 0 { P61 - r } else { r }
    }
}

/// Centered lift of `v in [0, p61)` reduced modulo `f.p`.
#[inline(always)]
pub fn centered_residue(v: u64, f: &Prime) -> u32 {
    let c = if v > P61 / 2 { (v as i64) - (P61 as i64) } else { v as i64 };
    f.from_i64(c)
}
