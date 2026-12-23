// SPDX-License-Identifier: AGPL-3.0-or-later
//! `F_p`, `p = 15 * 2^27 + 1`, and `E = F_p[X]/(X^6 - 31)`, as `SolanaLift.LastProof.Field` has them.

pub const P: u32 = 2_013_265_921;
const P64: u64 = P as u64;

#[inline(always)]
pub fn add(a: u32, b: u32) -> u32 {
    let s = a + b;
    if s >= P { s - P } else { s }
}
#[inline(always)]
pub fn sub(a: u32, b: u32) -> u32 {
    if a >= b { a - b } else { a + P - b }
}
#[inline(always)]
pub fn mul(a: u32, b: u32) -> u32 {
    (a as u64 * b as u64 % P64) as u32
}
pub fn pow(mut b: u32, mut e: u64) -> u32 {
    let mut r = 1;
    while e > 0 {
        if e & 1 == 1 {
            r = mul(r, b);
        }
        b = mul(b, b);
        e >>= 1;
    }
    r
}
/// The root of unity of order `2^i` the verifier's table has.
pub fn root(i: usize) -> u32 {
    pow(pow(31, 15), 1 << (27 - i))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct E(pub [u32; 6]);

impl E {
    pub const ZERO: E = E([0; 6]);
    pub const ONE: E = E([1, 0, 0, 0, 0, 0]);
    pub fn base(a: u32) -> E {
        E([a, 0, 0, 0, 0, 0])
    }
    #[inline(always)]
    pub fn scale(self, a: u32) -> E {
        E(self.0.map(|x| mul(x, a)))
    }
    pub fn bytes(self) -> [u8; 24] {
        let mut out = [0; 24];
        for (o, x) in out.chunks_exact_mut(4).zip(self.0) {
            o.copy_from_slice(&x.to_le_bytes());
        }
        out
    }
}
impl std::ops::Add for E {
    type Output = E;
    #[inline(always)]
    fn add(self, o: E) -> E {
        E(std::array::from_fn(|i| add(self.0[i], o.0[i])))
    }
}
impl std::ops::Sub for E {
    type Output = E;
    #[inline(always)]
    fn sub(self, o: E) -> E {
        E(std::array::from_fn(|i| sub(self.0[i], o.0[i])))
    }
}
impl std::ops::Mul for E {
    type Output = E;
    #[inline(always)]
    fn mul(self, o: E) -> E {
        // A product is below 2^61.82: four fit a word.
        let (a, b) = (self.0.map(u64::from), o.0.map(u64::from));
        let mut out = [0u32; 6];
        for (k, o) in out.iter_mut().enumerate() {
            let (mut low, mut high) = (0u64, 0u64);
            for i in 0..=k {
                low += a[i] * b[k - i];
                if i == 3 {
                    low %= P64;
                }
            }
            for i in k + 1..6 {
                high += a[i] * b[k + 6 - i];
                if i == k + 4 {
                    high %= P64;
                }
            }
            *o = ((low % P64 + 31 * (high % P64)) % P64) as u32;
        }
        E(out)
    }
}
impl std::iter::Sum for E {
    fn sum<I: Iterator<Item = E>>(it: I) -> E {
        it.fold(E::ZERO, |a, b| a + b)
    }
}

/// The values of the polynomial with coefficients `a` at the powers of the root of order `a.len()`, in the order of the powers.
pub fn ntt(a: &mut [u32]) {
    let n = a.len();
    let log = n.trailing_zeros() as usize;
    for i in 0..n {
        let j = i.reverse_bits() >> (usize::BITS as usize - log);
        if i < j {
            a.swap(i, j);
        }
    }
    let mut twiddles = vec![1u32; (n / 2).max(1)];
    let w = root(log);
    for i in 1..n / 2 {
        twiddles[i] = mul(twiddles[i - 1], w);
    }
    let mut half = 1;
    while half < n {
        let step = n / (2 * half);
        for block in a.chunks_exact_mut(2 * half) {
            let (lo, hi) = block.split_at_mut(half);
            for i in 0..half {
                let t = mul(hi[i], twiddles[i * step]);
                let u = lo[i];
                lo[i] = add(u, t);
                hi[i] = sub(u, t);
            }
        }
        half *= 2;
    }
}
