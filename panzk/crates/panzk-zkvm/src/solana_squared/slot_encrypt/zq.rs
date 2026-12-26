// SPDX-License-Identifier: AGPL-3.0-or-later
//! Arithmetic for the key proof: Z_q for the three ring moduli, power-of-two
//! evaluation domains inside it, and the degree-6 extension the verifier's
//! challenges are drawn from.
use sha3::digest::XofReader;

pub const EXT: usize = 6;
/// An element of Z_q[T]/(T^6 - T - a), low coefficient first.
pub type Ext = [u32; EXT];
pub const ZERO: Ext = [0; EXT];

pub struct Field {
    pub q: u32,
    pub bits: usize,
    /// floor(2^64 / q).
    mu: u64,
    /// A generator of the multiplicative group.
    pub generator: u32,
    /// T^6 = T + a in the extension.
    a: u32,
}

impl Field {
    pub fn new(q: u32, bits: usize) -> Self {
        let mut f = Self {
            q,
            bits,
            mu: u64::MAX / q as u64,
            generator: 0,
            a: 0,
        };
        let mut primes = vec![];
        let mut rest = q - 1;
        let mut p = 2;
        while p * p <= rest {
            if rest.is_multiple_of(p) {
                primes.push(p);
                while rest.is_multiple_of(p) {
                    rest /= p;
                }
            }
            p += 1;
        }
        if rest > 1 {
            primes.push(rest);
        }
        f.generator = (2..q)
            .find(|&g| primes.iter().all(|&p| f.pow(g, ((q - 1) / p) as u64) != 1))
            .unwrap();
        f.a = (1..q).find(|&a| f.irreducible(a)).unwrap();
        f
    }

    /// Any u64, by Barrett: the quotient estimate is short by at most one.
    pub fn red(&self, x: u64) -> u32 {
        let t = ((x as u128 * self.mu as u128) >> 64) as u64;
        let r = x - t * self.q as u64;
        (if r >= self.q as u64 {
            r - self.q as u64
        } else {
            r
        }) as u32
    }
    pub fn add(&self, x: u32, y: u32) -> u32 {
        let s = x + y;
        if s >= self.q { s - self.q } else { s }
    }
    pub fn sub(&self, x: u32, y: u32) -> u32 {
        if x >= y { x - y } else { x + self.q - y }
    }
    pub fn mul(&self, x: u32, y: u32) -> u32 {
        self.red(x as u64 * y as u64)
    }
    pub fn pow(&self, x: u32, mut e: u64) -> u32 {
        let (mut base, mut acc) = (x, 1);
        while e > 0 {
            if e & 1 == 1 {
                acc = self.mul(acc, base);
            }
            base = self.mul(base, base);
            e >>= 1;
        }
        acc
    }
    pub fn inv(&self, x: u32) -> u32 {
        self.pow(x, self.q as u64 - 2)
    }
    /// A signed integer of any size the callers produce.
    pub fn signed(&self, x: i64) -> u32 {
        x.rem_euclid(self.q as i64) as u32
    }

    pub fn ext(&self, x: u32) -> Ext {
        [x, 0, 0, 0, 0, 0]
    }
    pub fn ext_add(&self, x: &Ext, y: &Ext) -> Ext {
        std::array::from_fn(|i| self.add(x[i], y[i]))
    }
    pub fn ext_sub(&self, x: &Ext, y: &Ext) -> Ext {
        std::array::from_fn(|i| self.sub(x[i], y[i]))
    }
    pub fn ext_scale(&self, x: &Ext, c: u32) -> Ext {
        std::array::from_fn(|i| self.mul(x[i], c))
    }
    fn ext_mul_with(&self, a: u32, x: &Ext, y: &Ext) -> Ext {
        // Six products below 2^52 per coefficient at most.
        let mut wide = [0u64; 2 * EXT - 1];
        for i in 0..EXT {
            for j in 0..EXT {
                wide[i + j] += x[i] as u64 * y[j] as u64;
            }
        }
        let mut c = wide.map(|v| self.red(v));
        for i in (EXT..2 * EXT - 1).rev() {
            c[i - 5] = self.add(c[i - 5], c[i]);
            c[i - 6] = self.add(c[i - 6], self.mul(a, c[i]));
        }
        std::array::from_fn(|i| c[i])
    }
    pub fn ext_mul(&self, x: &Ext, y: &Ext) -> Ext {
        self.ext_mul_with(self.a, x, y)
    }

    /// Rabin's test for T^6 - T - a: T^(q^6) = T, and T^(q^d) - T is
    /// coprime to the polynomial for d = 2 and 3.
    fn irreducible(&self, a: u32) -> bool {
        let t: Ext = [0, 1, 0, 0, 0, 0];
        let frobenius = |x: Ext| {
            let (mut base, mut acc, mut e) = (x, self.ext(1), self.q);
            while e > 0 {
                if e & 1 == 1 {
                    acc = self.ext_mul_with(a, &acc, &base);
                }
                base = self.ext_mul_with(a, &base, &base);
                e >>= 1;
            }
            acc
        };
        let mut powers = [t; EXT + 1];
        for d in 1..=EXT {
            powers[d] = frobenius(powers[d - 1]);
        }
        let modulus = [self.sub(0, a), self.q - 1, 0, 0, 0, 0, 1];
        powers[6] == t
            && [2, 3].iter().all(|&d| {
                let diff = self.ext_sub(&powers[d], &t);
                self.gcd_degree(modulus.to_vec(), diff.to_vec()) == 0
            })
    }

    /// Degree of the greatest common divisor of two polynomials over Z_q.
    fn gcd_degree(&self, mut f: Vec<u32>, mut g: Vec<u32>) -> usize {
        let trim = |v: &mut Vec<u32>| {
            while v.last() == Some(&0) {
                v.pop();
            }
        };
        trim(&mut f);
        trim(&mut g);
        while !g.is_empty() {
            let lead = self.inv(*g.last().unwrap());
            while f.len() >= g.len() {
                let c = self.mul(*f.last().unwrap(), lead);
                let shift = f.len() - g.len();
                for (i, &x) in g.iter().enumerate() {
                    f[shift + i] = self.sub(f[shift + i], self.mul(c, x));
                }
                trim(&mut f);
            }
            std::mem::swap(&mut f, &mut g);
        }
        f.len() - 1
    }

    /// Uniform below q by rejection of `bits`-bit candidates.
    pub fn sample(&self, rng: &mut impl XofReader) -> u32 {
        loop {
            let mut buf = [0; 4];
            rng.read(&mut buf);
            let x = u32::from_le_bytes(buf) >> (32 - self.bits);
            if x < self.q {
                return x;
            }
        }
    }
    pub fn sample_ext(&self, rng: &mut impl XofReader) -> Ext {
        std::array::from_fn(|_| self.sample(rng))
    }

    /// Horner evaluation of a polynomial over the extension at a base point.
    pub fn eval_ext(&self, poly: &[Ext], x: u32) -> Ext {
        poly.iter()
            .rev()
            .fold(ZERO, |acc, c| self.ext_add(&self.ext_scale(&acc, x), c))
    }
}

/// The subgroup of order n (a power of two) and its transform.
pub struct Domain {
    pub n: usize,
    /// Powers of the generator of the subgroup, and their Shoup companions.
    pub w: Vec<u32>,
    shoup: Vec<u32>,
    n_inv: u32,
}

impl Domain {
    pub fn new(f: &Field, n: usize) -> Self {
        assert!(n.is_power_of_two() && (f.q as usize - 1).is_multiple_of(n));
        let root = f.pow(f.generator, ((f.q as usize - 1) / n) as u64);
        let mut w = vec![1; n];
        for i in 1..n {
            w[i] = f.mul(w[i - 1], root);
        }
        let shoup = w
            .iter()
            .map(|&x| (((x as u64) << 32) / f.q as u64) as u32)
            .collect();
        Self {
            n,
            w,
            shoup,
            n_inv: f.inv(n as u32),
        }
    }

    /// In place. Forward: coefficients to values at w^0..w^(n-1).
    pub fn transform(&self, f: &Field, a: &mut [u32], inverse: bool) {
        let n = self.n;
        assert_eq!(a.len(), n);
        let shift = usize::BITS - n.trailing_zeros();
        for i in 0..n {
            let j = if n == 1 { 0 } else { i.reverse_bits() >> shift };
            if i < j {
                a.swap(i, j);
            }
        }
        let q = f.q;
        let mut half = 1;
        while half < n {
            let step = n / (2 * half);
            for chunk in a.chunks_exact_mut(2 * half) {
                let (lo, hi) = chunk.split_at_mut(half);
                for i in 0..half {
                    let mut k = i * step;
                    if inverse && k != 0 {
                        k = n - k;
                    }
                    // x * w - floor(x * w' / 2^32) * q lies below 2q.
                    let x = hi[i] as u64;
                    let est = (x * self.shoup[k] as u64) >> 32;
                    let mut v = (x * self.w[k] as u64 - est * q as u64) as u32;
                    if v >= q {
                        v -= q;
                    }
                    let u = lo[i];
                    lo[i] = if u + v >= q { u + v - q } else { u + v };
                    hi[i] = if u >= v { u - v } else { u + q - v };
                }
            }
            half *= 2;
        }
        if inverse {
            for x in a {
                *x = f.mul(*x, self.n_inv);
            }
        }
    }

    /// Values of a polynomial (any length) on shift * subgroup.
    pub fn evaluate(&self, f: &Field, coeffs: &[u32], shift: u32) -> Vec<u32> {
        let mut out = vec![0; self.n];
        self.evaluate_into(f, coeffs, shift, &mut out);
        out
    }

    /// As in `evaluate`, replacing the contents of a domain-sized buffer.
    pub fn evaluate_into(&self, f: &Field, coeffs: &[u32], shift: u32, out: &mut [u32]) {
        assert_eq!(out.len(), self.n);
        out.fill(0);
        let mut s = 1;
        for chunk in coeffs.chunks(self.n) {
            for (slot, &c) in out.iter_mut().zip(chunk) {
                *slot = f.add(*slot, f.mul(c, s));
                s = f.mul(s, shift);
            }
        }
        self.transform(f, out, false);
    }

    /// The polynomial of degree below n with these values on shift * subgroup.
    pub fn interpolate(&self, f: &Field, values: &[u32], shift: u32) -> Vec<u32> {
        let mut out = values.to_vec();
        self.transform(f, &mut out, true);
        let inv = f.inv(shift);
        let mut s = 1;
        for c in &mut out {
            *c = f.mul(*c, s);
            s = f.mul(s, inv);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::xof;

    const MODULI: [(u32, usize); 4] = [
        (16_760_833, 24),
        (33_550_337, 25),
        (67_104_769, 26),
        (134_176_769, 27),
    ];

    #[test]
    fn reduction_and_transform() {
        for (q, bits) in MODULI {
            let f = Field::new(q, bits);
            for x in [
                0,
                1,
                q as u64 - 1,
                q as u64,
                u64::MAX,
                (q as u64).pow(2) - 1,
            ] {
                assert_eq!(f.red(x) as u64, x % q as u64);
            }
            assert_eq!(f.pow(f.generator, (q as u64 - 1) / 2), q - 1);
            let d = Domain::new(&f, 64);
            let mut rng = xof(&[b"zq test"]);
            let coeffs: Vec<u32> = (0..80).map(|_| f.sample(&mut rng)).collect();
            let shift = f.generator;
            let mut values = vec![u32::MAX; 64];
            d.evaluate_into(&f, &coeffs, shift, &mut values);
            for (j, &v) in values.iter().enumerate() {
                let x = f.mul(shift, d.w[j]);
                let direct = coeffs
                    .iter()
                    .rev()
                    .fold(0, |acc, &c| f.add(f.mul(acc, x), c));
                assert_eq!(v, direct);
            }
            assert_eq!(
                d.interpolate(&f, &d.evaluate(&f, &coeffs[..64], shift), shift),
                coeffs[..64]
            );
        }
    }

    /// The extension is a field: the modulus passes Rabin's test, a
    /// reducible one fails it, and multiplication agrees with a direct
    /// product reduced by T^6 = T + a.
    #[test]
    fn extension_field() {
        for (q, bits) in MODULI {
            let f = Field::new(q, bits);
            assert!(f.irreducible(f.a));
            // T^6 - T - a with a = 0 has the root 0.
            assert!(!f.irreducible(0));
            // (T - 1) divides T^6 - T - a exactly when a = 0, so pick the
            // a that makes 2 a root: 64 - 2.
            assert!(!f.irreducible(62));
            let mut rng = xof(&[b"zq ext"]);
            for _ in 0..50 {
                let (x, y, z) = (
                    f.sample_ext(&mut rng),
                    f.sample_ext(&mut rng),
                    f.sample_ext(&mut rng),
                );
                let left = f.ext_mul(&f.ext_mul(&x, &y), &z);
                assert_eq!(left, f.ext_mul(&x, &f.ext_mul(&y, &z)));
                let sum = f.ext_mul(&x, &f.ext_add(&y, &z));
                assert_eq!(sum, f.ext_add(&f.ext_mul(&x, &y), &f.ext_mul(&x, &z)));
                assert_eq!(f.ext_mul(&x, &f.ext(7)), f.ext_scale(&x, 7));
            }
            // T * T^5 = T + a.
            let t5: Ext = [0, 0, 0, 0, 0, 1];
            assert_eq!(f.ext_mul(&[0, 1, 0, 0, 0, 0], &t5), [f.a, 1, 0, 0, 0, 0]);
        }
    }
}
