//! The 320-bit binary challenge field `E = GF(2^64)[Y] / (Y^5 + Y^2 + 1)`, `|E| = 2^320`.
//!
//! Irreducibility: `Y^5 + Y^2 + 1` is irreducible over `GF(2)`, and `gcd(5, 64) = 1`, so it
//! stays irreducible over `GF(2^64)` (verified directly via Rabin's test in unit tests).
//! Multiplication uses 15 carryless `u64 x u64 -> u128` products accumulated by XOR, folds
//! `Y^5 = Y^2 + 1` in `u128`, and reduces modulo `X^64 + X^4 + X^3 + X + 1` five times.

use core::fmt;
use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::sync::OnceLock;

use crate::clmul::clmul_u64;
use crate::gf64::{GF2_64, reduce128};

/// Encoded byte width of a [`BinExt`] element (`5 * 8 = 40` bytes).
pub const BIN_EXT_BYTES: usize = 40;

/// Exact `log2 |E|` in bits (`320.0`).
pub const BIN_FIELD_BITS: f64 = 320.0;

/// An element `c0 + c1 Y + c2 Y^2 + c3 Y^3 + c4 Y^4` of `GF(2^320)`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct BinExt(pub [GF2_64; 5]);

impl fmt::Debug for BinExt {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BinExt({:?})", self.0.map(|x| x.0))
    }
}

#[inline(always)]
fn fold_y5_unreduced(c: [u128; 9]) -> [u128; 5] {
    // Y^5 = Y^2 + 1; Y^6 = Y^3 + Y; Y^7 = Y^4 + Y^2; Y^8 = Y^3 + Y^2 + 1.
    [
        c[0] ^ c[5] ^ c[8],
        c[1] ^ c[6],
        c[2] ^ c[5] ^ c[7] ^ c[8],
        c[3] ^ c[6] ^ c[8],
        c[4] ^ c[7],
    ]
}

#[inline(always)]
fn mul_unreduced(a: &[GF2_64; 5], b: &[GF2_64; 5]) -> [u128; 5] {
    let a = [a[0].0, a[1].0, a[2].0, a[3].0, a[4].0];
    let b = [b[0].0, b[1].0, b[2].0, b[3].0, b[4].0];
    let d = [
        clmul_u64(a[0], b[0]),
        clmul_u64(a[1], b[1]),
        clmul_u64(a[2], b[2]),
        clmul_u64(a[3], b[3]),
        clmul_u64(a[4], b[4]),
    ];
    let k = |i: usize, j: usize| clmul_u64(a[i] ^ a[j], b[i] ^ b[j]) ^ d[i] ^ d[j];
    let c = [
        d[0],
        k(0, 1),
        k(0, 2) ^ d[1],
        k(0, 3) ^ k(1, 2),
        k(0, 4) ^ k(1, 3) ^ d[2],
        k(1, 4) ^ k(2, 3),
        k(2, 4) ^ d[3],
        k(3, 4),
        d[4],
    ];
    fold_y5_unreduced(c)
}

impl BinExt {
    pub const ZERO: Self = Self([GF2_64::ZERO; 5]);
    pub const ONE: Self = Self([
        GF2_64::ONE,
        GF2_64::ZERO,
        GF2_64::ZERO,
        GF2_64::ZERO,
        GF2_64::ZERO,
    ]);
    pub const Y: Self = Self([
        GF2_64::ZERO,
        GF2_64::ONE,
        GF2_64::ZERO,
        GF2_64::ZERO,
        GF2_64::ZERO,
    ]);

    #[inline(always)]
    pub const fn from_gf64(c: GF2_64) -> Self {
        Self([c, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO, GF2_64::ZERO])
    }

    #[inline(always)]
    pub const fn from_bit(bit: bool) -> Self {
        if bit { Self::ONE } else { Self::ZERO }
    }

    /// Multiply by a `GF(2^64)` scalar (5 carryless muls).
    #[inline(always)]
    pub fn mul_gf64(self, s: GF2_64) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtScalarMul, 1);
        let sr = s.0;
        Self(self.0.map(|c| GF2_64(reduce128(clmul_u64(c.0, sr)))))
    }

    #[inline(always)]
    pub fn square(self) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtSquare, 1);
        // In characteristic 2, (sum a_i Y^i)^2 = a_0^2 + a_1^2 Y^2 + a_2^2 Y^4 + a_3^2 Y^6 + a_4^2 Y^8.
        let s0 = clmul_u64(self.0[0].0, self.0[0].0);
        let s1 = clmul_u64(self.0[1].0, self.0[1].0);
        let s2 = clmul_u64(self.0[2].0, self.0[2].0);
        let s3 = clmul_u64(self.0[3].0, self.0[3].0);
        let s4 = clmul_u64(self.0[4].0, self.0[4].0);
        let c = [s0 ^ s4, s3, s1 ^ s4, s3 ^ s4, s2];
        Self(c.map(|v| GF2_64(reduce128(v))))
    }

    /// `self^(2^(64 * k))`, the Frobenius automorphism over `GF(2^64)`.
    pub fn frobenius(self, k: usize) -> Self {
        let m = &frobenius_matrices()[k % 5];
        let mut out = [0u128; 5];
        for (i, ci) in self.0.iter().enumerate() {
            for (o, mij) in out.iter_mut().zip(&m[i]) {
                *o ^= clmul_u64(ci.0, mij.0);
            }
        }
        Self(out.map(|v| GF2_64(reduce128(v))))
    }

    fn conjugate_product(self) -> Self {
        let a1 = self.frobenius(1);
        let a12 = a1 * a1.frobenius(1);
        a12 * a12.frobenius(2)
    }

    pub fn norm(self) -> GF2_64 {
        (self * self.conjugate_product()).0[0]
    }

    /// Multiplicative inverse (`0^-1 = 0`) via Itoh–Tsujii over `GF(2^64)`.
    pub fn inverse(self) -> Self {
        if self == Self::ZERO {
            return Self::ZERO;
        }
        let conj = self.conjugate_product();
        let n = (self * conj).0[0];
        conj.mul_gf64(n.inverse())
    }

    /// Extract bit `k` (`0..320`) in the canonical `F_2`-basis `X^b * Y^d` (`k = 64*d + b`).
    #[inline(always)]
    pub const fn bit(self, k: usize) -> u64 {
        (self.0[k / 64].0 >> (k % 64)) & 1
    }

    /// Construct the `k`-th `F_2`-basis element (`k = 64*d + b`).
    #[inline(always)]
    pub const fn basis(k: usize) -> Self {
        let mut limbs = [GF2_64::ZERO; 5];
        limbs[k / 64] = GF2_64(1u64 << (k % 64));
        Self(limbs)
    }

    #[inline(always)]
    pub fn to_bytes(self) -> [u8; BIN_EXT_BYTES] {
        let mut out = [0u8; BIN_EXT_BYTES];
        for (chunk, c) in out.chunks_exact_mut(8).zip(self.0) {
            chunk.copy_from_slice(&c.to_bytes());
        }
        out
    }

    #[inline(always)]
    pub fn from_bytes(bytes: &[u8; BIN_EXT_BYTES]) -> Self {
        let mut out = [GF2_64::ZERO; 5];
        for (o, chunk) in out.iter_mut().zip(bytes.chunks_exact(8)) {
            *o = GF2_64::from_bytes(chunk.try_into().unwrap());
        }
        Self(out)
    }
}

fn frobenius_matrices() -> &'static [[[GF2_64; 5]; 5]; 5] {
    static TAB: OnceLock<[[[GF2_64; 5]; 5]; 5]> = OnceLock::new();
    TAB.get_or_init(|| {
        let pow_q = |mut a: BinExt| {
            for _ in 0..64 {
                a = a.square();
            }
            a
        };
        let mut table = [[[GF2_64::ZERO; 5]; 5]; 5];
        let mut yqk = BinExt::Y;
        for row in &mut table {
            let mut power = BinExt::ONE;
            for entry in row.iter_mut() {
                *entry = power.0;
                power *= yqk;
            }
            yqk = pow_q(yqk);
        }
        table
    })
}

impl Add for BinExt {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self([
            self.0[0] ^ rhs.0[0],
            self.0[1] ^ rhs.0[1],
            self.0[2] ^ rhs.0[2],
            self.0[3] ^ rhs.0[3],
            self.0[4] ^ rhs.0[4],
        ])
    }
}

impl Sub for BinExt {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self + rhs
    }
}

impl BitXor for BinExt {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        self + rhs
    }
}

impl Neg for BinExt {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        self
    }
}

impl Mul for BinExt {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        dsig_field::opcount::count(dsig_field::opcount::Op::ExtMul, 1);
        Self(mul_unreduced(&self.0, &rhs.0).map(|v| GF2_64(reduce128(v))))
    }
}

impl AddAssign for BinExt {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        for (a, b) in self.0.iter_mut().zip(rhs.0) {
            *a ^= b;
        }
    }
}

impl SubAssign for BinExt {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self += rhs;
    }
}

impl BitXorAssign for BinExt {
    #[inline(always)]
    fn bitxor_assign(&mut self, rhs: Self) {
        *self += rhs;
    }
}

impl MulAssign for BinExt {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl core::iter::Sum for BinExt {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl core::iter::Product for BinExt {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

impl dsig_field::Field for BinExt {
    const ZERO: Self = BinExt::ZERO;
    const ONE: Self = BinExt::ONE;

    #[inline]
    fn inverse(self) -> Self {
        BinExt::inverse(self)
    }

    #[inline(always)]
    fn square(self) -> Self {
        BinExt::square(self)
    }

    #[inline(always)]
    fn domain_node(i: u64) -> Self {
        BinExt::from_gf64(GF2_64(i))
    }

    #[inline(always)]
    fn mul_node(self, i: u64) -> Self {
        self.mul_gf64(GF2_64(i))
    }

    #[inline(always)]
    fn append_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.to_bytes());
    }
}

impl dsig_field::FromXof for BinExt {
    #[inline]
    fn from_transcript(transcript: &mut dsig_field::Transcript) -> Self {
        BinExt([(); 5].map(|_| transcript.challenge()))
    }
}

/// Lazy-reduced dot product `sum_i a_i * b_i` in `BinExt`: accumulates unreduced `u128` XORs
/// across the entire slice and reduces modulo `X^64 + X^4 + X^3 + X + 1` once at the end.
pub fn dot(a: &[BinExt], b: &[BinExt]) -> BinExt {
    assert_eq!(a.len(), b.len());
    let mut acc = [0u128; 5];
    for (x, y) in a.iter().zip(b) {
        let u = mul_unreduced(&x.0, &y.0);
        for k in 0..5 {
            acc[k] ^= u[k];
        }
    }
    BinExt(acc.map(|v| GF2_64(reduce128(v))))
}

/// Lazy-reduced dot product `sum_i a_i * b_i` with `GF2_64` scalars `b_i`: only 5 `clmul`s per
/// element and 5 reductions total at the end.
pub fn dot_gf64(a: &[BinExt], b: &[GF2_64]) -> BinExt {
    assert_eq!(a.len(), b.len());
    let mut acc = [0u128; 5];
    for (x, y) in a.iter().zip(b) {
        let yr = y.0;
        for k in 0..5 {
            acc[k] ^= clmul_u64(x.0[k].0, yr);
        }
    }
    BinExt(acc.map(|v| GF2_64(reduce128(v))))
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    fn schoolbook_mul(a: BinExt, b: BinExt) -> BinExt {
        let mut c = [GF2_64::ZERO; 9];
        for i in 0..5 {
            for j in 0..5 {
                c[i + j] += a.0[i] * b.0[j];
            }
        }
        for k in (5..9).rev() {
            let t = c[k];
            c[k] = GF2_64::ZERO;
            c[k - 3] += t;
            c[k - 5] += t;
        }
        BinExt([c[0], c[1], c[2], c[3], c[4]])
    }

    #[test]
    fn defining_polynomial_is_irreducible_and_laws_hold() {
        // Rabin irreducibility of Y^5 + Y^2 + 1 over GF(2^64): Y^(q^5) = Y and gcd(Y^q + Y, f) = 1.
        let y = BinExt::Y;
        assert_eq!(y.frobenius(1).frobenius(1).frobenius(1).frobenius(1).frobenius(1), y);
        let d = y.frobenius(1) + y;
        assert_ne!(d, BinExt::ZERO);
        assert_ne!(d.norm(), GF2_64::ZERO);
        assert_eq!(d * d.inverse(), BinExt::ONE);

        let mut rng = SplitMix64::new(404);
        for _ in 0..5_000 {
            let (a, b, c) = (rand_ext(&mut rng), rand_ext(&mut rng), rand_ext(&mut rng));
            assert_eq!(a * b, schoolbook_mul(a, b));
            assert_eq!(a.square(), a * a);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!(a * a.inverse(), BinExt::ONE);
            assert_eq!(BinExt::from_bytes(&a.to_bytes()), a);
        }
        let xs: Vec<BinExt> = (0..129).map(|_| rand_ext(&mut rng)).collect();
        let ys: Vec<BinExt> = (0..129).map(|_| rand_ext(&mut rng)).collect();
        let gs: Vec<GF2_64> = (0..129).map(|_| GF2_64(rng.next_u64())).collect();
        assert_eq!(dot(&xs, &ys), xs.iter().zip(&ys).map(|(x, y)| *x * *y).sum());
        assert_eq!(dot_gf64(&xs, &gs), xs.iter().zip(&gs).map(|(x, g)| x.mul_gf64(*g)).sum());
    }

    /// The generic sumcheck engine walks a line by repeated addition only when
    /// `INTEGER_NODES` holds. In characteristic two it must not: adding `hi - lo` again
    /// returns to `lo`, so the engine's multiplication path is the one under test here.
    #[test]
    fn binary_nodes_are_not_integer_steps_and_the_engine_still_matches() {
        use dsig_field::Field;
        use dsig_field::sumcheck::{multivariate_message, product_message};
        assert!(!<BinExt as Field>::INTEGER_NODES && !<GF2_64 as Field>::INTEGER_NODES);
        assert_ne!(BinExt::domain_node(3) + BinExt::ONE, BinExt::domain_node(4));
        let mut rng = SplitMix64::new(90);
        for i in [0u64, 1, 2, 3, 7, 31] {
            let v = rand_ext(&mut rng);
            assert_eq!(v.mul_node(i), v * BinExt::domain_node(i), "mul_node({i})");
        }
        let mut rng = SplitMix64::new(91);
        let tables: Vec<Vec<BinExt>> = (0..3).map(|_| (0..32).map(|_| rand_ext(&mut rng)).collect()).collect();
        let at = |x: u64, f: &dyn Fn(&[BinExt]) -> BinExt| -> BinExt {
            let n = BinExt::domain_node(x);
            (0..16)
                .map(|j| {
                    let v: Vec<BinExt> = tables.iter().map(|t| t[2 * j] + n * (t[2 * j + 1] - t[2 * j])).collect();
                    f(&v)
                })
                .sum()
        };
        let prod = |v: &[BinExt]| v[0] * v[1] * v[2];
        let want: Vec<BinExt> = [0, 2, 3, 4, 5].iter().map(|&x| at(x, &prod)).collect();
        assert_eq!(product_message(&tables, 5), want);
        let rel = |v: &[BinExt]| v[0] * v[1] + v[2];
        let want: Vec<BinExt> = [0, 2].iter().map(|&x| at(x, &rel)).collect();
        assert_eq!(multivariate_message(&tables, 2, &rel), want);
        // The coefficient-form quadratic round in characteristic two (`c1 = claim + c2`).
        let (a, b) = (&tables[0], &tables[1]);
        let claim: BinExt = a.iter().zip(b).map(|(x, y)| *x * *y).sum();
        let msg = dsig_field::sumcheck::quadratic_message(a, b);
        let r = rand_ext(&mut rng);
        let h_r: BinExt = (0..16).map(|j| (a[2 * j] + r * (a[2 * j + 1] - a[2 * j])) * (b[2 * j] + r * (b[2 * j + 1] - b[2 * j]))).sum();
        assert_eq!(dsig_field::sumcheck::quadratic_step(claim, msg, r), h_r);
    }

    /// Libra's powers of two vanish in characteristic two, so a mask over `BinExt` would hide
    /// nothing; the shared module refuses it instead of producing a zero mask sum.
    #[test]
    #[should_panic(expected = "odd characteristic")]
    fn libra_masking_refuses_characteristic_two() {
        struct Constant(BinExt);
        impl dsig_field::libra::LibraMask<BinExt> for Constant {
            fn rounds(&self) -> usize {
                3
            }
            fn eval(&self, _round: usize, y: BinExt) -> BinExt {
                self.0 * y + self.0
            }
        }
        dsig_field::libra::mask_sum(&Constant(BinExt::ONE));
    }
}
