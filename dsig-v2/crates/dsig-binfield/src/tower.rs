//! The Wiedemann binary tower `GF(2) -> GF(2^2) -> GF(2^4) -> ... -> GF(2^128) -> GF(2^256)`
//! (Wiedemann 1988; Diamond–Posen 2023) and its explicit verified `F_2`-linear isomorphism at
//! `GF(2^64)` with [`GF2_64`].
//!
//! Construction: `B_0 = GF(2)`, `B_1 = B_0[x_0] / (x_0^2 + x_0 + 1)`, and for `k >= 1`,
//! `B_{k+1} = B_k[x_k] / (x_k^2 + x_k * x_{k-1} + 1)`, where `x_{k-1}` is the high basis element
//! `(0, 1)` of `B_k`.

use core::ops::{Add, AddAssign, BitXor, BitXorAssign, Mul, MulAssign, Sub};
use std::sync::OnceLock;

use crate::gf64::GF2_64;

#[inline(always)]
const fn mul_b1(a: u8, b: u8) -> u8 {
    let (a0, a1) = (a & 1, (a >> 1) & 1);
    let (b0, b1) = (b & 1, (b >> 1) & 1);
    let p0 = a0 & b0;
    let p1 = a1 & b1;
    let mid = (a0 ^ a1) & (b0 ^ b1);
    (p0 ^ p1) | ((mid ^ p0) << 1)
}

#[inline(always)]
const fn mul_alpha_b1(a: u8) -> u8 {
    // Multiply by x_0 = (0, 1) in GF(2)[x_0]/(x_0^2 + x_0 + 1): (a0, a1) * x_0 = (a1, a0 ^ a1).
    let (a0, a1) = (a & 1, (a >> 1) & 1);
    a1 | ((a0 ^ a1) << 1)
}

#[inline(always)]
const fn mul_b2(a: u8, b: u8) -> u8 {
    let (a0, a1) = (a & 3, (a >> 2) & 3);
    let (b0, b1) = (b & 3, (b >> 2) & 3);
    let p0 = mul_b1(a0, b0);
    let p1 = mul_b1(a1, b1);
    let mid = mul_b1(a0 ^ a1, b0 ^ b1) ^ p0 ^ p1;
    (p0 ^ p1) | ((mid ^ mul_alpha_b1(p1)) << 2)
}

#[inline(always)]
const fn mul_alpha_b2(a: u8) -> u8 {
    // Multiply by x_1 = (0, 1_B1) in B_2: (a0, a1) * x_1 = (a1, a0 ^ mul_alpha_b1(a1)).
    let (a0, a1) = (a & 3, (a >> 2) & 3);
    a1 | ((a0 ^ mul_alpha_b1(a1)) << 2)
}

#[inline(always)]
pub const fn mul_b3(a: u8, b: u8) -> u8 {
    let (a0, a1) = (a & 0xf, a >> 4);
    let (b0, b1) = (b & 0xf, b >> 4);
    let p0 = mul_b2(a0, b0);
    let p1 = mul_b2(a1, b1);
    let mid = mul_b2(a0 ^ a1, b0 ^ b1) ^ p0 ^ p1;
    (p0 ^ p1) | ((mid ^ mul_alpha_b2(p1)) << 4)
}

#[inline(always)]
const fn mul_alpha_b3(a: u8) -> u8 {
    let (a0, a1) = (a & 0xf, a >> 4);
    a1 | ((a0 ^ mul_alpha_b2(a1)) << 4)
}

fn b3_tables() -> &'static ([[u8; 256]; 256], [u8; 256]) {
    static TAB: OnceLock<([[u8; 256]; 256], [u8; 256])> = OnceLock::new();
    TAB.get_or_init(|| {
        let mut mul = [[0u8; 256]; 256];
        let mut alpha = [0u8; 256];
        for a in 0..256usize {
            alpha[a] = mul_alpha_b3(a as u8);
            for b in 0..256usize {
                mul[a][b] = mul_b3(a as u8, b as u8);
            }
        }
        (mul, alpha)
    })
}

/// `B_3 = GF(2^8)` in the Wiedemann tower.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, Debug)]
pub struct Wiedemann8(pub u8);

impl Wiedemann8 {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);

    #[inline(always)]
    pub fn mul_alpha(self) -> Self {
        Self(b3_tables().1[self.0 as usize])
    }
}

impl Mul for Wiedemann8 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        Self(b3_tables().0[self.0 as usize][rhs.0 as usize])
    }
}

macro_rules! impl_tower_level {
    ($name:ident, $half:ident, $raw:ty, $bits:expr, $pack:expr, $unpack:expr) => {
        #[derive(Clone, Copy, Default, PartialEq, Eq, Hash, Debug)]
        pub struct $name(pub $raw);

        impl $name {
            pub const ZERO: Self = Self(0);
            pub const ONE: Self = Self(1);

            #[inline(always)]
            pub fn split(self) -> ($half, $half) {
                ($unpack)(self.0)
            }

            #[inline(always)]
            pub fn join(lo: $half, hi: $half) -> Self {
                Self(($pack)(lo, hi))
            }

            #[inline(always)]
            pub fn mul_alpha(self) -> Self {
                let (a0, a1) = self.split();
                Self::join(a1, $half(a0.0 ^ a1.mul_alpha().0))
            }

            #[inline(always)]
            pub fn square(self) -> Self {
                let (a0, a1) = self.split();
                let s0 = a0 * a0;
                let s1 = a1 * a1;
                Self::join($half(s0.0 ^ s1.0), s1.mul_alpha())
            }

            pub fn inverse(self) -> Self {
                if self == Self::ZERO {
                    return Self::ZERO;
                }
                let mut cur = self.square();
                let mut acc = cur;
                for _ in 1..($bits - 1) {
                    cur = cur.square();
                    acc *= cur;
                }
                acc
            }
        }

        impl Add for $name {
            type Output = Self;
            #[inline(always)]
            fn add(self, rhs: Self) -> Self {
                Self(self.0 ^ rhs.0)
            }
        }

        impl Sub for $name {
            type Output = Self;
            #[inline(always)]
            fn sub(self, rhs: Self) -> Self {
                Self(self.0 ^ rhs.0)
            }
        }

        impl BitXor for $name {
            type Output = Self;
            #[inline(always)]
            fn bitxor(self, rhs: Self) -> Self {
                Self(self.0 ^ rhs.0)
            }
        }

        impl AddAssign for $name {
            #[inline(always)]
            fn add_assign(&mut self, rhs: Self) {
                self.0 ^= rhs.0;
            }
        }

        impl BitXorAssign for $name {
            #[inline(always)]
            fn bitxor_assign(&mut self, rhs: Self) {
                self.0 ^= rhs.0;
            }
        }

        impl Mul for $name {
            type Output = Self;
            #[inline(always)]
            fn mul(self, rhs: Self) -> Self {
                let (a0, a1) = self.split();
                let (b0, b1) = rhs.split();
                let p0 = a0 * b0;
                let p1 = a1 * b1;
                let mid = $half(a0.0 ^ a1.0) * $half(b0.0 ^ b1.0);
                Self::join(
                    $half(p0.0 ^ p1.0),
                    $half(mid.0 ^ p0.0 ^ p1.0 ^ p1.mul_alpha().0),
                )
            }
        }

        impl MulAssign for $name {
            #[inline(always)]
            fn mul_assign(&mut self, rhs: Self) {
                *self = *self * rhs;
            }
        }
    };
}

impl_tower_level!(
    Wiedemann16,
    Wiedemann8,
    u16,
    16,
    |lo: Wiedemann8, hi: Wiedemann8| (lo.0 as u16) | ((hi.0 as u16) << 8),
    |x: u16| (Wiedemann8(x as u8), Wiedemann8((x >> 8) as u8))
);

impl_tower_level!(
    Wiedemann32,
    Wiedemann16,
    u32,
    32,
    |lo: Wiedemann16, hi: Wiedemann16| (lo.0 as u32) | ((hi.0 as u32) << 16),
    |x: u32| (Wiedemann16(x as u16), Wiedemann16((x >> 16) as u16))
);

impl_tower_level!(
    Wiedemann64,
    Wiedemann32,
    u64,
    64,
    |lo: Wiedemann32, hi: Wiedemann32| (lo.0 as u64) | ((hi.0 as u64) << 32),
    |x: u64| (Wiedemann32(x as u32), Wiedemann32((x >> 32) as u32))
);

impl_tower_level!(
    Wiedemann128,
    Wiedemann64,
    u128,
    128,
    |lo: Wiedemann64, hi: Wiedemann64| (lo.0 as u128) | ((hi.0 as u128) << 64),
    |x: u128| (Wiedemann64(x as u64), Wiedemann64((x >> 64) as u64))
);

/// `B_8 = GF(2^256)` in the Wiedemann binary tower (`|B_8| = 2^256`).
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash, Debug)]
pub struct Wiedemann256(pub [u128; 2]);

impl Wiedemann256 {
    pub const ZERO: Self = Self([0, 0]);
    pub const ONE: Self = Self([1, 0]);

    #[inline(always)]
    pub fn split(self) -> (Wiedemann128, Wiedemann128) {
        (Wiedemann128(self.0[0]), Wiedemann128(self.0[1]))
    }

    #[inline(always)]
    pub fn join(lo: Wiedemann128, hi: Wiedemann128) -> Self {
        Self([lo.0, hi.0])
    }

    #[inline(always)]
    pub fn square(self) -> Self {
        let (a0, a1) = self.split();
        let s0 = a0.square();
        let s1 = a1.square();
        Self::join(Wiedemann128(s0.0 ^ s1.0), s1.mul_alpha())
    }

    pub fn inverse(self) -> Self {
        if self == Self::ZERO {
            return Self::ZERO;
        }
        // Itoh–Tsujii via conjugation over B_7 = GF(2^128): (a0 + a1 x_7)^(2^128) = a0 + a1(x_7 + x_6).
        let (a0, a1) = self.split();
        let a1_x6 = a1.mul_alpha();
        let conj = Self::join(Wiedemann128(a0.0 ^ a1_x6.0), a1);
        let norm = (self * conj).split().0;
        let inv_norm = norm.inverse();
        Self::join(conj.split().0 * inv_norm, conj.split().1 * inv_norm)
    }

    pub fn to_bytes(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        out[..16].copy_from_slice(&self.0[0].to_le_bytes());
        out[16..].copy_from_slice(&self.0[1].to_le_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8; 32]) -> Self {
        Self([
            u128::from_le_bytes(bytes[..16].try_into().unwrap()),
            u128::from_le_bytes(bytes[16..].try_into().unwrap()),
        ])
    }
}

impl Add for Wiedemann256 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        Self([self.0[0] ^ rhs.0[0], self.0[1] ^ rhs.0[1]])
    }
}

impl Sub for Wiedemann256 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self + rhs
    }
}

impl BitXor for Wiedemann256 {
    type Output = Self;
    #[inline(always)]
    fn bitxor(self, rhs: Self) -> Self {
        self + rhs
    }
}

impl Mul for Wiedemann256 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        let (a0, a1) = self.split();
        let (b0, b1) = rhs.split();
        let p0 = a0 * b0;
        let p1 = a1 * b1;
        let mid = Wiedemann128(a0.0 ^ a1.0) * Wiedemann128(b0.0 ^ b1.0);
        Self::join(
            Wiedemann128(p0.0 ^ p1.0),
            Wiedemann128(mid.0 ^ p0.0 ^ p1.0 ^ p1.mul_alpha().0),
        )
    }
}

/// Explicit `64x64` `F_2`-linear isomorphism tables between `Wiedemann64` and `GF2_64`.
struct IsoTables {
    /// Image in `Wiedemann64` of `X^i in GF2_64` (`i = 0..64`).
    poly_to_wied: [u64; 64],
    /// Image in `GF2_64` of bit `i` of `Wiedemann64` (`i = 0..64`).
    wied_to_poly: [u64; 64],
}

/// Find a canonical root of `Z^64 + Z^4 + Z^3 + Z + 1` in `Wiedemann64` by Cantor–Zassenhaus
/// trace splitting over `GF(2^64)`, then invert the `64x64` `F_2` basis matrix.
fn iso_tables() -> &'static IsoTables {
    static ISO: OnceLock<IsoTables> = OnceLock::new();
    ISO.get_or_init(|| {
        // Polynomials over Wiedemann64, stored low-to-high, trimmed of trailing zeros.
        let trim = |mut p: Vec<Wiedemann64>| {
            while p.last() == Some(&Wiedemann64::ZERO) {
                p.pop();
            }
            p
        };
        let poly_mod = |mut a: Vec<Wiedemann64>, b: &[Wiedemann64]| -> Vec<Wiedemann64> {
            let db = b.len() - 1;
            let inv_lead = b[db].inverse();
            while a.len() > db && !a.is_empty() {
                let da = a.len() - 1;
                let coef = a[da] * inv_lead;
                let shift = da - db;
                for (i, &bi) in b.iter().enumerate() {
                    a[shift + i] ^= coef * bi;
                }
                a = trim(a);
            }
            a
        };
        let poly_mul_mod =
            |a: &[Wiedemann64], b: &[Wiedemann64], m: &[Wiedemann64]| -> Vec<Wiedemann64> {
                if a.is_empty() || b.is_empty() {
                    return Vec::new();
                }
                let mut prod = vec![Wiedemann64::ZERO; a.len() + b.len() - 1];
                for (i, &ai) in a.iter().enumerate() {
                    for (j, &bj) in b.iter().enumerate() {
                        prod[i + j] ^= ai * bj;
                    }
                }
                poly_mod(trim(prod), m)
            };
        let poly_gcd = |mut a: Vec<Wiedemann64>, mut b: Vec<Wiedemann64>| -> Vec<Wiedemann64> {
            while !b.is_empty() {
                let r = poly_mod(a, &b);
                a = b;
                b = r;
            }
            if let Some(&lead) = a.last() {
                let inv = lead.inverse();
                for c in &mut a {
                    *c *= inv;
                }
            }
            a
        };

        // f(Z) = Z^64 + Z^4 + Z^3 + Z + 1.
        let mut f = vec![Wiedemann64::ZERO; 65];
        for k in [0, 1, 3, 4, 64] {
            f[k] = Wiedemann64::ONE;
        }
        let mut factor = f;
        let mut rng = dsig_field::rng::SplitMix64::new(0x5749_4544_454d_414e);
        while factor.len() > 2 {
            // Random polynomial `a(Z)` of degree `< deg(factor)` over `GF(2^64)`:
            // `T(Z) = sum_{j=0..63} a(Z)^(2^j) mod factor(Z)` evaluates independently in `{0, 1}`
            // at each `GF(2^64)` root of `factor`, splitting `factor` with probability >= 1/2.
            let deg = factor.len() - 1;
            let raw: Vec<Wiedemann64> = (0..deg).map(|_| Wiedemann64(rng.next_u64())).collect();
            let mut cur = poly_mod(trim(raw), &factor);
            let mut trace_poly = cur.clone();
            for _ in 1..64 {
                cur = poly_mul_mod(&cur, &cur, &factor);
                if trace_poly.len() < cur.len() {
                    trace_poly.resize(cur.len(), Wiedemann64::ZERO);
                }
                for (t, &c) in trace_poly.iter_mut().zip(&cur) {
                    *t ^= c;
                }
                trace_poly = trim(trace_poly);
            }
            let g = poly_gcd(factor.clone(), trace_poly);
            if g.len() > 1 && g.len() < factor.len() {
                factor = g;
            }
        }
        let root = factor[0]; // monic linear Z + root => Z = root
        assert_eq!(
            {
                let mut r64 = root;
                for _ in 0..6 {
                    r64 = r64.square();
                }
                let r2 = root.square();
                let r3 = r2 * root;
                let r4 = r2.square();
                Wiedemann64(r64.0 ^ r4.0 ^ r3.0 ^ root.0 ^ 1)
            },
            Wiedemann64::ZERO
        );

        let mut poly_to_wied = [0u64; 64];
        let mut p = Wiedemann64::ONE;
        for slot in &mut poly_to_wied {
            *slot = p.0;
            p *= root;
        }

        // Invert the 64x64 bit matrix `poly_to_wied` (row `i` = Wiedemann bits of X^i).
        let mut mat = poly_to_wied;
        let mut inv = [0u64; 64];
        for i in 0..64 {
            inv[i] = 1u64 << i;
        }
        for col in 0..64 {
            let pivot = (col..64).find(|&r| (mat[r] >> col) & 1 == 1).expect("invertible isomorphism");
            mat.swap(col, pivot);
            inv.swap(col, pivot);
            for r in 0..64 {
                if r != col && (mat[r] >> col) & 1 == 1 {
                    mat[r] ^= mat[col];
                    inv[r] ^= inv[col];
                }
            }
        }
        IsoTables { poly_to_wied, wied_to_poly: inv }
    })
}

/// Map `GF2_64` canonically into `Wiedemann64` (preserving `+` and `*`).
pub fn gf64_to_wiedemann64(x: GF2_64) -> Wiedemann64 {
    let tab = &iso_tables().poly_to_wied;
    let mut bits = x.raw();
    let mut out = 0u64;
    while bits != 0 {
        let i = bits.trailing_zeros() as usize;
        out ^= tab[i];
        bits &= bits - 1;
    }
    Wiedemann64(out)
}

/// Inverse field isomorphism `Wiedemann64 -> GF2_64`.
pub fn wiedemann64_to_gf64(w: Wiedemann64) -> GF2_64 {
    let tab = &iso_tables().wied_to_poly;
    let mut bits = w.0;
    let mut out = 0u64;
    while bits != 0 {
        let i = bits.trailing_zeros() as usize;
        out ^= tab[i];
        bits &= bits - 1;
    }
    GF2_64(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn wiedemann256_field_laws_and_inverse() {
        let mut rng = SplitMix64::new(303);
        for _ in 0..500 {
            let a = Wiedemann256([rng.next_u128(), rng.next_u128()]);
            let b = Wiedemann256([rng.next_u128(), rng.next_u128()]);
            let c = Wiedemann256([rng.next_u128(), rng.next_u128()]);
            assert_eq!(a * b, b * a);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a * (b + c), a * b + a * c);
            assert_eq!(a.square(), a * a);
            assert_eq!(a * a.inverse(), Wiedemann256::ONE);
            assert_eq!(Wiedemann256::from_bytes(&a.to_bytes()), a);
        }
        assert_eq!(Wiedemann256::ZERO.inverse(), Wiedemann256::ZERO);
    }

    #[test]
    fn wiedemann64_isomorphism_preserves_addition_multiplication_and_one() {
        assert_eq!(gf64_to_wiedemann64(GF2_64::ONE), Wiedemann64::ONE);
        assert_eq!(wiedemann64_to_gf64(Wiedemann64::ONE), GF2_64::ONE);
        let mut rng = SplitMix64::new(304);
        for _ in 0..5_000 {
            let a = GF2_64(rng.next_u64());
            let b = GF2_64(rng.next_u64());
            let wa = gf64_to_wiedemann64(a);
            let wb = gf64_to_wiedemann64(b);
            assert_eq!(wiedemann64_to_gf64(wa), a);
            assert_eq!(gf64_to_wiedemann64(a + b), wa + wb);
            assert_eq!(gf64_to_wiedemann64(a * b), wa * wb);
        }
    }
}
