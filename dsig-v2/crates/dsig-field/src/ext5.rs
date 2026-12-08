//! The challenge field `E = F_p[X] / (X^5 - X - 5)`, `|E| = p^5 ~ 2^304.94`.
//!
//! Irreducibility (Rabin): `X^(p^5) = X (mod f)` and `gcd(X^p - X, f) = 1`; both are checked by
//! `tests::defining_polynomial_is_irreducible`. Five is prime, so `E` has no intermediate
//! subfield between `F_p` and `E`.
//!
//! Multiplication is a 15-product Karatsuba with the `X^5 = X + 5` fold done by shifts
//! (`5z = (z << 2) + z`) on lazy `u128` accumulators, then five `reduce128` calls. The
//! defining polynomial is a trinomial, so Frobenius is a dense `5 x 5` matrix
//! ([`Ext5::frobenius`]); inversion uses it (Itoh-Tsujii): `a^-1 = a^(r-1) / N(a)` with
//! `r - 1 = p + p^2 + p^3 + p^4` and `N(a) = a^r` in `F_p`.

use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};

use crate::fp::Fp;
#[cfg(test)]
use crate::fp::P;

/// Bytes of a canonical encoding: five little-endian base limbs.
pub const EXT_BYTES: usize = 40;

/// `log2 |E|` in millibits (`5 log2 p = 304.943`).
pub const EXT_MILLIBITS: u64 = 304_943;

/// An element `c0 + c1 X + ... + c4 X^4`.
#[derive(Clone, Copy, Default, PartialEq, Eq, Hash)]
pub struct Ext5(pub [Fp; 5]);

impl fmt::Debug for Ext5 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Ext5{:?}", self.0)
    }
}

impl Ext5 {
    pub const ZERO: Self = Self([Fp::ZERO; 5]);
    pub const ONE: Self = Self([Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO]);

    #[inline(always)]
    pub const fn from_base(c: Fp) -> Self {
        Self([c, Fp::ZERO, Fp::ZERO, Fp::ZERO, Fp::ZERO])
    }

    #[inline(always)]
    pub const fn from_u64(c: u64) -> Self {
        Self::from_base(Fp::new(c))
    }

    /// Construct from five canonical `u64` limbs (rejects any limb `>= P`).
    #[inline(always)]
    pub const fn from_raw_u64s(arr: [u64; 5]) -> Option<Self> {
        let mut out = [Fp::ZERO; 5];
        let mut i = 0;
        while i < 5 {
            match Fp::from_canonical(arr[i]) {
                Some(v) => out[i] = v,
                None => return None,
            }
            i += 1;
        }
        Some(Self(out))
    }

    /// Construct from five arbitrary `u64` limbs, reducing each modulo `P`.
    #[inline(always)]
    pub const fn from_u64s(arr: [u64; 5]) -> Self {
        Self([
            Fp::new(arr[0]),
            Fp::new(arr[1]),
            Fp::new(arr[2]),
            Fp::new(arr[3]),
            Fp::new(arr[4]),
        ])
    }

    /// Extract the five canonical `u64` limbs.
    #[inline(always)]
    pub const fn to_raw_u64s(self) -> [u64; 5] {
        [
            self.0[0].value(),
            self.0[1].value(),
            self.0[2].value(),
            self.0[3].value(),
            self.0[4].value(),
        ]
    }

    /// Embed a degree-`<= 2` element `c0 + c1 X + c2 X^2` (`S_3 subset Ext5`).
    #[inline(always)]
    pub const fn from_s3(c: [Fp; 3]) -> Self {
        Self([c[0], c[1], c[2], Fp::ZERO, Fp::ZERO])
    }

    /// The base-field value, if `self` lies in `F_p`.
    pub fn as_base(&self) -> Option<Fp> {
        self.0[1..].iter().all(|c| *c == Fp::ZERO).then_some(self.0[0])
    }

    /// Limb-wise sum, usable in `const` contexts (the `Add` impl delegates here).
    #[inline(always)]
    pub const fn add_raw(self, rhs: Self) -> Self {
        Self([
            self.0[0].add_c(rhs.0[0]),
            self.0[1].add_c(rhs.0[1]),
            self.0[2].add_c(rhs.0[2]),
            self.0[3].add_c(rhs.0[3]),
            self.0[4].add_c(rhs.0[4]),
        ])
    }

    /// Limb-wise difference, usable in `const` contexts (the `Sub` impl delegates here).
    #[inline(always)]
    pub const fn sub_raw(self, rhs: Self) -> Self {
        Self([
            self.0[0].sub_c(rhs.0[0]),
            self.0[1].sub_c(rhs.0[1]),
            self.0[2].sub_c(rhs.0[2]),
            self.0[3].sub_c(rhs.0[3]),
            self.0[4].sub_c(rhs.0[4]),
        ])
    }

    /// Limb-wise negation, usable in `const` contexts (the `Neg` impl delegates here).
    #[inline(always)]
    pub const fn neg_raw(self) -> Self {
        Self([
            self.0[0].neg_c(),
            self.0[1].neg_c(),
            self.0[2].neg_c(),
            self.0[3].neg_c(),
            self.0[4].neg_c(),
        ])
    }

    /// The full product, usable in `const` contexts (the `Mul` impl delegates here).
    #[inline(always)]
    pub const fn mul_raw(self, rhs: Self) -> Self {
        Self(from_u128_arr(mul_unreduced(&self.0, &rhs.0)))
    }

    #[inline(always)]
    pub const fn mul_base(self, s: Fp) -> Self {
        Self([
            self.0[0].mul_c(s),
            self.0[1].mul_c(s),
            self.0[2].mul_c(s),
            self.0[3].mul_c(s),
            self.0[4].mul_c(s),
        ])
    }

    /// Scale by an arbitrary `u64` base-field scalar (`s mod P`).
    #[inline(always)]
    pub const fn mul_base_u64(self, s: u64) -> Self {
        self.mul_base(Fp::new(s))
    }

    /// 6-product Karatsuba multiplication of two degree-`<= 2` elements (`S_3 x S_3 -> Ext5`, no
    /// `X^5` fold needed since the product has degree `<= 4`).
    #[inline]
    pub const fn mul_s3_s3(a: &[Fp; 3], b: &[Fp; 3]) -> Self {
        let a = [a[0].value(), a[1].value(), a[2].value()];
        let b = [b[0].value(), b[1].value(), b[2].value()];
        let d0 = (a[0] as u128).wrapping_mul(b[0] as u128);
        let d1 = (a[1] as u128).wrapping_mul(b[1] as u128);
        let d2 = (a[2] as u128).wrapping_mul(b[2] as u128);
        let k01 = (a[0].wrapping_add(a[1]) as u128).wrapping_mul(b[0].wrapping_add(b[1]) as u128).wrapping_sub(d0).wrapping_sub(d1);
        let k02 = (a[0].wrapping_add(a[2]) as u128).wrapping_mul(b[0].wrapping_add(b[2]) as u128).wrapping_sub(d0).wrapping_sub(d2);
        let k12 = (a[1].wrapping_add(a[2]) as u128).wrapping_mul(b[1].wrapping_add(b[2]) as u128).wrapping_sub(d1).wrapping_sub(d2);
        Self(from_u128_arr([d0, k01, k02.wrapping_add(d1), k12, d2]))
    }

    /// Multiply `self` by a degree-`<= 2` element `b0 + b1 X + b2 X^2` with shift-add `X^5 = X + 5` fold.
    #[inline]
    pub const fn mul_s3(self, b: &[Fp; 3]) -> Self {
        let a = [self.0[0].value(), self.0[1].value(), self.0[2].value(), self.0[3].value(), self.0[4].value()];
        let b = [b[0].value(), b[1].value(), b[2].value()];
        let c0 = (a[0] as u128).wrapping_mul(b[0] as u128);
        let c1 = (a[0] as u128).wrapping_mul(b[1] as u128).wrapping_add((a[1] as u128).wrapping_mul(b[0] as u128));
        let c2 = (a[0] as u128)
            .wrapping_mul(b[2] as u128)
            .wrapping_add((a[1] as u128).wrapping_mul(b[1] as u128))
            .wrapping_add((a[2] as u128).wrapping_mul(b[0] as u128));
        let c3 = (a[1] as u128)
            .wrapping_mul(b[2] as u128)
            .wrapping_add((a[2] as u128).wrapping_mul(b[1] as u128))
            .wrapping_add((a[3] as u128).wrapping_mul(b[0] as u128));
        let c4 = (a[2] as u128)
            .wrapping_mul(b[2] as u128)
            .wrapping_add((a[3] as u128).wrapping_mul(b[1] as u128))
            .wrapping_add((a[4] as u128).wrapping_mul(b[0] as u128));
        let c5 = (a[3] as u128).wrapping_mul(b[2] as u128).wrapping_add((a[4] as u128).wrapping_mul(b[1] as u128));
        let c6 = (a[4] as u128).wrapping_mul(b[2] as u128);
        Self(from_u128_arr([
            c0.wrapping_add(c5 << 2).wrapping_add(c5),
            c1.wrapping_add(c5).wrapping_add(c6 << 2).wrapping_add(c6),
            c2.wrapping_add(c6),
            c3,
            c4,
        ]))
    }

    /// Overwrite `self` with [`Self::ZERO`] using a volatile write and compiler fence.
    #[inline]
    pub fn zeroize_in_place(&mut self) {
        // SAFETY: `self` is a valid, aligned, writable `&mut Self`.
        unsafe { core::ptr::write_volatile(self, Self::ZERO) };
        core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
    }

    #[inline(always)]
    pub const fn square(self) -> Self {
        self.mul_raw(self)
    }

    pub const fn pow(self, mut e: u64) -> Self {
        let (mut base, mut acc) = (self, Self::ONE);
        while e > 0 {
            if e & 1 == 1 {
                acc = acc.mul_raw(base);
            }
            base = base.square();
            e >>= 1;
        }
        acc
    }

    /// `self^(p^k)`.
    pub const fn frobenius(self, k: usize) -> Self {
        let m = &FROBENIUS_TABLE[k % 5];
        let mut out = [0u128; 5];
        let mut i = 0;
        while i < 5 {
            let ci = self.0[i].value() as u128;
            let mut o = 0;
            while o < 5 {
                out[o] += ci * m[i][o].value() as u128;
                o += 1;
            }
            i += 1;
        }
        Self(from_u128_arr(out))
    }

    /// The norm `N(a) = a * a^p * ... * a^(p^4)`, an element of `F_p`.
    pub const fn norm(self) -> Fp {
        let conj = self.conjugate_product();
        (self.mul_raw(conj)).0[0]
    }

    /// `a^(p + p^2 + p^3 + p^4)`.
    const fn conjugate_product(self) -> Self {
        let a1 = self.frobenius(1);
        let a12 = a1.mul_raw(a1.frobenius(1));
        a12.mul_raw(a12.frobenius(2))
    }

    /// `self^-1`, with `0^-1 = 0`.
    pub const fn inverse(self) -> Self {
        let conj = self.conjugate_product();
        let n = (self.mul_raw(conj)).0[0];
        conj.mul_base(n.inverse())
    }

    pub const fn to_bytes(self) -> [u8; EXT_BYTES] {
        let mut out = [0u8; EXT_BYTES];
        let mut i = 0;
        while i < 5 {
            let b = self.0[i].to_bytes();
            let mut j = 0;
            while j < 8 {
                out[8 * i + j] = b[j];
                j += 1;
            }
            i += 1;
        }
        out
    }

    /// Strict decoding: every limb must be canonical.
    pub const fn from_bytes(bytes: &[u8; EXT_BYTES]) -> Option<Self> {
        let mut out = [Fp::ZERO; 5];
        let mut i = 0;
        while i < 5 {
            let o = 8 * i;
            let chunk = [
                bytes[o],
                bytes[o + 1],
                bytes[o + 2],
                bytes[o + 3],
                bytes[o + 4],
                bytes[o + 5],
                bytes[o + 6],
                bytes[o + 7],
            ];
            match Fp::from_bytes(&chunk) {
                Some(v) => out[i] = v,
                None => return None,
            }
            i += 1;
        }
        Some(Self(out))
    }

    /// Strict decoding from an arbitrary slice: must have length [`EXT_BYTES`] and canonical limbs.
    #[inline]
    pub fn from_canonical_bytes(bytes: &[u8]) -> Option<Self> {
        let arr: &[u8; EXT_BYTES] = bytes.try_into().ok()?;
        Self::from_bytes(arr)
    }
}

/// Reduce five `u128` limbs to canonical `Fp`.
#[inline(always)]
const fn from_u128_arr(x: [u128; 5]) -> [Fp; 5] {
    [
        Fp::from_u128(x[0]),
        Fp::from_u128(x[1]),
        Fp::from_u128(x[2]),
        Fp::from_u128(x[3]),
        Fp::from_u128(x[4]),
    ]
}

/// Five `u128` accumulators of `a * b` before reduction, each `< 21 p^2 < 2^127`.
#[inline(always)]
const fn mul_unreduced(a: &[Fp; 5], b: &[Fp; 5]) -> [u128; 5] {
    let a = [a[0].value(), a[1].value(), a[2].value(), a[3].value(), a[4].value()];
    let b = [b[0].value(), b[1].value(), b[2].value(), b[3].value(), b[4].value()];
    let d0 = (a[0] as u128).wrapping_mul(b[0] as u128);
    let d1 = (a[1] as u128).wrapping_mul(b[1] as u128);
    let d2 = (a[2] as u128).wrapping_mul(b[2] as u128);
    let d3 = (a[3] as u128).wrapping_mul(b[3] as u128);
    let d4 = (a[4] as u128).wrapping_mul(b[4] as u128);
    let k01 = (a[0].wrapping_add(a[1]) as u128).wrapping_mul(b[0].wrapping_add(b[1]) as u128).wrapping_sub(d0).wrapping_sub(d1);
    let k02 = (a[0].wrapping_add(a[2]) as u128).wrapping_mul(b[0].wrapping_add(b[2]) as u128).wrapping_sub(d0).wrapping_sub(d2);
    let k03 = (a[0].wrapping_add(a[3]) as u128).wrapping_mul(b[0].wrapping_add(b[3]) as u128).wrapping_sub(d0).wrapping_sub(d3);
    let k04 = (a[0].wrapping_add(a[4]) as u128).wrapping_mul(b[0].wrapping_add(b[4]) as u128).wrapping_sub(d0).wrapping_sub(d4);
    let k12 = (a[1].wrapping_add(a[2]) as u128).wrapping_mul(b[1].wrapping_add(b[2]) as u128).wrapping_sub(d1).wrapping_sub(d2);
    let k13 = (a[1].wrapping_add(a[3]) as u128).wrapping_mul(b[1].wrapping_add(b[3]) as u128).wrapping_sub(d1).wrapping_sub(d3);
    let k14 = (a[1].wrapping_add(a[4]) as u128).wrapping_mul(b[1].wrapping_add(b[4]) as u128).wrapping_sub(d1).wrapping_sub(d4);
    let k23 = (a[2].wrapping_add(a[3]) as u128).wrapping_mul(b[2].wrapping_add(b[3]) as u128).wrapping_sub(d2).wrapping_sub(d3);
    let k24 = (a[2].wrapping_add(a[4]) as u128).wrapping_mul(b[2].wrapping_add(b[4]) as u128).wrapping_sub(d2).wrapping_sub(d4);
    let k34 = (a[3].wrapping_add(a[4]) as u128).wrapping_mul(b[3].wrapping_add(b[4]) as u128).wrapping_sub(d3).wrapping_sub(d4);
    let c0 = d0;
    let c1 = k01;
    let c2 = k02.wrapping_add(d1);
    let c3 = k03.wrapping_add(k12);
    let c4 = k04.wrapping_add(k13).wrapping_add(d2);
    let c5 = k14.wrapping_add(k23);
    let c6 = k24.wrapping_add(d3);
    let c7 = k34;
    let c8 = d4;
    [
        c0.wrapping_add(c5 << 2).wrapping_add(c5),
        c1.wrapping_add(c5).wrapping_add(c6 << 2).wrapping_add(c6),
        c2.wrapping_add(c6).wrapping_add(c7 << 2).wrapping_add(c7),
        c3.wrapping_add(c7).wrapping_add(c8 << 2).wrapping_add(c8),
        c4.wrapping_add(c8),
    ]
}

/// `FROBENIUS_TABLE[k][i]` is `X^(i p^k)` in the power basis.
const FROBENIUS_TABLE: [[[Fp; 5]; 5]; 5] = [
        [
            [Fp::new(1), Fp::new(0), Fp::new(0), Fp::new(0), Fp::new(0)],
            [Fp::new(0), Fp::new(1), Fp::new(0), Fp::new(0), Fp::new(0)],
            [Fp::new(0), Fp::new(0), Fp::new(1), Fp::new(0), Fp::new(0)],
            [Fp::new(0), Fp::new(0), Fp::new(0), Fp::new(1), Fp::new(0)],
            [Fp::new(0), Fp::new(0), Fp::new(0), Fp::new(0), Fp::new(1)],
        ],
        [
            [Fp::new(1), Fp::new(0), Fp::new(0), Fp::new(0), Fp::new(0)],
            [
                Fp::new(358849933776054606),
                Fp::new(1957677310554157243),
                Fp::new(464174903907991454),
                Fp::new(325348485005159850),
                Fp::new(695351888132037727),
            ],
            [
                Fp::new(941765957504644616),
                Fp::new(598308291763902112),
                Fp::new(2094133007400322981),
                Fp::new(1138867420249752507),
                Fp::new(1110621163823406199),
            ],
            [
                Fp::new(408741144611537274),
                Fp::new(2069441018928592694),
                Fp::new(1343902834231795195),
                Fp::new(275629825520288321),
                Fp::new(632987874587684392),
            ],
            [
                Fp::new(258992059793918081),
                Fp::new(1614523466021263973),
                Fp::new(1227378376894855882),
                Fp::new(1579244273504634298),
                Fp::new(248217077933655392),
            ],
        ],
        [
            [Fp::new(1), Fp::new(0), Fp::new(0), Fp::new(0), Fp::new(0)],
            [
                Fp::new(1514291266516021554),
                Fp::new(831613607293503207),
                Fp::new(1747876190208594593),
                Fp::new(581595478051413336),
                Fp::new(1538878832911291011),
            ],
            [
                Fp::new(1168504977553023020),
                Fp::new(210142468663879127),
                Fp::new(598880713623285336),
                Fp::new(1175644717231524525),
                Fp::new(827197388762933194),
            ],
            [
                Fp::new(909047071525362286),
                Fp::new(63416810855647332),
                Fp::new(2066878834557634030),
                Fp::new(840423341761605146),
                Fp::new(7605465945403127),
            ],
            [
                Fp::new(1359168408001872559),
                Fp::new(555005274538442664),
                Fp::new(1104034233741587908),
                Fp::new(1533294429463810185),
                Fp::new(16910948025818279),
            ],
        ],
        [
            [Fp::new(1), Fp::new(0), Fp::new(0), Fp::new(0), Fp::new(0)],
            [
                Fp::new(98734093387803492),
                Fp::new(2279476597895246581),
                Fp::new(692488389245705285),
                Fp::new(1819633845522349060),
                Fp::new(2164410993969457604),
            ],
            [
                Fp::new(1505729815631317004),
                Fp::new(31419355352515834),
                Fp::new(159452269724570791),
                Fp::new(1703518990396161246),
                Fp::new(405666341165065714),
            ],
            [
                Fp::new(2233438297115776354),
                Fp::new(2197304053834054576),
                Fp::new(2091509453393762786),
                Fp::new(2036611740201705047),
                Fp::new(639945044661597511),
            ],
            [
                Fp::new(835038153412163574),
                Fp::new(1906737230777381486),
                Fp::new(1552239859633621378),
                Fp::new(189583325304884222),
                Fp::new(100116613586901518),
            ],
        ],
        [
            [Fp::new(1), Fp::new(0), Fp::new(0), Fp::new(0), Fp::new(0)],
            [
                Fp::new(315953317024332317),
                Fp::new(1794718316369728875),
                Fp::new(1671117738046132606),
                Fp::new(1849079412829501692),
                Fp::new(177015506395637596),
            ],
            [
                Fp::new(959656470719439298),
                Fp::new(1447958494923914896),
                Fp::new(1723191230660244829),
                Fp::new(557626093530985660),
                Fp::new(2232172327657018831),
            ],
            [
                Fp::new(1024430708155748024),
                Fp::new(245495337790129336),
                Fp::new(1361194709929443896),
                Fp::new(1422992313924825423),
                Fp::new(1007290225509526939),
            ],
            [
                Fp::new(2122458600200469728),
                Fp::new(499391250071335815),
                Fp::new(692004751138358770),
                Fp::new(1273535193135095233),
                Fp::new(1922583971157836779),
            ],
        ],
];

impl Add for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn add(self, rhs: Self) -> Self {
        self.add_raw(rhs)
    }
}

impl Sub for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn sub(self, rhs: Self) -> Self {
        self.sub_raw(rhs)
    }
}

impl Mul for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Self) -> Self {
        self.mul_raw(rhs)
    }
}

impl Mul<Fp> for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn mul(self, rhs: Fp) -> Self {
        self.mul_base(rhs)
    }
}

impl Add<Fp> for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn add(mut self, rhs: Fp) -> Self {
        self.0[0] += rhs;
        self
    }
}

impl Sub<Fp> for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn sub(mut self, rhs: Fp) -> Self {
        self.0[0] -= rhs;
        self
    }
}

impl Neg for Ext5 {
    type Output = Self;
    #[inline(always)]
    fn neg(self) -> Self {
        self.neg_raw()
    }
}

impl AddAssign for Ext5 {
    #[inline(always)]
    fn add_assign(&mut self, rhs: Self) {
        *self = *self + rhs;
    }
}

impl SubAssign for Ext5 {
    #[inline(always)]
    fn sub_assign(&mut self, rhs: Self) {
        *self = *self - rhs;
    }
}

impl MulAssign for Ext5 {
    #[inline(always)]
    fn mul_assign(&mut self, rhs: Self) {
        *self = *self * rhs;
    }
}

impl From<Fp> for Ext5 {
    fn from(c: Fp) -> Self {
        Self::from_base(c)
    }
}

impl core::iter::Sum for Ext5 {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, Add::add)
    }
}

impl core::iter::Product for Ext5 {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ONE, Mul::mul)
    }
}

/// The [`limb_kronecker_point`] value, computed at compile time (the arithmetic above is all
/// `const`): `z = (X/(1+X), X^2/(1+X^2), X^4/(1+X^4))` and `c = 1/((1+X)(1+X^2)(1+X^4))`.
const LIMB_KRON: ([Ext5; 3], Ext5) = {
    let x1 = Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
    let x2 = x1.square();
    let x4 = x2.square();
    let (d0, d1, d2) = (Ext5::ONE.add_raw(x1), Ext5::ONE.add_raw(x2), Ext5::ONE.add_raw(x4));
    let z = [x1.mul_raw(d0.inverse()), x2.mul_raw(d1.inverse()), x4.mul_raw(d2.inverse())];
    (z, d0.mul_raw(d1).mul_raw(d2).inverse())
};

/// Point `z in E^3` and scale `c in E` with `eq(z, l) = c * X^l` for every `l in 0..8`, where
/// `l` is read little-endian as the 3 column-selector bits of a stack of base-field columns.
///
/// `z = (X/(1+X), X^2/(1+X^2), X^4/(1+X^4))`, so `1 - z_b = 1/(1+X^(2^b))` and
/// `eq(z, l) = X^l / ((1+X)(1+X^2)(1+X^4))`; `c` is that inverse product.
///
/// If `M` stacks the 5 limb columns `L_0..L_4` of an `E`-valued table (columns `5..8` zero),
/// `M~(u, z) = c * sum_l X^l L_l~(u) = c * L~(u)`: one multilinear claim on the stack opens the
/// `E` value `L~(u)` and nothing else.
pub fn limb_kronecker_point() -> &'static ([Ext5; 3], Ext5) {
    &LIMB_KRON
}

/// `sum a_i b_i` over `E`, batching 3 unreduced products per reduction (`3 * 21 p^2 < 2^128`).
pub fn dot(a: &[Ext5], b: &[Ext5]) -> Ext5 {
    assert_eq!(a.len(), b.len());
    let mut total = Ext5::ZERO;
    for (ca, cb) in a.chunks(3).zip(b.chunks(3)) {
        let mut acc = [0u128; 5];
        for (x, y) in ca.iter().zip(cb) {
            let u = mul_unreduced(&x.0, &y.0);
            for k in 0..5 {
                acc[k] = acc[k].wrapping_add(u[k]);
            }
        }
        total += Ext5(from_u128_arr(acc));
    }
    total
}

/// Pair products over `Ext5`, batching 3 unreduced products per reduction (`3 * 21 p^2 < 2^128`).
pub(crate) fn pair_products_ext5(a: &[Ext5], b: &[Ext5]) -> [Ext5; 3] {
    assert!(a.len() == b.len() && a.len().is_multiple_of(2));
    let mut total = [Ext5::ZERO; 3];
    for (ca, cb) in a.chunks(6).zip(b.chunks(6)) {
        let mut s0 = [0u128; 5];
        let mut s1 = [0u128; 5];
        let mut s2 = [0u128; 5];
        for (p, q) in ca.chunks_exact(2).zip(cb.chunks_exact(2)) {
            let u0 = mul_unreduced(&p[0].0, &q[0].0);
            let u1 = mul_unreduced(&p[1].0, &q[1].0);
            let da = p[1] - p[0];
            let db = q[1] - q[0];
            let u2 = mul_unreduced(&da.0, &db.0);
            for k in 0..5 {
                s0[k] = s0[k].wrapping_add(u0[k]);
                s1[k] = s1[k].wrapping_add(u1[k]);
                s2[k] = s2[k].wrapping_add(u2[k]);
            }
        }
        total[0] += Ext5(from_u128_arr(s0));
        total[1] += Ext5(from_u128_arr(s1));
        total[2] += Ext5(from_u128_arr(s2));
    }
    total
}

/// `[sum a_{2j} b_{2j}, sum (a_{2j+1} - a_{2j}) (b_{2j+1} - b_{2j})]` over `Ext5`.
pub(crate) fn pair_products_c02_ext5(a: &[Ext5], b: &[Ext5]) -> [Ext5; 2] {
    assert!(a.len() == b.len() && a.len().is_multiple_of(2));
    let mut total = [Ext5::ZERO; 2];
    for (ca, cb) in a.chunks(6).zip(b.chunks(6)) {
        let mut s0 = [0u128; 5];
        let mut s2 = [0u128; 5];
        for (p, q) in ca.chunks_exact(2).zip(cb.chunks_exact(2)) {
            let u0 = mul_unreduced(&p[0].0, &q[0].0);
            let da = p[1] - p[0];
            let db = q[1] - q[0];
            let u2 = mul_unreduced(&da.0, &db.0);
            for k in 0..5 {
                s0[k] = s0[k].wrapping_add(u0[k]);
                s2[k] = s2[k].wrapping_add(u2[k]);
            }
        }
        total[0] += Ext5(from_u128_arr(s0));
        total[1] += Ext5(from_u128_arr(s2));
    }
    total
}

/// `sum a_i b_i` with base-field weights: `64` products per limb per reduction.
pub fn dot_base(a: &[Ext5], b: &[Fp]) -> Ext5 {
    assert_eq!(a.len(), b.len());
    let mut total = Ext5::ZERO;
    for (ca, cb) in a.chunks(64).zip(b.chunks(64)) {
        let mut acc = [0u128; 5];
        for (x, y) in ca.iter().zip(cb) {
            let yv = y.value() as u128;
            for (o, xi) in acc.iter_mut().zip(x.0) {
                *o = o.wrapping_add((xi.value() as u128).wrapping_mul(yv));
            }
        }
        total += Ext5(acc.map(Fp::from_u128));
    }
    total
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::rng::SplitMix64;

    fn naive_mul(a: Ext5, b: Ext5) -> Ext5 {
        let mut c = [Fp::ZERO; 9];
        for i in 0..5 {
            for j in 0..5 {
                c[i + j] += a.0[i] * b.0[j];
            }
        }
        for k in (5..9).rev() {
            let t = c[k];
            c[k] = Fp::ZERO;
            c[k - 4] += t;
            c[k - 5] += t * Fp::new(5);
        }
        Ext5([c[0], c[1], c[2], c[3], c[4]])
    }

    #[test]
    fn limb_kronecker_point_selects_powers_of_x() {
        let (z, c) = limb_kronecker_point();
        let x = Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
        for l in 0..8u64 {
            let bits: Vec<Ext5> = (0..3).map(|b| Ext5::from_u64((l >> b) & 1)).collect();
            assert_eq!(crate::poly::eq_eval(z, &bits), *c * x.pow(l), "limb {l}");
        }
    }

    #[test]
    fn karatsuba_matches_schoolbook() {
        let mut rng = SplitMix64::new(10);
        let max = Ext5([Fp::new(P - 1); 5]);
        assert_eq!(max * max, naive_mul(max, max));
        for _ in 0..20_000 {
            let (a, b) = (rng.ext5(), rng.ext5());
            assert_eq!(a * b, naive_mul(a, b));
        }
    }

    #[test]
    fn defining_polynomial_is_irreducible() {
        let x = Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
        // X^(p^5) = X.
        assert_eq!(x.frobenius(1).frobenius(1).frobenius(1).frobenius(1).frobenius(1), x);
        // gcd(X^p - X, f) = 1: X^p - X is invertible mod f iff no root of f lies in F_p, and
        // with X^(p^5) = X that excludes every factorisation of a degree-5 polynomial.
        let d = x.frobenius(1) - x;
        assert_ne!(d, Ext5::ZERO);
        assert_eq!(d * d.inverse(), Ext5::ONE);
        // And directly: f has no root in F_p iff X^p - X has nonzero norm.
        assert_ne!(d.norm(), Fp::ZERO);
        // X^p as computed by an independent reference (Python, square-and-multiply mod f).
        assert_eq!(
            x.frobenius(1).0.map(|c| c.value()),
            [358849933776054606, 1957677310554157243, 464174903907991454, 325348485005159850, 695351888132037727]
        );
    }

    #[test]
    fn frobenius_is_a_field_automorphism() {
        let mut rng = SplitMix64::new(11);
        for _ in 0..200 {
            let (a, b) = (rng.ext5(), rng.ext5());
            assert_eq!((a * b).frobenius(1), a.frobenius(1) * b.frobenius(1));
            assert_eq!(a.frobenius(2), a.frobenius(1).frobenius(1));
            assert_eq!(a.frobenius(1), a.pow(P));
        }
    }

    #[test]
    fn inverse_and_encoding() {
        let mut rng = SplitMix64::new(12);
        for _ in 0..500 {
            let a = rng.ext5();
            assert_eq!(a * a.inverse(), Ext5::ONE);
            assert_eq!(Ext5::from_bytes(&a.to_bytes()), Some(a));
        }
        assert_eq!(Ext5::ZERO.inverse(), Ext5::ZERO);
        let mut bad = Ext5::ONE.to_bytes();
        bad[32..].copy_from_slice(&P.to_le_bytes());
        assert_eq!(Ext5::from_bytes(&bad), None);
        let xs: Vec<Ext5> = (0..130).map(|_| rng.ext5()).collect();
        let ys: Vec<Fp> = (0..130).map(|_| rng.fp()).collect();
        let naive = xs.iter().zip(&ys).fold(Ext5::ZERO, |s, (x, y)| s + *x * *y);
        assert_eq!(dot_base(&xs, &ys), naive);
    }
}
