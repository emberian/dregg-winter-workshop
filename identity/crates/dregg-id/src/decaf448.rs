// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Prime-order, cofactor-free Decaf448 group (RFC 9496 / Hamburg 2015),
//! 100% bit-compatible with `ed448-goldilocks-plus::DecafPoint`.

use core::ops::{Add, Mul, Neg, Sub};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};
use zeroize::Zeroize;

use crate::curve::{TwistedPoint, UntwistedPoint};
use crate::field::FieldElement;
use crate::scalar::Scalar;

/// Length of a compressed Decaf448 point or scalar in bytes.
pub const DECAF448_LEN: usize = 56;

/// Canonical scalar modulo the Decaf448 prime group order `L`.
#[derive(Clone, Copy, Debug)]
pub struct Decaf448Scalar(pub(crate) Scalar);

impl Zeroize for Decaf448Scalar {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl ConstantTimeEq for Decaf448Scalar {
    #[inline]
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl PartialEq for Decaf448Scalar {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for Decaf448Scalar {}

impl Decaf448Scalar {
    pub const ZERO: Self = Self(Scalar::ZERO);
    pub const ONE: Self = Self(Scalar::ONE);

    #[inline]
    pub fn from_canonical_bytes(bytes: &[u8; DECAF448_LEN]) -> Option<Self> {
        Scalar::from_canonical_bytes(bytes).map(Self)
    }

    #[inline]
    pub fn from_bytes_mod_order_wide(bytes: &[u8; 112]) -> Self {
        Self(Scalar::from_bytes_mod_order_wide(bytes))
    }

    #[inline]
    pub fn to_bytes(&self) -> [u8; DECAF448_LEN] {
        self.0.to_bytes()
    }

    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        Self(self.0.add(&rhs.0))
    }

    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        Self(self.0.sub(&rhs.0))
    }

    #[inline]
    pub fn mul(&self, rhs: &Self) -> Self {
        Self(self.0.mul(&rhs.0))
    }

    #[inline]
    pub fn neg(&self) -> Self {
        Self(self.0.neg())
    }

    #[inline]
    pub fn invert(&self) -> Option<Self> {
        self.0.invert().map(Self)
    }

    /// Generate a uniformly distributed scalar using a cryptographically secure RNG.
    #[cfg(feature = "std")]
    pub fn random<R: rand::RngCore + rand::CryptoRng>(rng: &mut R) -> Self {
        let mut wide = [0u8; 112];
        rng.fill_bytes(&mut wide);
        let s = Self::from_bytes_mod_order_wide(&wide);
        wide.zeroize();
        s
    }
}

impl Add for Decaf448Scalar {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Decaf448Scalar::add(&self, &rhs)
    }
}

impl Add<&Decaf448Scalar> for &Decaf448Scalar {
    type Output = Decaf448Scalar;
    #[inline]
    fn add(self, rhs: &Decaf448Scalar) -> Decaf448Scalar {
        Decaf448Scalar::add(self, rhs)
    }
}

impl Sub for Decaf448Scalar {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Decaf448Scalar::sub(&self, &rhs)
    }
}

impl Sub<&Decaf448Scalar> for &Decaf448Scalar {
    type Output = Decaf448Scalar;
    #[inline]
    fn sub(self, rhs: &Decaf448Scalar) -> Decaf448Scalar {
        Decaf448Scalar::sub(self, rhs)
    }
}

impl Mul for Decaf448Scalar {
    type Output = Self;
    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Decaf448Scalar::mul(&self, &rhs)
    }
}

impl Mul<&Decaf448Scalar> for &Decaf448Scalar {
    type Output = Decaf448Scalar;
    #[inline]
    fn mul(self, rhs: &Decaf448Scalar) -> Decaf448Scalar {
        Decaf448Scalar::mul(self, rhs)
    }
}

impl Neg for Decaf448Scalar {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Decaf448Scalar::neg(&self)
    }
}

/// Canonical 56-byte compressed Decaf448 group element.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CompressedDecaf448(pub [u8; DECAF448_LEN]);

impl CompressedDecaf448 {
    pub const IDENTITY: Self = Self([0u8; DECAF448_LEN]);

    #[inline]
    pub const fn as_bytes(&self) -> &[u8; DECAF448_LEN] {
        &self.0
    }

    /// Strict constant-time Decaf448 decompression (RFC 9496 §5.3.1).
    ///
    /// Rejects non-canonical `s >= p`, negative (odd) `s`, and non-decaf points.
    pub fn decompress(&self) -> Option<Decaf448Point> {
        let (s, canonical) = FieldElement::from_bytes_canonical(&self.0);
        let s_is_neg = s.is_negative();

        let ss = s.sqr();
        let u1 = FieldElement::ONE.sub(&ss);
        let u2 = FieldElement::ONE.add(&ss);
        let u1_sqr = u1.sqr();

        // v = -4 * d'\'' * s^2 + u1^2 = 156328 * s^2 + u1^2
        let v = ss.mul_u64(156328).add(&u1_sqr);
        let (inv, ok) = v.mul(&u1_sqr).inv_sqrt();

        let dx = inv.mul(&u1);
        let dxs = s.double().mul(&dx);

        let mut x = dxs.mul(&inv).mul(&v);
        let k = dxs.mul(&FieldElement::DECAF_FACTOR);
        x.conditional_negate(k.is_negative());

        let y = dx.mul(&u2);
        let z = FieldElement::ONE;
        let t = x.mul(&y);
        let pt = TwistedPoint { x, y, z, t };

        let valid = ok & pt.is_on_curve() & canonical & !s_is_neg;
        if bool::from(valid) {
            Some(Decaf448Point(pt))
        } else {
            None
        }
    }
}

/// Prime-order Decaf448 group element.
#[derive(Clone, Copy, Debug)]
pub struct Decaf448Point(pub(crate) TwistedPoint);

impl ConstantTimeEq for Decaf448Point {
    #[inline]
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0
            .x
            .mul(&other.0.y)
            .ct_eq(&self.0.y.mul(&other.0.x))
    }
}

impl PartialEq for Decaf448Point {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for Decaf448Point {}

/// RFC 9380 / RFC 9496 §5.3.4 Elligator2 map from a single `F_p` element onto Decaf448.
fn map_to_curve_decaf448(u: &FieldElement) -> TwistedPoint {
    let r = u.sqr().neg();
    let u0 = FieldElement::EDWARDS_D.mul(&r.sub(&FieldElement::ONE));
    let u1 = u0.add(&FieldElement::ONE).mul(&u0.sub(&r));

    let rhs = r.add(&FieldElement::ONE).mul(&u1);
    let (v, was_square) = FieldElement::sqrt_ratio_i(&FieldElement::ONE_MINUS_TWO_D, &rhs);

    let uv = u.mul(&v);
    let v_prime = FieldElement::conditional_select(&uv, &v, was_square);
    let mut sgn = FieldElement::MINUS_ONE;
    sgn.conditional_negate(was_square);

    let s = v_prime.mul(&r.add(&FieldElement::ONE));
    let s2 = s.sqr();
    let s_abs = FieldElement::conditional_select(&s, &s.neg(), s.is_negative());

    let w0 = s_abs.double();
    let w1 = s2.add(&FieldElement::ONE);
    let w2 = s2.sub(&FieldElement::ONE);
    let w3 = v_prime
        .mul(&s)
        .mul(&r.sub(&FieldElement::ONE))
        .mul_u64(78163)
        .add(&sgn);

    UntwistedPoint {
        x: w0.mul(&w3),
        y: w2.mul(&w1),
        z: w1.mul(&w3),
    }
    .to_twisted()
}

impl Decaf448Point {
    /// Canonical Decaf448 generator (matches RFC 9496 & `ed448-goldilocks-plus::DecafPoint::GENERATOR`).
    pub const BASEPOINT: Self = Self(TwistedPoint::BASEPOINT);
    /// Group identity element.
    pub const IDENTITY: Self = Self(TwistedPoint::IDENTITY);

    #[inline]
    pub fn is_identity(&self) -> bool {
        bool::from(self.ct_eq(&Self::IDENTITY))
    }

    /// Canonical 56-byte Decaf448 compression (RFC 9496 §5.3.2).
    pub fn compress(&self) -> CompressedDecaf448 {
        let x = self.0.x;
        let z = self.0.z;
        let t = self.0.t;

        let xx_tt = x.add(&t).mul(&x.sub(&t));
        // NEG_EDWARDS_D = 39081
        let (isr, _) = x.sqr().mul(&xx_tt).mul_u64(39081).inv_sqrt();
        let mut ratio = isr.mul(&xx_tt);
        let altx = ratio.mul(&FieldElement::DECAF_FACTOR);
        ratio.conditional_negate(altx.is_negative());
        let k = ratio.mul(&z).sub(&t);

        let mut s = k.mul_u64(39081).mul(&isr).mul(&x);
        let s_neg = s.is_negative();
        s.conditional_negate(s_neg);

        CompressedDecaf448(s.to_bytes())
    }

    /// Constant-time fixed-base scalar multiplication `scalar * BASEPOINT`.
    #[inline]
    pub fn mul_base(scalar: &Decaf448Scalar) -> Self {
        Self(TwistedPoint::mul_base_ct(&scalar.0))
    }

    /// Constant-time variable-base scalar multiplication `scalar * self`.
    #[inline]
    pub fn scalar_mul(&self, scalar: &Decaf448Scalar) -> Self {
        Self(self.0.mul_var_ct(&scalar.0))
    }

    #[inline]
    pub fn add(&self, rhs: &Self) -> Self {
        Self(self.0.add(&rhs.0))
    }

    #[inline]
    pub fn sub(&self, rhs: &Self) -> Self {
        Self(self.0.sub(&rhs.0))
    }

    #[inline]
    pub fn neg(&self) -> Self {
        Self(self.0.neg())
    }

    /// Hash-to-group from 112 uniform bytes (RFC 9496 §5.3.4, two Elligator2 maps summed).
    pub fn from_uniform_bytes(bytes: &[u8; 112]) -> Self {
        let mut lo = [0u8; 56];
        let mut hi = [0u8; 56];
        lo.copy_from_slice(&bytes[..56]);
        hi.copy_from_slice(&bytes[56..]);
        let u0 = FieldElement::from_bytes_mod_p(&lo);
        let u1 = FieldElement::from_bytes_mod_p(&hi);
        let q0 = map_to_curve_decaf448(&u0);
        let q1 = map_to_curve_decaf448(&u1);
        Self(q0.add(&q1))
    }
}

impl Add for Decaf448Point {
    type Output = Self;
    #[inline]
    fn add(self, rhs: Self) -> Self {
        Decaf448Point::add(&self, &rhs)
    }
}

impl Add<&Decaf448Point> for &Decaf448Point {
    type Output = Decaf448Point;
    #[inline]
    fn add(self, rhs: &Decaf448Point) -> Decaf448Point {
        Decaf448Point::add(self, rhs)
    }
}

impl Sub for Decaf448Point {
    type Output = Self;
    #[inline]
    fn sub(self, rhs: Self) -> Self {
        Decaf448Point::sub(&self, &rhs)
    }
}

impl Sub<&Decaf448Point> for &Decaf448Point {
    type Output = Decaf448Point;
    #[inline]
    fn sub(self, rhs: &Decaf448Point) -> Decaf448Point {
        Decaf448Point::sub(self, rhs)
    }
}

impl Neg for Decaf448Point {
    type Output = Self;
    #[inline]
    fn neg(self) -> Self {
        Decaf448Point::neg(&self)
    }
}

impl Mul<&Decaf448Scalar> for &Decaf448Point {
    type Output = Decaf448Point;
    #[inline]
    fn mul(self, rhs: &Decaf448Scalar) -> Decaf448Point {
        self.scalar_mul(rhs)
    }
}
