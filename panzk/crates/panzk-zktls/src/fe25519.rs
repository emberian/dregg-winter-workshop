//! The field of `Curve25519`, integers modulo `p = 2^255 - 19`, and the affine Montgomery form of
//! the curve, as the dealerless handshake's shared `X25519` needs them: additive shares of field
//! elements are added and multiplied by the seats, and a seat's point is handed to that
//! computation as its affine coordinates `(u, v)` on `v^2 = u^3 + 486662 u^2 + u`.
//!
//! Scalar multiplication is not done here: it is `curve25519-dalek`'s, in constant time, on the
//! Edwards form, and [`montgomery_affine`] carries the result over with the birational map.
//! The arithmetic below has no secret-dependent branch or index except where a function says so.

use core::ops::{Add, AddAssign, Mul, Neg, Sub, SubAssign};

use curve25519_dalek::edwards::EdwardsPoint;

/// An element of `GF(2^255 - 19)`: four little-endian limbs, always below the prime. Elements are
/// often secret shares, so they are printable in this crate's tests only.
#[derive(Clone, Copy, PartialEq, Eq)]
#[cfg_attr(test, derive(Debug))]
pub struct Fe([u64; 4]);

/// The prime, little-endian limbs.
pub const PRIME: [u64; 4] = [0xFFFF_FFFF_FFFF_FFED, u64::MAX, u64::MAX, 0x7FFF_FFFF_FFFF_FFFF];
/// The Montgomery coefficient `A` of `Curve25519`.
const MONTGOMERY_A: u64 = 486_662;

/// `a - p` if `a >= p`, else `a`, for `a < 2^256`.
fn reduce_once(a: [u64; 4]) -> [u64; 4] {
    let mut out = [0u64; 4];
    let mut borrow = 0u64;
    for i in 0..4 {
        let (d1, b1) = a[i].overflowing_sub(PRIME[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        out[i] = d2;
        borrow = (b1 | b2) as u64;
    }
    // borrow == 1 exactly when a < p: keep a.
    let keep = borrow.wrapping_neg();
    core::array::from_fn(|i| (a[i] & keep) | (out[i] & !keep))
}

impl Fe {
    pub const ZERO: Fe = Fe([0; 4]);
    pub const ONE: Fe = Fe([1, 0, 0, 0]);

    pub const fn from_u64(v: u64) -> Fe {
        Fe([v, 0, 0, 0])
    }

    /// The element of a little-endian 32-byte string, its top bit ignored and the rest reduced, as
    /// RFC 7748 §5 reads a u-coordinate.
    pub fn from_bytes(bytes: &[u8; 32]) -> Fe {
        let mut limbs: [u64; 4] = core::array::from_fn(|i| u64::from_le_bytes(bytes[8 * i..8 * i + 8].try_into().unwrap()));
        limbs[3] &= 0x7FFF_FFFF_FFFF_FFFF;
        Fe(reduce_once(limbs))
    }

    pub fn to_bytes(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for (chunk, limb) in out.chunks_mut(8).zip(self.0) {
            chunk.copy_from_slice(&limb.to_le_bytes());
        }
        out
    }

    /// The canonical integer, little-endian limbs: 255 bits.
    pub fn limbs(self) -> [u64; 4] {
        self.0
    }

    /// An element from 384 uniform bits, within `2^-128` of uniform.
    pub fn from_wide(limbs: [u128; 3]) -> Fe {
        let part = |v: u128| Fe([v as u64, (v >> 64) as u64, 0, 0]);
        let shift = Fe([0, 0, 1, 0]);
        (part(limbs[2]) * shift + part(limbs[1])) * shift + part(limbs[0])
    }

    pub fn is_zero(self) -> bool {
        self.0 == [0; 4]
    }

    pub fn double(self) -> Fe {
        self + self
    }

    pub fn square(self) -> Fe {
        self * self
    }

    /// `self^exponent` for a public exponent.
    fn pow(self, exponent: &[u64; 4]) -> Fe {
        let mut result = Fe::ONE;
        for i in (0..256).rev() {
            result = result.square();
            if (exponent[i / 64] >> (i % 64)) & 1 == 1 {
                result = result * self;
            }
        }
        result
    }

    /// The inverse, or zero for zero: `self^(p - 2)`.
    pub fn invert(self) -> Fe {
        self.pow(&[PRIME[0] - 2, PRIME[1], PRIME[2], PRIME[3]])
    }

    /// A square root if there is one (`p = 5 mod 8`). Which of the two roots is returned is a
    /// function of `self` alone. Branches on whether the candidate is a root.
    pub fn sqrt(self) -> Option<Fe> {
        // (p + 3) / 8 = 2^252 - 2, and sqrt(-1) = 2^((p - 1) / 4).
        let candidate = self.pow(&[0xFFFF_FFFF_FFFF_FFFE, u64::MAX, u64::MAX, 0x0FFF_FFFF_FFFF_FFFF]);
        if candidate.square() == self {
            return Some(candidate);
        }
        let root_of_minus_one = Fe::from_u64(2).pow(&[0xFFFF_FFFF_FFFF_FFFB, u64::MAX, u64::MAX, 0x1FFF_FFFF_FFFF_FFFF]);
        let other = candidate * root_of_minus_one;
        (other.square() == self).then_some(other)
    }
}

impl Add for Fe {
    type Output = Fe;
    fn add(self, rhs: Fe) -> Fe {
        // Both are below 2^255, so the sum fits four limbs.
        let mut out = [0u64; 4];
        let mut carry = 0u64;
        for i in 0..4 {
            let (s1, c1) = self.0[i].overflowing_add(rhs.0[i]);
            let (s2, c2) = s1.overflowing_add(carry);
            out[i] = s2;
            carry = (c1 | c2) as u64;
        }
        Fe(reduce_once(out))
    }
}

impl Neg for Fe {
    type Output = Fe;
    fn neg(self) -> Fe {
        // p - self, and p -> 0 for zero.
        let mut out = [0u64; 4];
        let mut borrow = 0u64;
        for i in 0..4 {
            let (d1, b1) = PRIME[i].overflowing_sub(self.0[i]);
            let (d2, b2) = d1.overflowing_sub(borrow);
            out[i] = d2;
            borrow = (b1 | b2) as u64;
        }
        Fe(reduce_once(out))
    }
}

impl Sub for Fe {
    type Output = Fe;
    fn sub(self, rhs: Fe) -> Fe {
        self + (-rhs)
    }
}

impl Mul for Fe {
    type Output = Fe;
    fn mul(self, rhs: Fe) -> Fe {
        let mut wide = [0u64; 8];
        for i in 0..4 {
            let mut carry = 0u128;
            for j in 0..4 {
                let t = self.0[i] as u128 * rhs.0[j] as u128 + wide[i + j] as u128 + carry;
                wide[i + j] = t as u64;
                carry = t >> 64;
            }
            wide[i + 4] = carry as u64;
        }
        // 2^256 = 38 mod p: fold the high half in, then the carry of that, then the last carry.
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let t = wide[i] as u128 + 38 * wide[i + 4] as u128 + carry;
            out[i] = t as u64;
            carry = t >> 64;
        }
        for _ in 0..2 {
            let mut fold = 38 * carry;
            for limb in out.iter_mut() {
                let t = *limb as u128 + fold;
                *limb = t as u64;
                fold = t >> 64;
            }
            carry = fold;
        }
        Fe(reduce_once(reduce_once(out)))
    }
}

impl AddAssign for Fe {
    fn add_assign(&mut self, rhs: Fe) {
        *self = *self + rhs;
    }
}

impl SubAssign for Fe {
    fn sub_assign(&mut self, rhs: Fe) {
        *self = *self - rhs;
    }
}

/// The affine Montgomery coordinates `(u, v)` of a point of the prime-order subgroup given in
/// Edwards form, by the birational map `u = (1 + y) / (1 - y)`, `v = c u / x` with
/// `c = sqrt(-486664)`. `None` for the identity, which has no affine image.
///
/// The map is a group isomorphism away from the identity, so sums of images are images of sums:
/// that is what lets each seat map its own point and the seats add the images on shares.
pub fn montgomery_affine(point: &EdwardsPoint) -> Option<(Fe, Fe)> {
    let compressed = point.compress().to_bytes();
    let y = Fe::from_bytes(&compressed);
    let x_is_odd = compressed[31] >> 7 == 1;
    if y == Fe::ONE {
        return None;
    }
    // x^2 = (y^2 - 1) / (d y^2 + 1) with d = -121665 / 121666.
    let d = -(Fe::from_u64(121_665) * Fe::from_u64(121_666).invert());
    let y2 = y.square();
    let mut x = ((y2 - Fe::ONE) * (d * y2 + Fe::ONE).invert()).sqrt()?;
    if (x.0[0] & 1 == 1) != x_is_odd {
        x = -x;
    }
    if x.is_zero() {
        return None;
    }
    let u = (Fe::ONE + y) * (Fe::ONE - y).invert();
    let c = (-Fe::from_u64(486_664)).sqrt()?;
    Some((u, c * u * x.invert()))
}

/// Whether `(u, v)` is on the curve `v^2 = u^3 + A u^2 + u`.
pub fn on_curve(u: Fe, v: Fe) -> bool {
    v.square() == (u.square() + Fe::from_u64(MONTGOMERY_A) * u + Fe::ONE) * u
}

/// The Montgomery coefficient `A` as a field element: `u3 = slope^2 - A - u1 - u2`.
pub fn montgomery_a() -> Fe {
    Fe::from_u64(MONTGOMERY_A)
}

#[cfg(test)]
mod tests {
    use super::*;
    use curve25519_dalek::constants::ED25519_BASEPOINT_POINT;
    use curve25519_dalek::scalar::Scalar;
    use dsig_field::rng::XofRng;

    fn random(rng: &mut XofRng) -> Fe {
        let mut bytes = [0u8; 32];
        rng.fill(&mut bytes);
        Fe::from_bytes(&bytes)
    }

    #[test]
    fn field_arithmetic_holds_its_laws_at_the_edges_and_at_random() {
        let mut rng = XofRng::from_seed([0x25; 32]);
        let minus_one = -Fe::ONE;
        assert_eq!(minus_one.limbs(), [PRIME[0] - 1, PRIME[1], PRIME[2], PRIME[3]]);
        assert_eq!(minus_one + Fe::ONE, Fe::ZERO);
        assert_eq!(minus_one * minus_one, Fe::ONE);
        assert_eq!(-Fe::ZERO, Fe::ZERO);
        // 2^255 = 19: the top bit of an encoding is ignored, the rest is reduced.
        let mut all_ones = [0xFF; 32];
        assert_eq!(Fe::from_bytes(&all_ones), Fe::from_u64(18));
        all_ones[31] = 0x7F;
        assert_eq!(Fe::from_bytes(&all_ones), Fe::from_u64(18));
        assert_eq!(Fe::from_wide([0, 0, 1]), Fe::from_u64(38));
        for _ in 0..200 {
            let (a, b, c) = (random(&mut rng), random(&mut rng), random(&mut rng));
            assert_eq!((a + b) * c, a * c + b * c);
            assert_eq!((a * b) * c, a * (b * c));
            assert_eq!(a - b + b, a);
            assert_eq!(Fe::from_bytes(&a.to_bytes()), a);
            if !a.is_zero() {
                assert_eq!(a * a.invert(), Fe::ONE);
            }
            let square = a.square();
            let root = square.sqrt().unwrap();
            assert!(root == a || root == -a);
        }
        // 2 is not a square modulo p.
        assert!(Fe::from_u64(2).sqrt().is_none());
    }

    #[test]
    fn the_montgomery_image_is_on_the_curve_matches_dalek_and_adds_like_the_group() {
        let mut rng = XofRng::from_seed([0x26; 32]);
        let point = |rng: &mut XofRng| {
            let mut wide = [0u8; 64];
            rng.fill(&mut wide);
            ED25519_BASEPOINT_POINT * Scalar::from_bytes_mod_order_wide(&wide)
        };
        assert!(montgomery_affine(&(ED25519_BASEPOINT_POINT * Scalar::ZERO)).is_none());
        // The base point's u-coordinate is 9.
        assert_eq!(montgomery_affine(&ED25519_BASEPOINT_POINT).unwrap().0, Fe::from_u64(9));
        for _ in 0..20 {
            let (p, q) = (point(&mut rng), point(&mut rng));
            let ((u1, v1), (u2, v2)) = (montgomery_affine(&p).unwrap(), montgomery_affine(&q).unwrap());
            assert!(on_curve(u1, v1) && on_curve(u2, v2));
            assert_eq!(u1.to_bytes(), p.to_montgomery().to_bytes());
            // The affine addition law on the images is the image of the sum, v included.
            let slope = (v2 - v1) * (u2 - u1).invert();
            let u3 = slope.square() - montgomery_a() - u1 - u2;
            let v3 = slope * (u1 - u3) - v1;
            assert_eq!((u3, v3), montgomery_affine(&(p + q)).unwrap());
            // Negation is v -> -v.
            assert_eq!(montgomery_affine(&(-p)).unwrap(), (u1, -v1));
        }
    }
}
