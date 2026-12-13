// SPDX-License-Identifier: AGPL-3.0-or-later
//! `F_p61` (`p61 = 2^61 - 2^54 + 1`), `Ext3 = F_p61[X]/(X^3 + X + 1)` (`|Ext3| > 2^182.96`),
//! and `B61Ext5 = F_p61[X]/(X^5 - X - 5)` (`|Ext5| > 2^304`).

use zeroize::Zeroize;

use crate::turboshake::TurboShake256;

pub use hfhss_wire::fp61::{
    add_p61 as add, decode_fp_u64 as decode_fp, from_i64_p61 as from_i64, mul_p61 as mul,
    neg_p61 as neg, reduce_p61_lt_2p61sq as reduce_lt_2p61sq, reduce_p61_u128 as reduce,
    sub_p61 as sub, to_centered_p61 as to_centered, DecodeError, Ext5, Fp, EXT_BYTES, P61,
};

pub const EXT3_BYTES: usize = 24;

/// Cubic extension element `c0 + c1*X + c2*X^2` in `F_p61[X] / (X^3 + X + 1)` (`p61^3 > 2^{182.96}`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Ext3(pub [u64; 3]);

impl Zeroize for Ext3 {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl Ext3 {
    pub const ZERO: Self = Self([0, 0, 0]);
    pub const ONE: Self = Self([1, 0, 0]);

    #[inline]
    pub const fn from_base(c0: u64) -> Self {
        Self([c0, 0, 0])
    }

    #[inline]
    pub fn add(self, rhs: Self) -> Self {
        Self([
            add(self.0[0], rhs.0[0]),
            add(self.0[1], rhs.0[1]),
            add(self.0[2], rhs.0[2]),
        ])
    }

    #[inline]
    pub fn sub(self, rhs: Self) -> Self {
        Self([
            sub(self.0[0], rhs.0[0]),
            sub(self.0[1], rhs.0[1]),
            sub(self.0[2], rhs.0[2]),
        ])
    }

    #[inline]
    pub fn scale_base(self, s: u64) -> Self {
        Self([
            mul(self.0[0], s),
            mul(self.0[1], s),
            mul(self.0[2], s),
        ])
    }

    /// Multiply modulo `X^3 + X + 1` (`X^3 = -X - 1`, `X^4 = -X^2 - X`).
    #[inline]
    pub fn mul(self, rhs: Self) -> Self {
        let [a0, a1, a2] = self.0;
        let [b0, b1, b2] = rhs.0;
        let d0 = (a0 as u128) * (b0 as u128);
        let d1 = (a0 as u128) * (b1 as u128) + (a1 as u128) * (b0 as u128);
        let d2 = (a0 as u128) * (b2 as u128) + (a1 as u128) * (b1 as u128) + (a2 as u128) * (b0 as u128);
        let d3 = (a1 as u128) * (b2 as u128) + (a2 as u128) * (b1 as u128);
        let d4 = (a2 as u128) * (b2 as u128);
        let r0 = sub(reduce(d0), reduce(d3));
        let r1 = sub(reduce(d1), reduce(d3 + d4));
        let r2 = sub(reduce(d2), reduce(d4));
        Self([r0, r1, r2])
    }

    /// Multiplicative inverse in `F_p61[X] / (X^3 + X + 1)`, or `None` for `ZERO`.
    pub fn inv(self) -> Option<Self> {
        let [a0, a1, a2] = self.0;
        if a0 == 0 && a1 == 0 && a2 == 0 {
            return None;
        }
        let d = sub(a0, a2);
        let c0 = add(add(mul(d, d), mul(a1, a1)), mul(a1, a2));
        let c1 = neg(add(mul(a0, a1), mul(a2, a2)));
        let c2 = add(sub(mul(a1, a1), mul(a0, a2)), mul(a2, a2));
        let det = sub(sub(mul(a0, c0), mul(a2, c1)), mul(a1, c2));
        if det == 0 {
            return None;
        }
        let inv_det = inv(det);
        Some(Self([
            mul(c0, inv_det),
            mul(c1, inv_det),
            mul(c2, inv_det),
        ]))
    }

    #[inline]
    pub fn to_bytes(self) -> [u8; EXT3_BYTES] {
        let mut out = [0u8; EXT3_BYTES];
        out[0..8].copy_from_slice(&self.0[0].to_le_bytes());
        out[8..16].copy_from_slice(&self.0[1].to_le_bytes());
        out[16..24].copy_from_slice(&self.0[2].to_le_bytes());
        out
    }
}

#[inline]
pub fn pow(b: u64, e: u64) -> u64 {
    Fp::new(b).pow(e).value()
}

#[inline]
pub fn inv(a: u64) -> u64 {
    assert!(a != 0);
    Fp::new(a).inverse().value()
}

/// Uniform `F_p61` element from an XOF by rejection sampling on 61-bit words.
#[inline]
pub fn sample(xof: &mut TurboShake256) -> u64 {
    xof.squeeze_fp().value()
}

#[inline]
pub fn sample_nonzero(xof: &mut TurboShake256) -> u64 {
    loop {
        let v = sample(xof);
        if v != 0 {
            return v;
        }
    }
}

/// Uniform `Ext3` element from an XOF (three independent rejection-sampled `F_p61` limbs).
#[inline]
pub fn sample_ext3(xof: &mut TurboShake256) -> Ext3 {
    Ext3([sample(xof), sample(xof), sample(xof)])
}

/// Uniform non-zero `Ext3` element from an XOF.
#[inline]
pub fn sample_nonzero_ext3(xof: &mut TurboShake256) -> Ext3 {
    loop {
        let v = sample_ext3(xof);
        if v != Ext3::ZERO {
            return v;
        }
    }
}

/// Uniform `Ext5` element from an XOF (five independent rejection-sampled `F_p61` limbs).
#[inline]
pub fn sample_ext5(xof: &mut TurboShake256) -> Ext5 {
    xof.squeeze_ext5()
}

pub fn decode_fps(bytes: &[u8]) -> Result<Vec<u64>, DecodeError> {
    if bytes.len() % 8 != 0 {
        return Err(DecodeError::InvalidLength);
    }
    bytes.chunks_exact(8).map(decode_fp).collect()
}

/// Strict canonical decoding of a 24-byte `Ext3` element distinguishing length vs range errors.
#[inline]
pub fn decode_ext3(bytes: &[u8]) -> Result<Ext3, DecodeError> {
    if bytes.len() != EXT3_BYTES {
        return Err(DecodeError::InvalidLength);
    }
    Ok(Ext3([
        decode_fp(&bytes[0..8])?,
        decode_fp(&bytes[8..16])?,
        decode_fp(&bytes[16..24])?,
    ]))
}

/// Strict canonical decoding of a 40-byte `Ext5` element distinguishing length vs range errors.
#[inline]
pub fn decode_ext5(bytes: &[u8]) -> Result<Ext5, DecodeError> {
    let arr: &[u8; EXT_BYTES] = bytes.try_into().map_err(|_| DecodeError::InvalidLength)?;
    Ext5::from_bytes(arr).ok_or(DecodeError::UnreducedElement)
}

#[test]
fn signed_minimum_embeds_canonically() {
    assert_eq!(
        from_i64(i64::MIN),
        (i64::MIN as i128).rem_euclid(P61 as i128) as u64
    );
}

#[test]
fn rejects_unreduced_elements_in_every_extension_coordinate() {
    let word = 17u64.wrapping_neg().to_le_bytes();
    assert_eq!(decode_fp(&word), Err(DecodeError::UnreducedElement));
    for i in 0..3 {
        let mut frame = [0; 24];
        frame[8 * i..8 * i + 8].copy_from_slice(&word);
        assert_eq!(decode_ext3(&frame), Err(DecodeError::UnreducedElement));
    }
    assert_eq!(decode_ext3(&[0u8; 23]), Err(DecodeError::InvalidLength));
    for i in 0..5 {
        let mut frame = [0; 40];
        frame[8 * i..8 * i + 8].copy_from_slice(&word);
        assert_eq!(decode_ext5(&frame), Err(DecodeError::UnreducedElement));
    }
}

#[test]
fn ext3_distributivity_inverses_and_nonzero_sampling() {
    let mut h = TurboShake256::new(0x33);
    h.absorb(b"ext3-field-axioms");
    for _ in 0..128 {
        let a = sample_nonzero_ext3(&mut h);
        let b = sample_ext3(&mut h);
        let c = sample_ext3(&mut h);
        assert_ne!(a, Ext3::ZERO);
        assert_eq!(a.mul(b), b.mul(a));
        assert_eq!(a.mul(b).mul(c), a.mul(b.mul(c)));
        assert_eq!(a.mul(b.add(c)), a.mul(b).add(a.mul(c)));
        assert_eq!(a.add(b).sub(b), a);
        let ai = a.inv().expect("Ext3 must be a field over F_p61");
        assert_eq!(a.mul(ai), Ext3::ONE);
        assert_eq!(decode_ext3(&a.to_bytes()), Ok(a));
    }
    let x = Ext3([0, 1, 0]);
    // X^3 + X + 1 == 0
    assert_eq!(x.mul(x).mul(x).add(x).add(Ext3::ONE), Ext3::ZERO);
    assert_eq!(Ext3::ZERO.inv(), None);
}
