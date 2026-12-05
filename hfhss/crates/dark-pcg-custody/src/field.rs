// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `F_p61` (`p61 = 2^61 - 2^54 + 1`) and `B61Ext5 = F_p61[X]/(X^5 - X - 5)` backed by `hfhss-wire::fp61`.

use crate::turboshake::TurboShake256;

pub use hfhss_wire::fp61::{
    add_p61 as add, decode_fp_u64 as decode_fp, from_i64_p61 as from_i64, mul_p61 as mul,
    neg_p61 as neg, reduce_p61_lt_2p61sq as reduce_lt_2p61sq, reduce_p61_u128 as reduce,
    sub_p61 as sub, to_centered_p61 as to_centered, DecodeError, P61,
};

const MASK61: u64 = (1u64 << 61) - 1;

pub fn pow(mut b: u64, mut e: u64) -> u64 {
    let mut r = 1u64;
    while e > 0 {
        if e & 1 == 1 {
            r = mul(r, b);
        }
        b = mul(b, b);
        e >>= 1;
    }
    r
}

pub fn inv(a: u64) -> u64 {
    assert!(a != 0);
    pow(a, P61 - 2)
}

/// Uniform `F_p61` element from an XOF by rejection sampling on 61-bit words.
pub fn sample(xof: &mut TurboShake256) -> u64 {
    loop {
        let v = xof.squeeze_u64() & MASK61;
        if v < P61 {
            return v;
        }
    }
}

pub fn sample_nonzero(xof: &mut TurboShake256) -> u64 {
    loop {
        let v = sample(xof);
        if v != 0 {
            return v;
        }
    }
}

pub fn decode_fps(bytes: &[u8]) -> Result<Vec<u64>, DecodeError> {
    if bytes.len() % 8 != 0 {
        return Err(DecodeError::InvalidLength);
    }
    bytes.chunks_exact(8).map(decode_fp).collect()
}

/// `B61Ext5 = F_p61[X]/(X^5 - X - 5)` wrapping `hfhss_wire::fp61::Ext5` with raw `[u64; 5]` access.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Ext5(pub [u64; 5]);

impl Ext5 {
    pub const ZERO: Self = Self([0; 5]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);

    #[inline]
    pub fn to_wire(self) -> Option<hfhss_wire::fp61::Ext5> {
        hfhss_wire::fp61::ext5_from_raw_u64s(self.0)
    }

    #[inline]
    pub fn from_wire(w: hfhss_wire::fp61::Ext5) -> Self {
        Self(hfhss_wire::fp61::ext5_to_raw_u64s(w))
    }

    pub fn add(self, o: Self) -> Self {
        Self(std::array::from_fn(|i| add(self.0[i], o.0[i])))
    }

    pub fn sub(self, o: Self) -> Self {
        Self(std::array::from_fn(|i| sub(self.0[i], o.0[i])))
    }

    pub fn neg(self) -> Self {
        Self(std::array::from_fn(|i| neg(self.0[i])))
    }

    pub fn scale(self, s: u64) -> Self {
        Self(std::array::from_fn(|i| mul(self.0[i], s)))
    }

    pub fn mul(self, o: Self) -> Self {
        let a = hfhss_wire::fp61::ext5_from_raw_u64s(self.0).expect("canonical Ext5");
        let b = hfhss_wire::fp61::ext5_from_raw_u64s(o.0).expect("canonical Ext5");
        Self(hfhss_wire::fp61::ext5_to_raw_u64s(a * b))
    }

    pub fn sample(xof: &mut TurboShake256) -> Self {
        Self(std::array::from_fn(|_| sample(xof)))
    }

    pub fn to_bytes(self) -> [u8; 40] {
        let mut b = [0u8; 40];
        for i in 0..5 {
            b[8 * i..8 * i + 8].copy_from_slice(&self.0[i].to_le_bytes());
        }
        b
    }

    pub fn from_bytes(b: &[u8]) -> Result<Self, DecodeError> {
        if b.len() != 40 {
            return Err(DecodeError::InvalidLength);
        }
        let mut words = [0; 5];
        for (word, bytes) in words.iter_mut().zip(b.chunks_exact(8)) {
            *word = decode_fp(bytes)?;
        }
        Ok(Self(words))
    }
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
    for i in 0..5 {
        let mut frame = [0; 40];
        frame[8 * i..8 * i + 8].copy_from_slice(&word);
        assert_eq!(Ext5::from_bytes(&frame), Err(DecodeError::UnreducedElement));
    }
}
