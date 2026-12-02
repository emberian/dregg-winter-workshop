// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `F_p61` (`p61 = 2^61 - 2^54 + 1`) and the quintic MAC field `B61Ext5 = F_p61[X]/(X^5 - X - 5)`.

use crate::turboshake::TurboShake256;

pub const P61: u64 = (1u64 << 61) - (1u64 << 54) + 1;
const MASK61: u64 = (1u64 << 61) - 1;

#[inline(always)]
pub fn add(a: u64, b: u64) -> u64 {
    debug_assert!(a < P61 && b < P61);
    let s = a + b;
    if s >= P61 { s - P61 } else { s }
}

#[inline(always)]
pub fn sub(a: u64, b: u64) -> u64 {
    debug_assert!(a < P61 && b < P61);
    if a >= b { a - b } else { a + P61 - b }
}

#[inline(always)]
pub fn neg(a: u64) -> u64 {
    if a == 0 { 0 } else { P61 - a }
}

const MASK54: u64 = (1u64 << 54) - 1;
const TWO_P61: u64 = 2 * P61;

/// Shift-only series-quotient reduction, exact on `x <= 2 p61^2 + (2^54 - 1) p61 - 1`
/// (`riesel_series_exact_domain`, `lean/Hfhss/DeepSoundness.lean`).
#[inline(always)]
pub fn reduce_lt_2p61sq(x: u128) -> u64 {
    let lo = x as u64;
    let c0 = lo & MASK54;
    let c1 = (lo >> 54) & 0x7f;
    let u = (x >> 61) as u64;
    let s = u + c1;
    let t1 = s + (s >> 7);
    let t2 = t1 + (t1 >> 14);
    let t3 = t2 + (t2 >> 28);
    let q_sub = (t3 + (t3 >> 56)) >> 7;
    let q = u + q_sub;
    let r = (s + q_sub) - (q_sub << 7);
    let z = (r << 54) + c0 + TWO_P61 - q;
    let z1 = if z >= TWO_P61 { z - TWO_P61 } else { z };
    if z1 >= P61 { z1 - P61 } else { z1 }
}

/// Exact reduction on all of `u128` (one `2^61 = 2^54 - 1` pre-fold).
#[inline(always)]
pub fn reduce(x: u128) -> u64 {
    let h = x >> 61;
    reduce_lt_2p61sq((x & (MASK61 as u128)) + (h << 54) - h)
}

#[inline(always)]
pub fn mul(a: u64, b: u64) -> u64 {
    debug_assert!(a < P61 && b < P61);
    reduce((a as u128) * (b as u128))
}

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DecodeError { InvalidLength, UnreducedElement }

impl From<std::array::TryFromSliceError> for DecodeError {
    fn from(_: std::array::TryFromSliceError) -> Self { Self::InvalidLength }
}

impl From<DecodeError> for std::io::Error {
    fn from(err: DecodeError) -> Self {
        Self::new(std::io::ErrorKind::InvalidData, match err {
            DecodeError::InvalidLength => "invalid field encoding length",
            DecodeError::UnreducedElement => "unreduced field element",
        })
    }
}

pub fn decode_fp(bytes: &[u8]) -> Result<u64, DecodeError> {
    let v = u64::from_le_bytes(bytes.try_into().map_err(|_| DecodeError::InvalidLength)?);
    if v >= P61 { Err(DecodeError::UnreducedElement) } else { Ok(v) }
}

pub fn decode_fps(bytes: &[u8]) -> Result<Vec<u64>, DecodeError> {
    if bytes.len() % 8 != 0 { return Err(DecodeError::InvalidLength); }
    bytes.chunks_exact(8).map(decode_fp).collect()
}

/// `B61Ext5 = F_p61[X]/(X^5 - X - 5)` (irreducible: `lean/Hfhss/SilentPcgAndRevocation.lean`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Ext5(pub [u64; 5]);

impl Ext5 {
    pub const ZERO: Self = Self([0; 5]);
    pub const ONE: Self = Self([1, 0, 0, 0, 0]);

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
        let mut c = [0u128; 9];
        for i in 0..5 {
            for j in 0..5 {
                c[i + j] += (mul(self.0[i], o.0[j])) as u128;
            }
        }
        // X^5 = X + 5, X^6 = X^2 + 5X, X^7 = X^3 + 5X^2, X^8 = X^4 + 5X^3
        let f = [
            c[0] + 5 * c[5],
            c[1] + c[5] + 5 * c[6],
            c[2] + c[6] + 5 * c[7],
            c[3] + c[7] + 5 * c[8],
            c[4] + c[8],
        ];
        Self(std::array::from_fn(|i| reduce(f[i])))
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
        if b.len() != 40 { return Err(DecodeError::InvalidLength); }
        let mut words = [0; 5];
        for (word, bytes) in words.iter_mut().zip(b.chunks_exact(8)) { *word = decode_fp(bytes)?; }
        Ok(Self(words))
    }
}

/// Signed embedding `Z -> F_p61` and centred lift back.
pub fn from_i64(v: i64) -> u64 {
    if v >= 0 { (v as u64) % P61 } else { neg(v.unsigned_abs() % P61) }
}

pub fn to_centered(v: u64) -> i64 {
    if v > P61 / 2 { -((P61 - v) as i64) } else { v as i64 }
}

#[test]
fn signed_minimum_embeds_canonically() {
    assert_eq!(from_i64(i64::MIN), (i64::MIN as i128).rem_euclid(P61 as i128) as u64);
}

#[test]
fn rejects_unreduced_elements_in_every_extension_coordinate() {
    let word = 17u64.wrapping_neg().to_le_bytes();
    assert_eq!(decode_fp(&word), Err(DecodeError::UnreducedElement));
    for i in 0..5 {
        let mut frame = [0; 40];
        frame[8*i..8*i+8].copy_from_slice(&word);
        assert_eq!(Ext5::from_bytes(&frame), Err(DecodeError::UnreducedElement));
    }
}
