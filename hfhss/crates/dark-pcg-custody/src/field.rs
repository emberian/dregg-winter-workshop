// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `F_p61` (`p61 = 2^61 - 2^54 + 1`) and `B61Ext5 = F_p61[X]/(X^5 - X - 5)` re-exported directly
//! from `hfhss-wire::fp61` (`dsig-field`).

use crate::turboshake::TurboShake256;

pub use hfhss_wire::fp61::{
    add_p61 as add, decode_fp_u64 as decode_fp, from_i64_p61 as from_i64, mul_p61 as mul,
    neg_p61 as neg, reduce_p61_lt_2p61sq as reduce_lt_2p61sq, reduce_p61_u128 as reduce,
    sub_p61 as sub, to_centered_p61 as to_centered, DecodeError, Ext5, Fp, EXT_BYTES, P61,
};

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
    for i in 0..5 {
        let mut frame = [0; 40];
        frame[8 * i..8 * i + 8].copy_from_slice(&word);
        assert_eq!(decode_ext5(&frame), Err(DecodeError::UnreducedElement));
    }
}
