// SPDX-License-Identifier: AGPL-3.0-or-later
//! Canonical bit-packed wire encodings for `Z_q` ring elements and centered keys.
//!
//! Ported self-contained from `pqtr-c1/src/pack.rs` (`alloc`-only, `#![forbid(unsafe_code)]`).

use super::alloc::vec::Vec;

use super::field::ModCtx;

/// Pack `vals` (each strictly `< 2^width`, `1 <= width <= 62`) LSB-first into `out`.
pub fn pack_bits(vals: &[u64], width: u32, out: &mut Vec<u8>) {
    assert!((1..=62).contains(&width));
    let mask = (1u64 << width) - 1;
    let total_bits = vals.len() * (width as usize);
    out.reserve(total_bits.div_ceil(8));
    let mut acc = 0u128;
    let mut bits = 0u32;
    for &v in vals {
        debug_assert_eq!(v & !mask, 0);
        acc |= ((v & mask) as u128) << bits;
        bits += width;
        while bits >= 8 {
            out.push((acc & 0xff) as u8);
            acc >>= 8;
            bits -= 8;
        }
    }
    if bits > 0 {
        out.push((acc & 0xff) as u8);
    }
}

/// Unpack `count` values of `width` bits each, rejecting non-zero padding bits
/// or values `>= upper_exclusive`.
pub fn unpack_bits(
    bytes: &[u8],
    count: usize,
    width: u32,
    upper_exclusive: u64,
) -> Option<Vec<u64>> {
    if !(1..=62).contains(&width) {
        return None;
    }
    let total_bits = count.checked_mul(width as usize)?;
    let expected_bytes = total_bits.div_ceil(8);
    if bytes.len() != expected_bytes {
        return None;
    }
    let mask = (1u128 << width) - 1;
    let mut out = Vec::with_capacity(count);
    let mut acc = 0u128;
    let mut bits = 0u32;
    let mut byte_idx = 0usize;
    for _ in 0..count {
        while bits < width {
            acc |= (bytes[byte_idx] as u128) << bits;
            bits += 8;
            byte_idx += 1;
        }
        let val = (acc & mask) as u64;
        if val >= upper_exclusive {
            return None;
        }
        out.push(val);
        acc >>= width;
        bits -= width;
    }
    if acc != 0 || byte_idx != expected_bytes {
        return None;
    }
    Some(out)
}

/// Pack centred values with the smallest two's-complement width that holds all of them.
/// Layout: one width byte, then `vals.len()` values of that width.
pub fn pack_centered(m: ModCtx, vals: &[u64], out: &mut Vec<u8>) {
    let max_abs = vals
        .iter()
        .map(|&v| m.to_centered(v).unsigned_abs())
        .max()
        .unwrap_or(0);
    let width = (65 - max_abs.leading_zeros()).clamp(2, 62);
    out.push(width as u8);
    let mask = (1u64 << width) - 1;
    let enc: Vec<u64> = vals
        .iter()
        .map(|&v| (m.to_centered(v) as u64) & mask)
        .collect();
    pack_bits(&enc, width, out);
}

/// Inverse of [`pack_centered`]; returns the values mod `q` and the number of bytes consumed.
pub fn unpack_centered(m: ModCtx, bytes: &[u8], count: usize) -> Option<(Vec<u64>, usize)> {
    let width = *bytes.first()? as u32;
    if !(2..=62).contains(&width) {
        return None;
    }
    let len = (count * width as usize).div_ceil(8);
    let raw = unpack_bits(bytes.get(1..1 + len)?, count, width, 1u64 << width)?;
    let sign = 1u64 << (width - 1);
    let half = (m.q >> 1) as i64;
    let mut out = Vec::with_capacity(count);
    for v in raw {
        let c = ((v ^ sign) as i64) - sign as i64;
        if c > half || c < -half {
            return None;
        }
        out.push(m.from_centered(c));
    }
    Some((out, 1 + len))
}
