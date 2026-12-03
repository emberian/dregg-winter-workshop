// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single authoritative Golomb-Rice + flat witness codec delegated to `dsig-lattice-pcs::golomb_rice`.

use alloc::vec::Vec;

pub use dsig_lattice_pcs::golomb_rice::{
    final_width, pack_l2_witness, unpack_l2_witness, unpack_l2_witness_into, WIDE_MAX_BITS,
};

#[inline(always)]
pub fn zigzag_encode(v: i64) -> Option<u64> {
    if v.unsigned_abs() >= (1u64 << 62) {
        return None;
    }
    Some(((v << 1) ^ (v >> 63)) as u64)
}

#[inline(always)]
pub fn zigzag_decode(u: u64) -> i64 {
    ((u >> 1) as i64) ^ (-((u & 1) as i64))
}

/// Flat width-prefixed signed packing matching `dsig-lattice-pcs::golomb_rice::pack_wide`.
pub fn pack_wide(z: &[i64]) -> Option<Vec<u8>> {
    let max_abs = z.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    let width = final_width(max_abs);
    if width > WIDE_MAX_BITS {
        return None;
    }
    let mask = if width == 64 {
        u128::from(u64::MAX)
    } else {
        (1u128 << width) - 1
    };
    let mut out = Vec::with_capacity(1 + (z.len() * width as usize).div_ceil(8));
    out.push(width as u8);
    let (mut acc, mut n) = (0u128, 0u32);
    for &v in z {
        acc |= ((v as i128 as u128) & mask) << n;
        n += width;
        while n >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            n -= 8;
        }
    }
    if n > 0 {
        out.push(acc as u8);
    }
    Some(out)
}

/// Canonical inverse of [`pack_wide`].
pub fn unpack_wide(bytes: &[u8], count: usize) -> Option<Vec<i64>> {
    let (&width, body) = bytes.split_first()?;
    let width = width as u32;
    if !(2..=WIDE_MAX_BITS).contains(&width)
        || body.len() != count.checked_mul(width as usize)?.div_ceil(8)
    {
        return None;
    }
    let mask = if width == 64 {
        u128::from(u64::MAX)
    } else {
        (1u128 << width) - 1
    };
    let shift = 128 - width;
    let mut out = Vec::with_capacity(count);
    let mut src = body.iter();
    let (mut acc, mut n) = (0u128, 0u32);
    for _ in 0..count {
        while n < width {
            acc |= (*src.next()? as u128) << n;
            n += 8;
        }
        out.push((((acc & mask) << shift) as i128 >> shift) as i64);
        acc >>= width;
        n -= width;
    }
    if acc != 0 || src.next().is_some() {
        return None;
    }
    let max_abs = out.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    (final_width(max_abs) == width).then_some(out)
}
