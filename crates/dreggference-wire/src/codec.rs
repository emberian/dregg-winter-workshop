// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Canonical signed packing (`pack_wide` / `unpack_wide`) and Golomb-Rice + flat fallback
//! (`pack_l2_witness` / `unpack_l2_witness`) matching `dsig-v2/crates/dsig-lattice-pcs/src/{tail,outer_lab}.rs`
//! bit-for-bit (including non-minimal rejection, trailing-bit rejection, and mode `0x80` tie-break).

use alloc::vec;
use alloc::vec::Vec;

/// Widest signed field width for `pack_wide` / `unpack_wide`.
pub const WIDE_MAX_BITS: u32 = 64;

/// Signed field width: `bitlen(max |z|) + 1` (at least `2`).
#[inline(always)]
pub const fn final_width(max_abs: u64) -> u32 {
    let len = 64 - max_abs.leading_zeros();
    (if len == 0 { 1 } else { len }) + 1
}

/// Flat width-prefixed signed packing matching `dsig-v2::tail::pack_wide`.
pub fn pack_wide(z: &[i64]) -> Option<Vec<u8>> {
    let max_abs = z.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    let width = final_width(max_abs);
    if width > WIDE_MAX_BITS {
        return None;
    }
    let mask = (1u128 << width) - 1;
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

/// Canonical inverse of [`pack_wide`]. Rejects wrong length, nonzero pad bits, invalid width,
/// and non-minimal widths.
pub fn unpack_wide(bytes: &[u8], count: usize) -> Option<Vec<i64>> {
    let (&width, body) = bytes.split_first()?;
    let width = width as u32;
    if !(2..=WIDE_MAX_BITS).contains(&width)
        || body.len() != count.checked_mul(width as usize)?.div_ceil(8)
    {
        return None;
    }
    let mask = (1u128 << width) - 1;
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

fn best_gr_k(us: &[u64]) -> (u8, usize) {
    // For any `k >= bitlen(max_u)`, every `u >> k == 0`, so `total_bits = len * (k + 1)` is
    // strictly increasing in `k` and can never beat `k = bitlen(max_u)`.
    let max_u = us.iter().copied().max().unwrap_or(0);
    let k_max = (64 - max_u.leading_zeros()).min(61) as u8;
    let mut best_k = 0u8;
    let mut best_bits = usize::MAX;
    for k in 0u8..=k_max {
        let mut total_bits = 0usize;
        let mut overflow = false;
        let base_add = k as usize + 1;
        for &u in us {
            let q = u >> k;
            let add = usize::try_from(q).ok().and_then(|qv| qv.checked_add(base_add));
            match add.and_then(|a| total_bits.checked_add(a)) {
                Some(v) if v < best_bits => total_bits = v,
                _ => {
                    overflow = true;
                    break;
                }
            }
        }
        if !overflow && total_bits < best_bits {
            best_bits = total_bits;
            best_k = k;
        }
    }
    (best_k, 1 + best_bits.div_ceil(8))
}

fn encode_gr_with_k(us: &[u64], k: u8) -> Vec<u8> {
    let mask = if k == 0 { 0 } else { (1u64 << k) - 1 };
    let mut out = vec![k];
    let (mut acc, mut n) = (0u128, 0u32);
    let flush = |out: &mut Vec<u8>, acc: &mut u128, n: &mut u32| {
        while *n >= 8 {
            out.push(*acc as u8);
            *acc >>= 8;
            *n -= 8;
        }
    };
    for &u in us {
        if k > 0 {
            acc |= ((u & mask) as u128) << n;
            n += k as u32;
            flush(&mut out, &mut acc, &mut n);
        }
        let mut q = u >> k;
        while q >= 64 {
            n += 64;
            flush(&mut out, &mut acc, &mut n);
            q -= 64;
        }
        n += q as u32;
        flush(&mut out, &mut acc, &mut n);
        acc |= 1u128 << n;
        n += 1;
        flush(&mut out, &mut acc, &mut n);
    }
    if n > 0 {
        out.push(acc as u8);
    }
    out
}

/// Canonical compact encoding of an `l_2`-bounded signed vector.
/// Chooses the strictly shorter of optimal Golomb-Rice (`0..=61`) and flat `pack_wide` (`0x80`),
/// breaking ties in favor of Golomb-Rice.
pub fn pack_l2_witness(z: &[i64]) -> Option<Vec<u8>> {
    let mut us = Vec::with_capacity(z.len());
    for &v in z {
        us.push(zigzag_encode(v)?);
    }
    let (k, gr_len) = best_gr_k(&us);
    let flat = pack_wide(z)?;
    if flat.len() + 1 < gr_len {
        let mut out = Vec::with_capacity(1 + flat.len());
        out.push(0x80);
        out.extend_from_slice(&flat);
        Some(out)
    } else {
        let gr = encode_gr_with_k(&us, k);
        debug_assert_eq!(gr.len(), gr_len);
        Some(gr)
    }
}

/// Canonical inverse of [`pack_l2_witness`] matching `outer_lab.rs` (`6f918e3`) bit-for-bit.
/// Rejects truncated inputs, trailing bytes, nonzero padding bits, out-of-range values,
/// non-optimal Golomb-Rice `k`, and mode `0x80` ties or non-minimal flat fallbacks.
pub fn unpack_l2_witness(bytes: &[u8], count: usize) -> Option<Vec<i64>> {
    let (&mode, body) = bytes.split_first()?;
    if mode == 0x80 {
        let vals = unpack_wide(body, count)?;
        let mut us = Vec::with_capacity(count);
        for &v in &vals {
            us.push(zigzag_encode(v)?);
        }
        let (_, gr_len) = best_gr_k(&us);
        return (body.len() + 1 < gr_len).then_some(vals);
    }
    if mode > 61 {
        return None;
    }
    let k = mode as u32;
    let mask = if k == 0 { 0 } else { (1u128 << k) - 1 };
    let max_q = (1u64 << (63 - k)) - 1;
    if count.checked_mul(k as usize + 1)?.div_ceil(8) > body.len() {
        return None;
    }
    let mut us = Vec::with_capacity(count);
    let mut src = body.iter();
    let (mut acc, mut n) = (0u128, 0u32);
    for _ in 0..count {
        let rem = if k > 0 {
            while n < k {
                acc |= (*src.next()? as u128) << n;
                n += 8;
            }
            let r = (acc & mask) as u64;
            acc >>= k;
            n -= k;
            r
        } else {
            0
        };
        let mut q = 0u64;
        loop {
            if n == 0 {
                acc = *src.next()? as u128;
                n = 8;
            }
            if acc == 0 {
                q = q.checked_add(n as u64)?;
                if q > max_q {
                    return None;
                }
                n = 0;
            } else {
                let tz = acc.trailing_zeros();
                q = q.checked_add(tz as u64)?;
                if q > max_q {
                    return None;
                }
                acc >>= tz + 1;
                n -= tz + 1;
                break;
            }
        }
        let u = (q << k) | rem;
        let v = zigzag_decode(u);
        if v.unsigned_abs() >= (1u64 << 62) {
            return None;
        }
        us.push(u);
    }
    if acc != 0 || src.next().is_some() {
        return None;
    }
    let (opt_k, gr_len) = best_gr_k(&us);
    if opt_k != mode || bytes.len() != gr_len {
        return None;
    }
    let vals: Vec<i64> = us.into_iter().map(zigzag_decode).collect();
    // Exact flat encoded length without allocating a flat buffer:
    let max_abs = vals.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    let width = final_width(max_abs);
    if width > WIDE_MAX_BITS {
        return None;
    }
    let flat_len = 1 + (vals.len() * width as usize).div_ceil(8);
    if flat_len + 1 < gr_len {
        return None;
    }
    Some(vals)
}
