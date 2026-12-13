//! Canonical Golomb-Rice + flat fallback codec for `l_2`-bounded signed witness coefficients,
//! plus the wide signed bit-packing it falls back to (also used for JL projections).
//!
//! The decode side ([`unpack_l2_witness_into`], [`unpack_wide_into`]) is zero-allocator: it
//! decodes into a caller buffer, so Solana SBF verifiers need no heap. The encode side and the
//! `Vec`-returning decodes need `alloc`.

#[cfg(feature = "alloc")]
use alloc::vec;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

/// Maximum width of a wide signed packing field.
pub const WIDE_MAX_BITS: u32 = 64;

/// Signed field width a witness is packed at: `bitlen(max |z|) + 1` (at least `2`).
pub const fn final_width(max_abs: u64) -> u32 {
    let len = 64 - max_abs.leading_zeros();
    (if len == 0 { 1 } else { len }) + 1
}

/// Wide signed packing (up to 64-bit two's complement fields), prefixed with its minimal bit width.
#[cfg(feature = "alloc")]
pub(crate) fn pack_wide(z: &[i64]) -> Option<Vec<u8>> {
    let max_abs = z.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    let width = final_width(max_abs);
    if width > WIDE_MAX_BITS {
        return None;
    }
    let mask = (1u128 << width) - 1;
    let mut out = vec![width as u8];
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

/// The exact length [`pack_wide`] would produce, without allocating.
pub(crate) fn pack_wide_len(z: &[i64]) -> Option<usize> {
    let max_abs = z.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    let width = final_width(max_abs);
    if width > WIDE_MAX_BITS {
        return None;
    }
    Some(1 + z.len().checked_mul(width as usize)?.div_ceil(8))
}

/// Inverse of [`pack_wide`]: `None` on a wrong length, a nonzero pad bit, a width outside
/// `2..=WIDE_MAX_BITS`, or a width other than the minimal one for the decoded values.
#[cfg(feature = "alloc")]
pub(crate) fn unpack_wide(bytes: &[u8], count: usize) -> Option<Vec<i64>> {
    let mut out = vec![0i64; count];
    unpack_wide_into(bytes, &mut out)?;
    Some(out)
}

/// Zero-allocator [`unpack_wide`]: decodes into `out` (whose length is the expected count).
pub(crate) fn unpack_wide_into(bytes: &[u8], out: &mut [i64]) -> Option<usize> {
    let count = out.len();
    let (&width, body) = bytes.split_first()?;
    let width = width as u32;
    if !(2..=WIDE_MAX_BITS).contains(&width) || body.len() != count.checked_mul(width as usize)?.div_ceil(8) {
        return None;
    }
    let mask = (1u128 << width) - 1;
    let shift = 128 - width;
    let mut src = body.iter();
    let (mut acc, mut n) = (0u128, 0u32);
    for slot in out.iter_mut() {
        while n < width {
            acc |= (*src.next()? as u128) << n;
            n += 8;
        }
        *slot = (((acc & mask) << shift) as i128 >> shift) as i64;
        acc >>= width;
        n -= width;
    }
    if acc != 0 || src.next().is_some() {
        return None;
    }
    let max_abs = out.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    (final_width(max_abs) == width).then_some(count)
}

#[inline(always)]
fn zigzag_encode(v: i64) -> Option<u64> {
    if v.unsigned_abs() >= (1u64 << 62) {
        return None;
    }
    Some(((v << 1) ^ (v >> 63)) as u64)
}

#[inline(always)]
fn zigzag_decode(u: u64) -> i64 {
    ((u >> 1) as i64) ^ (-((u & 1) as i64))
}

/// The optimal Rice parameter and total encoding length (mode byte included) for zigzagged
/// values `us`, using an exact integer lower-bound branch-and-bound (`S_q(k) >= floor(sum_u / 2^k) - n`)
/// that produces the bit-for-bit identical `(best_k, best_bytes)` (breaking ties toward smaller `k`)
/// while scanning only ~4 candidate `k` values instead of all 62 (`~12x` faster on SBF and host).
fn best_gr_k(us: impl Iterator<Item = u64> + Clone) -> (u8, usize) {
    let mut n = 0u128;
    let mut sum_u = 0u128;
    for u in us.clone() {
        n += 1;
        sum_u += u as u128;
    }
    if n == 0 {
        return (0, 1);
    }
    let eval_k = |k: u8, cap: usize| -> Option<usize> {
        let mut total_bits = 0usize;
        for u in us.clone() {
            let q = u >> k;
            let add = usize::try_from(q).ok().and_then(|qv| qv.checked_add(k as usize + 1))?;
            total_bits = total_bits.checked_add(add)?;
            if total_bits > cap {
                return None;
            }
        }
        Some(total_bits)
    };

    // Seed with the mean-derived estimate `k_est` to tighten `best_bits` immediately.
    let mean = (sum_u / n) as u64;
    let k_est = if mean == 0 {
        0u8
    } else {
        (64 - mean.leading_zeros()).saturating_sub(1).min(61) as u8
    };
    let mut best_k = k_est;
    let mut best_bits = eval_k(k_est, usize::MAX).unwrap_or(usize::MAX);

    for k in 0u8..=61 {
        if k == k_est {
            continue;
        }
        // Exact integer lower bound: `sum_i (u_i >> k) >= (sum_u >> k).saturating_sub(n)`.
        let lb_u128 = n
            .saturating_mul(k as u128 + 1)
            .saturating_add((sum_u >> k).saturating_sub(n));
        let best_u128 = best_bits as u128;
        if (k < best_k && lb_u128 > best_u128) || (k > best_k && lb_u128 >= best_u128) {
            continue;
        }
        let cap = if k < best_k { best_bits } else { best_bits.saturating_sub(1) };
        if let Some(bits) = eval_k(k, cap) {
            if bits < best_bits || (bits == best_bits && k < best_k) {
                best_bits = bits;
                best_k = k;
            }
        }
    }
    (best_k, 1 + best_bits.div_ceil(8))
}

#[cfg(feature = "alloc")]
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
            // 64 zero bits
            n += 64;
            flush(&mut out, &mut acc, &mut n);
            q -= 64;
        }
        n += q as u32;
        flush(&mut out, &mut acc, &mut n);
        // Stop bit `1`
        acc |= 1u128 << n;
        n += 1;
        flush(&mut out, &mut acc, &mut n);
    }
    if n > 0 {
        out.push(acc as u8);
    }
    out
}

/// Canonical compact encoding of an `l_2`-bounded signed coefficient vector.
/// Chooses the strictly shorter of optimal Golomb-Rice (mode `0..=61`) and flat `pack_wide`
/// (mode `0x80`), breaking ties in favor of Golomb-Rice.
#[cfg(feature = "alloc")]
pub fn pack_l2_witness(z: &[i64]) -> Option<Vec<u8>> {
    let mut us = Vec::with_capacity(z.len());
    for &v in z {
        us.push(zigzag_encode(v)?);
    }
    let (k, gr_len) = best_gr_k(us.iter().copied());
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

/// Canonical inverse of [`pack_l2_witness`]. Rejects truncated inputs, trailing bytes, nonzero
/// padding bits, out-of-range values, and non-minimal encodings.
#[cfg(feature = "alloc")]
pub fn unpack_l2_witness(bytes: &[u8], count: usize) -> Option<Vec<i64>> {
    // Reject counts inconsistent with the payload BEFORE allocating: a `usize::MAX` count must
    // return `None`, not abort on capacity overflow (`unpack_l2_witness_into` re-validates
    // everything during the actual decode).
    let (&mode, body) = bytes.split_first()?;
    let plausible = if mode == 0x80 {
        let (&width, _) = body.split_first()?;
        (2..=WIDE_MAX_BITS as u8).contains(&width)
            && body.len() - 1 == count.checked_mul(width as usize)?.div_ceil(8)
    } else if mode <= 61 {
        count.checked_mul(mode as usize + 1)?.div_ceil(8) <= body.len()
    } else {
        false
    };
    if !plausible {
        return None;
    }
    let mut out = vec![0i64; count];
    unpack_l2_witness_into(bytes, &mut out)?;
    Some(out)
}

/// Zero-allocator [`unpack_l2_witness`]: decodes into `out` (whose length is the expected
/// coefficient count), enforcing the same canonicality rules.
pub fn unpack_l2_witness_into(bytes: &[u8], out: &mut [i64]) -> Option<usize> {
    let count = out.len();
    let (&mode, body) = bytes.split_first()?;
    if mode == 0x80 {
        unpack_wide_into(body, out)?;
        // Verify flat really was strictly shorter than Golomb-Rice. Only |v| < 2^62 zigzags, so
        // reject anything larger first; the `unwrap_or(0)` below is then unreachable.
        if out.iter().any(|&v| zigzag_encode(v).is_none()) {
            return None;
        }
        let (_, gr_len) = best_gr_k(out.iter().map(|&v| zigzag_encode(v).unwrap_or(0)));
        return (body.len() + 1 < gr_len).then_some(count);
    }
    if mode > 61 {
        return None;
    }
    let k = mode as u32;
    let mask = if k == 0 { 0 } else { (1u128 << k) - 1 };
    // Each codeword needs k remainder bits and at least one unary stop bit.
    if count.checked_mul(k as usize + 1)?.div_ceil(8) > body.len() {
        return None;
    }
    let max_q = (1u64 << (63 - k)) - 1;
    let mut src = body.iter();
    let (mut acc, mut n) = (0u128, 0u32);
    for slot in out.iter_mut() {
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
        *slot = v;
    }
    if acc != 0 || src.next().is_some() {
        return None;
    }
    // Enforce canonical optimality: `k` must be optimal and no worse than flat. Every value
    // passed the `2^62` bound above, so re-zigzagging cannot fail (`unwrap_or(0)` unreachable).
    let (opt_k, gr_len) = best_gr_k(out.iter().map(|&v| zigzag_encode(v).unwrap_or(0)));
    if opt_k != mode || bytes.len() != gr_len {
        return None;
    }
    let flat_len = pack_wide_len(out)?;
    if flat_len + 1 < gr_len {
        return None;
    }
    Some(count)
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    #[test]
    fn witness_decoders_reject_counts_inconsistent_with_the_payload() {
        for bytes in [&[0u8][..], &[61, 0], &[0x80, 2]] {
            assert!(unpack_l2_witness(bytes, usize::MAX).is_none());
        }
        assert_eq!(unpack_l2_witness(&[0], 0), Some(vec![]));
    }

    #[test]
    fn golomb_rice_codec_roundtrips_and_rejects_malformed() {
        let mut rng = SplitMix64::new(42);
        for bound in [0i64, 1, 7, 1000, 1 << 20, 1 << 40] {
            let z: Vec<i64> = (0..700)
                .map(|_| {
                    if bound == 0 {
                        0
                    } else {
                        (rng.next_u64() % (2 * bound as u64 + 1)) as i64 - bound
                    }
                })
                .collect();
            let b = pack_l2_witness(&z).unwrap();
            assert_eq!(unpack_l2_witness(&b, z.len()).unwrap(), z);
            // The zero-alloc decode agrees with the Vec decode.
            let mut buf = vec![0i64; z.len()];
            assert_eq!(unpack_l2_witness_into(&b, &mut buf), Some(z.len()));
            assert_eq!(buf, z);
            assert!(unpack_l2_witness(&b[..b.len() - 1], z.len()).is_none());
            let mut extra = b.clone();
            extra.push(0);
            assert!(unpack_l2_witness(&extra, z.len()).is_none());
        }
        // Reject non-optimal k.
        let z = vec![0i64, 1, -1, 2, -2, 0, 1, -1];
        let b = pack_l2_witness(&z).unwrap();
        assert_eq!(unpack_l2_witness(&b, z.len()).unwrap(), z);
        let us: Vec<u64> = z.iter().map(|&v| zigzag_encode(v).unwrap()).collect();
        let bad_k = if b[0] == 10 { 11 } else { 10 };
        let non_opt = encode_gr_with_k(&us, bad_k);
        assert!(unpack_l2_witness(&non_opt, z.len()).is_none());
        let mut buf = vec![0i64; z.len()];
        assert!(unpack_l2_witness_into(&non_opt, &mut buf).is_none());
    }

    #[test]
    fn golomb_rice_codec_boundary_unary_tiebreak_and_rejections() {
        // 1. Exercise `q >= 64` unary loop (many zeros + sparse large outliers forces small k with q >> 64).
        let mut sparse = vec![0i64; 512];
        sparse[17] = 1000;
        sparse[300] = -2048;
        sparse[511] = 16_384;
        let enc_sparse = pack_l2_witness(&sparse).unwrap();
        assert!(enc_sparse[0] <= 10, "expected small k exercising q >= 64 unary loop, got k={}", enc_sparse[0]);
        assert_eq!(unpack_l2_witness(&enc_sparse, sparse.len()).unwrap(), sparse);

        // 2. Zigzag boundary: `±((1 << 62) - 1)` is the exact largest encodable magnitude.
        let max_valid = (1i64 << 62) - 1;
        let boundary = vec![max_valid, -max_valid, 0, 1, -1];
        let enc_bnd = pack_l2_witness(&boundary).unwrap();
        assert_eq!(unpack_l2_witness(&enc_bnd, boundary.len()).unwrap(), boundary);

        // 3. Out-of-range values `i64::MIN` and `±(1 << 62)` must be rejected on encode AND forged decode.
        for bad_val in [i64::MIN, -(1i64 << 62), 1i64 << 62, i64::MAX] {
            assert!(pack_l2_witness(&[bad_val]).is_none(), "pack accepted {bad_val}");
        }
        // Forge mode 0x80 carrying `-(1 << 62)` (which `pack_wide` accepts at width 64, but `unpack_l2_witness` must reject).
        let raw_wide = pack_wide(&[-(1i64 << 62)]).unwrap();
        let mut forged_80 = vec![0x80];
        forged_80.extend_from_slice(&raw_wide);
        assert!(unpack_l2_witness(&forged_80, 1).is_none());
        let mut buf = [0i64; 1];
        assert!(unpack_l2_witness_into(&forged_80, &mut buf).is_none());

        // Forge GR stream carrying `u = (1 << 63) - 1` (zigzag decodes to `-(1 << 62)`).
        let forged_gr = encode_gr_with_k(&[(1u64 << 63) - 1], 61);
        assert!(unpack_l2_witness(&forged_gr, 1).is_none());

        // 4. Nonzero trailing padding bits must be rejected.
        let one_zero = pack_l2_witness(&[0i64]).unwrap();
        assert_eq!(one_zero, vec![0x00, 0x01]);
        assert!(unpack_l2_witness(&[0x00, 0x03], 1).is_none());
        assert!(unpack_l2_witness(&[0x00, 0x81], 1).is_none());

        // 5. Mode `0x80` tie-break: when `flat.len() + 1 == gr_len`, GR is canonical and `0x80` is rejected.
        let tie_vec = vec![max_valid];
        let tie_us = vec![zigzag_encode(max_valid).unwrap()];
        let (opt_k, gr_len) = best_gr_k(tie_us.iter().copied());
        let flat_tie = pack_wide(&tie_vec).unwrap();
        assert_eq!(flat_tie.len() + 1, gr_len, "expected exact length tie");
        let tie_enc = pack_l2_witness(&tie_vec).unwrap();
        assert_eq!(tie_enc[0], opt_k);
        assert_eq!(unpack_l2_witness(&tie_enc, 1).unwrap(), tie_vec);
        let mut tie_80 = vec![0x80];
        tie_80.extend_from_slice(&flat_tie);
        assert!(unpack_l2_witness(&tie_80, 1).is_none());

        // 6. When flat is strictly shorter (`flat.len() + 1 < gr_len`), mode `0x80` is canonical and GR is rejected.
        let mut rng = SplitMix64::new(909);
        let wide_vec: Vec<i64> = (0..128)
            .map(|_| ((rng.next_u64() & ((1u64 << 62) - 1)) as i64) * if rng.next_u64() & 1 == 0 { 1 } else { -1 })
            .collect();
        let wide_us: Vec<u64> = wide_vec.iter().map(|&v| zigzag_encode(v).unwrap()).collect();
        let (wk, wgr_len) = best_gr_k(wide_us.iter().copied());
        let wflat = pack_wide(&wide_vec).unwrap();
        assert!(wflat.len() + 1 < wgr_len);
        let wide_enc = pack_l2_witness(&wide_vec).unwrap();
        assert_eq!(wide_enc[0], 0x80);
        assert_eq!(unpack_l2_witness(&wide_enc, wide_vec.len()).unwrap(), wide_vec);
        let mut buf = vec![0i64; wide_vec.len()];
        assert_eq!(unpack_l2_witness_into(&wide_enc, &mut buf), Some(wide_vec.len()));
        assert_eq!(buf, wide_vec);
        let non_canon_gr = encode_gr_with_k(&wide_us, wk);
        assert!(unpack_l2_witness(&non_canon_gr, wide_vec.len()).is_none());
    }

    #[test]
    fn wide_pack_roundtrips_and_rejects_nonminimal() {
        let vals: Vec<i64> = (0..37).map(|i| (i * 7919 % 1021) - 500).collect();
        let enc = pack_wide(&vals).unwrap();
        assert_eq!(unpack_wide(&enc, vals.len()).as_deref(), Some(&vals[..]));
        // A wider-than-minimal encoding is non-canonical.
        let mut wider = enc.clone();
        wider[0] += 1;
        assert!(unpack_wide(&wider, vals.len()).is_none());
        // Truncation is rejected.
        assert!(unpack_wide(&enc[..enc.len() - 1], vals.len()).is_none());
        // The zero-alloc decode agrees.
        let mut buf = [0i64; 37];
        assert_eq!(unpack_wide_into(&enc, &mut buf), Some(37));
        assert_eq!(buf, vals[..]);
        assert_eq!(pack_wide_len(&vals), Some(enc.len()));
    }
}
