// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Public, block-at-a-time replay of radix-128 BSGS registration digits.
//!
//! The format contains d1 followed by d2, in switch order. Each polynomial
//! uses 29 little-endian bytes per four coefficients. A_pub remains in the
//! public mask. Canonical encoding alone does not authenticate the cache.
//! Bind the profile, CRS, layer, weight digest, block index and contents
//! separately. Never give the cache producer the buyer's private probes.

use super::{BsgsCompiledBlock, BsgsSubringConfig, StreamError, Q_STREAM};

pub(super) const BIAS: i64 = 64 * (((1i64 << 56) - 1) / 127);
const LOW: i64 = BIAS - (Q_STREAM / 2) as i64;
const HIGH: i64 = BIAS + (Q_STREAM / 2) as i64;
const SPACE: i64 = 1 << 58;
const MASK: u64 = (SPACE - 1) as u64;

/// Byte count of the digit payload of one complete output block.
pub fn block_bytes(cfg: &BsgsSubringConfig) -> Result<usize, StreamError> {
    cfg.validate()?;
    if cfg.z_bits != 7 || cfg.ell != 9 {
        return Err(StreamError::Params);
    }
    Ok(cfg.switches_per_block() * (cfg.n / 4) * 29)
}

// Bias each of the eight balanced low digits by 64. The resulting integer
// v = centered(c) + BIAS lies in [LOW, HIGH]. The signed ninth digit is
// floor(v / 2^56). Store v modulo 2^58, leaving exactly 2^58 - q unused codes.
#[inline(always)]
fn code(poly: &[i8], n: usize, i: usize) -> Result<u64, StreamError> {
    let mut v = (poly[8 * n + i] as i64) << 56;
    let mut bad = 0;
    for l in 0..8 {
        let d = (poly[l * n + i] as u8).wrapping_add(64);
        bad |= d;
        v |= (d as i64) << (7 * l);
    }
    if bad >= 128 || !(LOW..=HIGH).contains(&v) {
        return Err(StreamError::Shape);
    }
    Ok(v as u64 & MASK)
}

/// Encode exactly one block, without retaining a second layer-sized table.
pub fn encode(cfg: &BsgsSubringConfig, block: &BsgsCompiledBlock) -> Result<Vec<u8>, StreamError> {
    let size = block_bytes(cfg)?;
    let n = cfg.n;
    if block.d1.len() != cfg.d_feat * 9 * n || block.d2.len() != cfg.b2 * 9 * n {
        return Err(StreamError::Shape);
    }
    let mut bytes = Vec::with_capacity(size);
    for poly in block
        .d1
        .chunks_exact(9 * n)
        .chain(block.d2.chunks_exact(9 * n))
    {
        for i in (0..n).step_by(4) {
            let a = code(poly, n, i)?;
            let b = code(poly, n, i + 1)?;
            let c = code(poly, n, i + 2)?;
            let d = code(poly, n, i + 3)?;
            bytes.extend_from_slice(&(a | (b << 58)).to_le_bytes());
            bytes.extend_from_slice(&((b >> 6) | (c << 52)).to_le_bytes());
            bytes.extend_from_slice(&((c >> 12) | (d << 46)).to_le_bytes());
            bytes.extend_from_slice(&(d >> 18).to_le_bytes()[..5]);
        }
    }
    debug_assert_eq!(bytes.len(), size);
    Ok(bytes)
}

fn unpack(bytes: &[u8], digits: &mut [i8], n: usize) -> Result<(), StreamError> {
    for (packed, poly) in bytes
        .chunks_exact(29 * (n / 4))
        .zip(digits.chunks_exact_mut(9 * n))
    {
        for (j, group) in packed.chunks_exact(29).enumerate() {
            // Four overlapping unaligned 8-byte windows. The final one
            // ends exactly at the end of this group, including for tails.
            for lane in 0..4 {
                let p = 7 * lane;
                let word = u64::from_le_bytes(group[p..p + 8].try_into().unwrap());
                let x = (word >> (2 * lane)) & MASK;
                if x > HIGH as u64 && x < (SPACE + LOW) as u64 {
                    return Err(StreamError::Shape);
                }
                let i = 4 * j + lane;
                for l in 0..8 {
                    poly[l * n + i] = ((x >> (7 * l)) & 127) as i8 - 64;
                }
                poly[8 * n + i] = (x >> 56) as i8 - 4 * (x > HIGH as u64) as i8;
            }
        }
    }
    Ok(())
}

/// Restore the public digits and attach the caller's corresponding mask.
/// This does not verify that the mask and digits derive from the same W.
pub fn decode(
    cfg: &BsgsSubringConfig,
    bytes: &[u8],
    a_pub: &[u64],
) -> Result<BsgsCompiledBlock, StreamError> {
    let size = block_bytes(cfg)?;
    let n = cfg.n;
    if bytes.len() != size || a_pub.len() != n || a_pub.iter().any(|&v| v >= Q_STREAM) {
        return Err(StreamError::Shape);
    }
    let (first, second) = bytes.split_at(cfg.d_feat * (n / 4) * 29);
    let mut d1 = vec![0; cfg.d_feat * 9 * n];
    let mut d2 = vec![0; cfg.b2 * 9 * n];
    unpack(first, &mut d1, n)?;
    unpack(second, &mut d2, n)?;
    Ok(BsgsCompiledBlock {
        d1,
        d2,
        a_pub: a_pub.to_vec(),
    })
}

#[cfg(test)]
mod tests {
    use super::super::{decompose, pack_bits};
    use super::*;

    #[test]
    fn bsgs_digit_cache_exact_extrema_and_random_polynomials() {
        let mut rng = 7321u64;
        for cfg in [
            BsgsSubringConfig::insecure_test(32, 8, 4, 2).unwrap(),
            BsgsSubringConfig::everyday80(),
            BsgsSubringConfig::standard128(),
        ] {
            let n = cfg.n;
            let mut expected = Vec::new();
            let mut block = BsgsCompiledBlock {
                d1: vec![0; cfg.d_feat * 9 * n],
                d2: vec![0; cfg.b2 * 9 * n],
                a_pub: vec![1; n],
            };
            for poly in block
                .d1
                .chunks_exact_mut(9 * n)
                .chain(block.d2.chunks_exact_mut(9 * n))
            {
                for i in 0..n {
                    rng = rng.wrapping_mul(6364136223846793005).wrapping_add(1);
                    let v = [LOW, HIGH, -1, 0, 1, BIAS - 64, BIAS + 63, BIAS + 64]
                        .get(i)
                        .copied()
                        .unwrap_or_else(|| LOW + (rng % Q_STREAM) as i64);
                    expected.push(v as u64 & MASK);
                    let c = (v - BIAS).rem_euclid(Q_STREAM as i64) as u64;
                    for (l, d) in decompose(c, 7, 9).into_iter().enumerate() {
                        poly[l * n + i] = d as i8;
                    }
                }
            }
            let bytes = encode(&cfg, &block).unwrap();
            assert_eq!(bytes.len(), block_bytes(&cfg).unwrap());
            assert!(bytes == pack_bits(&expected, 58));
            let got = decode(&cfg, &bytes, &block.a_pub).unwrap();
            assert!(got.d1 == block.d1 && got.d2 == block.d2 && got.a_pub == block.a_pub);
        }
    }

    #[test]
    fn bsgs_digit_cache_rejects_aliases_lengths_and_mask_range() {
        let cfg = BsgsSubringConfig::insecure_test(32, 8, 4, 2).unwrap();
        let n = cfg.n;
        let mut block = BsgsCompiledBlock {
            d1: vec![0; cfg.d_feat * 9 * n],
            d2: vec![0; cfg.b2 * 9 * n],
            a_pub: vec![0; n],
        };
        let mut bytes = encode(&cfg, &block).unwrap();
        assert!(decode(&cfg, &bytes[1..], &block.a_pub).is_err());
        bytes.push(0);
        assert!(decode(&cfg, &bytes, &block.a_pub).is_err());
        bytes.pop();
        assert!(decode(&cfg, &bytes, &block.a_pub[1..]).is_err());
        assert!(decode(&cfg, &bytes, &vec![Q_STREAM; n]).is_err());
        for bad in [HIGH + 1, SPACE + LOW - 1] {
            for lane in 0..4 {
                let mut words = [0; 4];
                words[lane] = bad as u64;
                let tail = bytes.len() - 29;
                bytes[tail..].copy_from_slice(&pack_bits(&words, 58));
                assert!(decode(&cfg, &bytes, &block.a_pub).is_err());
            }
        }
        for bad in [64, -65, 127, -128] {
            block.d1[0] = bad;
            assert!(encode(&cfg, &block).is_err());
        }
        block.d1[0] = 0;
        for bad in [-2, 2, -3, 3] {
            block.d2[8 * n] = bad;
            assert!(encode(&cfg, &block).is_err());
        }
        block.d2.pop();
        assert!(encode(&cfg, &block).is_err());
    }
}
