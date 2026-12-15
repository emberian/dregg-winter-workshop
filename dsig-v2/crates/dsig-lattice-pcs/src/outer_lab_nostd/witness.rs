//! Resumable equivalent of `golomb_rice::unpack_l2_witness_into` with
//! fused norm and canonical-length checks. The verifier owns both the
//! immutable payload and the partially decoded vector. Temporary counters
//! occupy one dead NTT register until the last chunk is authenticated.
use super::OlabError;
use crate::golomb_rice::final_width;

const CHUNK: usize = 2048;

#[inline]
fn wide(s: &[u64], i: usize) -> u128 {
    s[i] as u128 | ((s[i + 1] as u128) << 64)
}

#[inline]
fn store(s: &mut [u64], i: usize, x: u128) {
    s[i] = x as u64;
    s[i + 1] = (x >> 64) as u64;
}

#[inline]
fn peek(b: &[u8], at: usize) -> u64 {
    if let Some(x) = b.get(at..at + 8) {
        u64::from_le_bytes(x.try_into().unwrap())
    } else {
        let mut v = [0; 8];
        let tail = &b[at..];
        v[..tail.len()].copy_from_slice(tail);
        u64::from_le_bytes(v)
    }
}

/// Output index and bit position, maximum magnitude, norm squared and
/// either neighbor costs (Rice) or the zigzag sum (wide).
const INDEX: usize = 0;
const BIT: usize = 1;
const MAX: usize = 2;
const NORM: usize = 3;
const DOWN: usize = 5;
const UP: usize = 6;
const SUM: usize = 7;
const FLAT_SCAN: usize = 9;
const COST: usize = 10;
pub(super) const WORDS: usize = 13;

/// For flat mode prove that every Rice encoding is strictly longer.
/// At k, the total bit cost is C(k)=n(k+1)+sum(u>>k). Thus
/// C(k+1)-C(k)=n-sum(ceil((u>>k)/2)), nondecreasing. For
/// e=floor(log2(mean(u))), the sum is >n at k<=e-2 and <n at
/// k>=e+1, since each term differs from u/2^(k+1) by <=1/2.
/// Only e-1,e,e+1 (clamped to 0..61) can minimize C.
fn flat_scan(s: &mut [u64], z: &[i64], len: usize) -> Option<bool> {
    let n = z.len();
    let mean = (wide(s, SUM) / n as u128) as u64;
    let e = mean.max(1).ilog2();
    let shifts = [e.saturating_sub(1), e.min(61), (e + 1).min(61)];
    let start = s[FLAT_SCAN] as usize;
    let end = (start + 4096).min(n);
    for &v in &z[start..end] {
        let u = ((v << 1) ^ (v >> 63)) as u64;
        for i in 0..3 {
            // sum(u >> (e-1)) < 4n for all e, hence no overflow.
            s[COST + i] += u >> shifts[i];
        }
    }
    s[FLAT_SCAN] = end as u64;
    if end < n {
        return Some(false);
    }
    for i in 0..3 {
        let bits = n * (shifts[i] as usize + 1) + s[COST + i] as usize;
        if 1 + bits.div_ceil(8) <= len {
            return None;
        }
    }
    Some(true)
}

#[inline(never)]
fn decode(s: &mut [u64], bytes: &[u8], out: &mut [i64]) -> Option<bool> {
    let (&mode, body) = bytes.split_first()?;
    let flat = mode == 0x80;
    let n = out.len();
    let (k, b) = if flat {
        let (&w, data) = body.split_first()?;
        if !(2..=63).contains(&w) || (w as usize * n).div_ceil(8) != data.len() {
            return None;
        }
        (w as usize, data)
    } else if mode <= 61 {
        (mode as usize, body)
    } else {
        return None;
    };
    let start = s[INDEX] as usize;
    if start == n && flat {
        return flat_scan(s, out, bytes.len());
    }
    let end = n.min(start + CHUNK);
    let mut bit = s[BIT] as usize;
    let mask = (1u64 << k) - 1;
    let mut norm = wide(s, NORM);
    let mut sum = wide(s, SUM);
    let mut max = s[MAX];
    let mut down = s[DOWN];
    let mut up = s[UP];
    for slot in &mut out[start..end] {
        let at = bit / 8;
        let shift = bit % 8;
        bit += k;
        if bit > b.len() * 8 {
            return None;
        }
        let mut value = peek(b, at) >> shift;
        if shift + k > 64 {
            value |= (*b.get(at + 8)? as u64) << (64 - shift);
        }
        value &= mask;
        let v = if flat {
            let x = ((value << (64 - k)) as i64) >> (64 - k);
            sum += ((x << 1) ^ (x >> 63)) as u64 as u128;
            x
        } else {
            let mut q = 0usize;
            loop {
                if bit >= b.len() * 8 {
                    return None;
                }
                let shift = bit % 8;
                let chunk = peek(b, bit / 8) >> shift;
                let zeros = (chunk.trailing_zeros() as usize).min(64 - shift);
                q += zeros;
                bit += zeros;
                // Canonicality against k+1 implies sum(q) <= 2n.
                // At k=61 each quotient is <=3.
                if q > (if k < 61 { 2 * n } else { 3 }) {
                    return None;
                }
                if chunk != 0 {
                    break;
                }
            }
            bit += 1;
            if (q as u64) > (u64::MAX >> (k + 1)) {
                return None;
            }
            if k > 0 {
                down += q as u64 + (value >> (k - 1));
            }
            up += q.div_ceil(2) as u64;
            let u = ((q as u64) << k) | value;
            ((u >> 1) as i64) ^ -((u & 1) as i64)
        };
        let a = v.unsigned_abs();
        if a >= 1 << 62 {
            return None;
        }
        max = max.max(a);
        norm = norm.checked_add(a as u128 * a as u128)?;
        *slot = v;
    }
    store(s, NORM, norm);
    store(s, SUM, sum);
    s[INDEX] = end as u64;
    s[BIT] = bit as u64;
    s[MAX] = max;
    s[DOWN] = down;
    s[UP] = up;
    if end < n {
        return Some(false);
    }
    if bit.div_ceil(8) != b.len() || (bit % 8 != 0 && b[bit / 8] >> (bit % 8) != 0) {
        return None;
    }
    let width = final_width(max) as usize;
    if flat {
        if width != k {
            return None;
        }
        return Some(false);
    }
    // Rice wins ties against flat, and the smallest optimal k wins.
    if (k > 0 && down <= n as u64)
        || (k < 61 && up > n as u64)
        || 2 + (width * n).div_ceil(8) < bytes.len()
    {
        return None;
    }
    Some(true)
}

pub(super) fn step(
    s: &mut [u64],
    bytes: &[u8],
    out: &mut [i64],
    bound: u128,
) -> Result<bool, OlabError> {
    let done = decode(s, bytes, out).ok_or(OlabError::Shape)?;
    if wide(s, NORM) > bound {
        return Err(OlabError::FinalL2Bound);
    }
    Ok(done)
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::golomb_rice::{pack_l2_witness, unpack_l2_witness_into};
    use alloc::{vec, vec::Vec};

    fn run(bytes: &[u8], n: usize) -> Option<Vec<i64>> {
        let mut state = [0; WORDS];
        let mut output = vec![0; n];
        for _ in 0..(n.div_ceil(CHUNK) + n.div_ceil(4096)) {
            if step(&mut state, bytes, &mut output, u128::MAX).ok()? {
                return Some(output);
            }
        }
        panic!("witness cursor never completed");
    }

    #[test]
    fn streaming_witness_matches_canonical_codec() {
        let check = |bytes: &[u8], n| {
            let mut dense = vec![0; n];
            let expected = unpack_l2_witness_into(bytes, &mut dense).map(|_| dense);
            assert_eq!(run(bytes, n), expected);
        };
        for values in [
            vec![0; 100],
            vec![0, 1, -1, 5, -14, 1, -33],
            vec![(1i64 << 61) - 1, -(1i64 << 61), 0, -1],
            vec![7; 21],
            vec![1, 3, 4, 7, 15, 33, 256, -1, 0, 0],
        ] {
            let bytes = pack_l2_witness(&values).unwrap();
            check(&bytes, values.len());
            for bit in 0..bytes.len() * 8 {
                let mut altered = bytes.clone();
                altered[bit / 8] ^= 1 << (bit % 8);
                check(&altered, values.len());
            }
            for i in 0..bytes.len() {
                check(&bytes[..i], values.len());
            }
            let mut extra = bytes;
            extra.push(0);
            check(&extra, values.len());
        }
        for n in [CHUNK - 1, CHUNK, CHUNK + 1, 4 * CHUNK + 3] {
            for width in 0..=52 {
                let values: Vec<_> = (0..n)
                    .map(|i| {
                        let x = (i as u64).wrapping_mul(0xa3d93578cf22eabd);
                        ((x >> (63 - width)) as i64) - (1 << width)
                    })
                    .collect();
                let bytes = pack_l2_witness(&values).unwrap();
                assert_eq!(run(&bytes, n), Some(values));
            }
        }
    }
}
