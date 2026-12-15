//! Canonical DRGRPLY2 encoding of the Y scalars after their u32 count.
//! Center each field element, factor the largest common power of two out
//! of a block, then bit-pack the signed quotients using zigzag. No rounding.
//! Each block starts with its shift and width in bits. Bits are low first,
//! unused high bits of the final byte are zero. The minimum width of eight
//! bounds expansion to eight output bytes per payload byte even for zeros.

use crate::verifiable_math::StapledBundleError;
use bonsai_model::four_russians_sumcheck::{fp_to_centered_i64, Fp, P61};

const BLOCK: usize = 128;
const MIN_WIDTH: u8 = 8;

fn zigzag(v: i64) -> u64 {
    ((v as u64) << 1) ^ ((v >> 63) as u64)
}

#[inline]
fn width(bits: u64) -> u8 {
    MIN_WIDTH.max((64 - bits.leading_zeros()) as u8)
}

/// For a signed multiple of 2^s, zigzag(v >> s) == zigzag(v) >> s,
/// including negative v. Find both parameters during one scan.
fn layout(block: &[Fp]) -> (u8, u8) {
    let mut occupied = 0;
    let mut signed = 0;
    for &fp in block {
        let v = fp_to_centered_i64(fp);
        occupied |= v as u64;
        signed |= zigzag(v);
    }
    let shift = if occupied == 0 {
        0
    } else {
        occupied.trailing_zeros() as u8
    };
    (shift, width(signed >> shift))
}

pub(super) fn payload_bytes(values: &[Fp]) -> usize {
    values
        .chunks(BLOCK)
        .map(|block| {
            let (_, bits) = layout(block);
            2 + (block.len() * bits as usize).div_ceil(8)
        })
        .sum()
}

pub(crate) fn write(out: &mut Vec<u8>, values: &[Fp]) {
    for block in values.chunks(BLOCK) {
        let (shift, bits) = layout(block);
        out.extend_from_slice(&[shift, bits]);
        // Fewer than 64 bits remain before each insertion. Each centered
        // field element needs at most 61 bits, so one u128 suffices.
        let mut buf = 0u128;
        let mut used = 0;
        for &fp in block {
            let code = zigzag(fp_to_centered_i64(fp)) >> shift;
            buf |= (code as u128) << used;
            used += bits as usize;
            if used >= 64 {
                out.extend_from_slice(&(buf as u64).to_le_bytes());
                buf >>= 64;
                used -= 64;
            }
        }
        out.extend_from_slice(&buf.to_le_bytes()[..used.div_ceil(8)]);
    }
}

fn invalid() -> StapledBundleError {
    StapledBundleError::MalformedWire("truncated or noncanonical packed Y".into())
}

pub(crate) fn read(cur: &mut &[u8], count: usize) -> Result<Vec<Fp>, StapledBundleError> {
    if count.saturating_add(2 * count.div_ceil(BLOCK)) > cur.len() {
        return Err(invalid());
    }
    // Allocate incrementally so a bogus count cannot reserve the maximum
    // expansion of the remaining message before even one block is checked.
    let mut values = Vec::with_capacity(count.min(4096));
    while values.len() < count {
        let n = (count - values.len()).min(BLOCK);
        let (&[shift, bits], rest) = cur.split_first_chunk::<2>().ok_or_else(invalid)?;
        if shift >= 60 || !(MIN_WIDTH..=61).contains(&bits) {
            return Err(invalid());
        }
        let len = (n * bits as usize).div_ceil(8);
        let (mut payload, rest) = rest.split_at_checked(len).ok_or_else(invalid)?;
        let mask = (1u64 << bits) - 1;
        let mut buf = 0u128;
        let mut used = 0;
        let mut occupied = 0u64;
        let mut codes = 0u64;
        for _ in 0..n {
            if used < bits {
                let take = payload.len().min(8);
                let mut word = [0; 8];
                word[..take].copy_from_slice(&payload[..take]);
                payload = &payload[take..];
                buf |= (u64::from_le_bytes(word) as u128) << used;
                used += (take * 8) as u8;
            }
            let code = (buf as u64) & mask;
            buf >>= bits;
            used -= bits;
            let v = ((code >> 1) as i64) ^ -((code & 1) as i64);
            if v.unsigned_abs() > ((P61 / 2) >> shift) {
                return Err(invalid());
            }
            occupied |= v as u64;
            codes |= code;
            // The centered bound above already proves a single adjustment
            // suffices. Avoid a general i64 field reduction for each Y.
            let value = v << shift;
            let raw = if value < 0 {
                P61 - value.unsigned_abs()
            } else {
                value as u64
            };
            values.push(Fp::from_canonical(raw).ok_or_else(invalid)?);
        }
        // At least one quotient must be odd. An all-zero block uses
        // shift zero. Both conditions force the encoder's unique choice.
        if buf != 0
            || width(codes) != bits
            || (occupied == 0 && shift != 0)
            || (occupied != 0 && occupied & 1 == 0)
        {
            return Err(invalid());
        }
        *cur = rest;
    }
    Ok(values)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn packed_y_round_trip_partial_blocks_and_endpoints() {
        let half = (P61 / 2) as i64;
        for n in [0, 1, 2, 3, 7, 8, 9, 63, 64, 65, 127, 128, 129, 257] {
            for shift in [0u32, 1, 3, 11, 17, 29, 48, 59] {
                let mut values: Vec<_> = (0..n)
                    .map(|i| {
                        let k = (i * 73 % 251) as i64 - 125;
                        Fp::from_i64((k.clamp(-(half >> shift), half >> shift)) << shift)
                    })
                    .collect();
                if n > 128 {
                    values[0] = Fp::from_i64(half);
                    values[1] = Fp::from_i64(-half);
                }
                let mut wire = Vec::new();
                write(&mut wire, &values);
                assert_eq!(wire.len(), payload_bytes(&values));
                wire.push(0xa5);
                let mut cur = wire.as_slice();
                assert_eq!(read(&mut cur, n).unwrap(), values);
                assert_eq!(cur, &[0xa5]);
            }
        }
        for width in 8..=61 {
            // Force every packing width and many non-byte-aligned tails.
            let mut values = [Fp::from_i64(-1); 127];
            values[1] = Fp::from_i64(1i64 << (width - 2));
            let mut wire = Vec::new();
            write(&mut wire, &values);
            assert_eq!(&wire[..2], &[0, width]);
            assert_eq!(read(&mut wire.as_slice(), values.len()).unwrap(), values);
            if width % 8 != 0 {
                *wire.last_mut().unwrap() |= 0x80;
                assert!(read(&mut wire.as_slice(), values.len()).is_err());
            }
        }
        let mut wire = Vec::new();
        write(&mut wire, &[Fp::from_i64(-512), Fp::from_i64(256)]);
        assert_eq!(wire, [8, 8, 3, 2]);
    }

    #[test]
    fn packed_y_refuses_alternate_encodings_and_truncation() {
        for b in [
            &[60, 8, 2][..],
            &[0, 62, 1][..],
            &[0, 7, 1][..],
            &[0, 8, 4][..],
            &[1, 8, 0][..],
            &[0, 9, 2, 0][..],
            &[0, 9, 2, 0x81][..],
            &[59, 8, 6][..],
        ] {
            assert!(read(&mut &b[..], 1).is_err(), "{b:?}");
        }
        assert!(read(&mut &[0; 8][..], usize::MAX).is_err());
        let mut wire = Vec::new();
        write(&mut wire, &[Fp::from_i64(17_000_000_001); 129]);
        for len in 0..wire.len() {
            assert!(read(&mut &wire[..len], 129).is_err());
        }
    }
}
