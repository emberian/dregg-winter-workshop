//! Canonical lossless 61-bit base-field ([`Fp`]) and 305-bit extension-field ([`Ext5`]) bitstream
//! codec.
//!
//! Every [`Fp`] element lies in `[0, P)` with `P = 2^61 - 2^54 + 1 < 2^61`, so 61 bits suffice
//! losslessly (`305` bits = `38.125` bytes per [`Ext5`]). [`BitReader`] strictly rejects:
//! - any 61-bit limb `>= Fp::P`,
//! - any non-zero padding bits before byte-aligned sections or at end-of-stream,
//! - truncated inputs, length prefixes exceeding remaining input bits, and trailing bytes.

use crate::ext5::Ext5;
use crate::fp::Fp;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

/// Exact bit width of a canonical [`Fp`] element (`ceil(log2(P)) = 61`).
pub const FP_BITS: u32 = 61;
/// Exact bit width of a canonical [`Ext5`] element (`5 * 61 = 305`).
pub const EXT5_BITS: u32 = 5 * FP_BITS;

/// Append-only canonical bitstream writer.
#[cfg(feature = "alloc")]
#[derive(Clone, Debug, Default)]
pub struct BitWriter {
    bytes: Vec<u8>,
    acc: u128,
    bits: u32,
}

#[cfg(feature = "alloc")]
impl BitWriter {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn with_capacity(byte_cap: usize) -> Self {
        Self { bytes: Vec::with_capacity(byte_cap), acc: 0, bits: 0 }
    }

    #[inline]
    pub fn put_bits(&mut self, val: u64, nbits: u32) {
        debug_assert!(nbits <= 64);
        debug_assert!(nbits == 64 || (val >> nbits) == 0);
        self.acc |= (val as u128) << self.bits;
        self.bits += nbits;
        while self.bits >= 8 {
            self.bytes.push((self.acc & 0xff) as u8);
            self.acc >>= 8;
            self.bits -= 8;
        }
    }

    #[inline]
    pub fn put_flag(&mut self, b: bool) {
        self.put_bits(u64::from(b), 1);
    }

    #[inline]
    pub fn put_u32(&mut self, n: usize) {
        let v = u32::try_from(n).expect("u32 length");
        self.put_bits(u64::from(v), 32);
    }

    #[inline]
    pub fn put_u64(&mut self, v: u64) {
        self.put_bits(v, 64);
    }

    #[inline]
    pub fn put_fp(&mut self, x: Fp) {
        self.put_bits(x.value(), FP_BITS);
    }

    #[inline]
    pub fn put_ext(&mut self, x: Ext5) {
        for limb in x.0 {
            self.put_fp(limb);
        }
    }

    pub fn put_fps(&mut self, xs: &[Fp]) {
        self.put_u32(xs.len());
        for &x in xs {
            self.put_fp(x);
        }
    }

    pub fn put_exts(&mut self, xs: &[Ext5]) {
        self.put_u32(xs.len());
        for &x in xs {
            self.put_ext(x);
        }
    }

    /// Zero-pad to the next byte boundary and append raw bytes.
    pub fn put_aligned_bytes(&mut self, raw: &[u8]) {
        if self.bits > 0 {
            self.bytes.push((self.acc & 0xff) as u8);
            self.acc = 0;
            self.bits = 0;
        }
        self.bytes.extend_from_slice(raw);
    }

    /// Flush any partial final byte (zero-padded in its high bits) and return the byte vector.
    pub fn finish(mut self) -> Vec<u8> {
        if self.bits > 0 {
            self.bytes.push((self.acc & 0xff) as u8);
        }
        self.bytes
    }
}

/// Strict canonical bitstream reader inverse to [`BitWriter`].
pub struct BitReader<'a> {
    rest: &'a [u8],
    acc: u128,
    bits: u32,
}

impl<'a> BitReader<'a> {
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { rest: bytes, acc: 0, bits: 0 }
    }

    #[inline]
    pub fn remaining_bits(&self) -> u64 {
        (self.rest.len() as u64) * 8 + u64::from(self.bits)
    }

    #[inline]
    pub fn take_bits(&mut self, nbits: u32) -> Option<u64> {
        debug_assert!(nbits <= 64);
        while self.bits < nbits {
            let (&b, tail) = self.rest.split_first()?;
            self.rest = tail;
            self.acc |= (b as u128) << self.bits;
            self.bits += 8;
        }
        let mask = if nbits == 64 { u64::MAX as u128 } else { (1u128 << nbits) - 1 };
        let val = (self.acc & mask) as u64;
        self.acc >>= nbits;
        self.bits -= nbits;
        Some(val)
    }

    #[inline]
    pub fn take_flag(&mut self) -> Option<bool> {
        Some(self.take_bits(1)? == 1)
    }

    #[inline]
    pub fn take_u32(&mut self) -> Option<usize> {
        Some(self.take_bits(32)? as usize)
    }

    #[inline]
    pub fn take_count(&mut self, min_item_bits: u64) -> Option<usize> {
        let n = self.take_u32()?;
        if (n as u64).checked_mul(min_item_bits)? > self.remaining_bits() {
            return None;
        }
        Some(n)
    }

    #[inline]
    pub fn take_u64(&mut self) -> Option<u64> {
        self.take_bits(64)
    }

    #[inline]
    pub fn take_fp(&mut self) -> Option<Fp> {
        Fp::from_canonical(self.take_bits(FP_BITS)?)
    }

    #[inline]
    pub fn take_ext(&mut self) -> Option<Ext5> {
        Some(Ext5([
            self.take_fp()?,
            self.take_fp()?,
            self.take_fp()?,
            self.take_fp()?,
            self.take_fp()?,
        ]))
    }

    #[cfg(feature = "alloc")]
    pub fn take_fps(&mut self) -> Option<Vec<Fp>> {
        let n = self.take_count(u64::from(FP_BITS))?;
        (0..n).map(|_| self.take_fp()).collect()
    }

    #[cfg(feature = "alloc")]
    pub fn take_exts(&mut self) -> Option<Vec<Ext5>> {
        let n = self.take_count(u64::from(EXT5_BITS))?;
        (0..n).map(|_| self.take_ext()).collect()
    }

    /// Require all buffered sub-byte padding bits to be zero before reading byte-aligned data.
    #[inline]
    pub fn align_zero(&mut self) -> Option<()> {
        if self.bits > 0 {
            if self.acc != 0 {
                return None;
            }
            self.bits = 0;
        }
        Some(())
    }

    pub fn take_aligned_bytes(&mut self, n: usize) -> Option<&'a [u8]> {
        self.align_zero()?;
        if self.rest.len() < n {
            return None;
        }
        let (head, tail) = self.rest.split_at(n);
        self.rest = tail;
        Some(head)
    }

    pub fn take_aligned_array<const N: usize>(&mut self) -> Option<[u8; N]> {
        self.take_aligned_bytes(N)?.try_into().ok()
    }

    /// Require zero trailing pad bits and zero remaining bytes.
    pub fn finish(mut self) -> Option<()> {
        self.align_zero()?;
        self.rest.is_empty().then_some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::fp::P;
    use crate::rng::SplitMix64;

    #[test]
    fn pack_round_trips_and_rejects_noncanonical_limbs_and_padding() {
        let mut rng = SplitMix64::new(0x5eed);
        let fps: Vec<Fp> = (0..19).map(|_| rng.fp()).collect();
        let exts: Vec<Ext5> = (0..13).map(|_| rng.ext5()).collect();
        let digest = [0xA5u8; 32];

        let mut w = BitWriter::new();
        w.put_flag(true);
        w.put_fps(&fps);
        w.put_aligned_bytes(&digest);
        w.put_exts(&exts);
        let bytes = w.finish();

        // 1 + 32 + 19*61 = 1192 bits (149 bytes) + 32 bytes + (32 + 13*305 = 3997 bits -> 500 bytes) = 681 bytes.
        assert_eq!(bytes.len(), 681);

        let mut r = BitReader::new(&bytes);
        assert_eq!(r.take_flag(), Some(true));
        assert_eq!(r.take_fps().as_deref(), Some(fps.as_slice()));
        assert_eq!(r.take_aligned_array::<32>(), Some(digest));
        assert_eq!(r.take_exts().as_deref(), Some(exts.as_slice()));
        assert_eq!(r.finish(), Some(()));

        // Truncated or trailing byte rejected.
        let mut r_short = BitReader::new(&bytes[..bytes.len() - 1]);
        let _ = (r_short.take_flag(), r_short.take_fps(), r_short.take_aligned_array::<32>());
        assert!(r_short.take_exts().is_none());

        let mut long = bytes.clone();
        long.push(0);
        let mut r_long = BitReader::new(&long);
        let _ = (r_long.take_flag(), r_long.take_fps(), r_long.take_aligned_array::<32>(), r_long.take_exts());
        assert!(r_long.finish().is_none());

        // Non-zero trailing bit in final byte (3997 % 8 = 5 used bits -> top 3 bits must be 0).
        let mut bad_pad = bytes;
        *bad_pad.last_mut().unwrap() |= 0x80;
        let mut r_pad = BitReader::new(&bad_pad);
        let _ = (r_pad.take_flag(), r_pad.take_fps(), r_pad.take_aligned_array::<32>(), r_pad.take_exts());
        assert!(r_pad.finish().is_none());

        // Limb >= P (fits in 61 bits: P .. 2^61 - 1) must be rejected.
        for bad_val in [P, P + 1, (1u64 << 61) - 1] {
            let mut bw = BitWriter::new();
            bw.put_bits(bad_val, FP_BITS);
            let raw = bw.finish();
            let mut br = BitReader::new(&raw);
            assert!(br.take_fp().is_none(), "must reject non-canonical 61-bit value {bad_val}");
        }
    }
}
