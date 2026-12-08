//! Zero-alloc Keccak-256 Fiat–Shamir transcript (identical on host and Solana `sol_keccak256`).

use crate::field::{EXT3_BYTES, Ext3};
use crate::keccak::{Digest, Keccak256Oracle};

const DOMAIN_INIT: &[u8] = b"DSIG.SOLANA.KECCAK.SLAB.v2";

/// Compact 36-byte serializable Fiat–Shamir transcript state (persisted in Stage PDA between cranks).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakTranscript {
    pub state: Digest,
    pub counter: u32,
}

impl KeccakTranscript {
    /// Initialize a transcript with domain separator `label`.
    pub fn new<H: Keccak256Oracle>(h: &H, label: &[u8]) -> Self {
        let state = h.keccak256_slices(&[DOMAIN_INIT, label]);
        Self { state, counter: 0 }
    }

    #[inline]
    pub const fn to_bytes(self) -> [u8; 36] {
        let c = self.counter.to_le_bytes();
        let mut out = [0u8; 36];
        let mut i = 0;
        while i < 32 {
            out[i] = self.state[i];
            i += 1;
        }
        out[32] = c[0];
        out[33] = c[1];
        out[34] = c[2];
        out[35] = c[3];
        out
    }

    #[inline]
    pub const fn from_bytes(b: &[u8; 36]) -> Self {
        let mut state = [0u8; 32];
        let mut i = 0;
        while i < 32 {
            state[i] = b[i];
            i += 1;
        }
        let counter = u32::from_le_bytes([b[32], b[33], b[34], b[35]]);
        Self { state, counter }
    }

    /// Absorb domain-tagged byte slice using a single contiguous buffer (`k = 1` syscall) when small.
    #[inline(never)]
    pub fn absorb<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, data: &[u8]) {
        let len_le = (data.len() as u32).to_le_bytes();
        if data.len() <= 216 {
            let mut buf = [0u8; 32 + 1 + 4 + 216];
            buf[..32].copy_from_slice(&self.state);
            buf[32] = tag;
            buf[33..37].copy_from_slice(&len_le);
            buf[37..37 + data.len()].copy_from_slice(data);
            self.state = h.keccak256(&buf[..37 + data.len()]);
        } else {
            let mut hdr = [0u8; 37];
            hdr[..32].copy_from_slice(&self.state);
            hdr[32] = tag;
            hdr[33..37].copy_from_slice(&len_le);
            self.state = h.keccak256_slices(&[&hdr, data]);
        }
        self.counter = 0;
    }

    /// Absorb a single 32-byte digest.
    #[inline]
    pub fn absorb_digest<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, digest: &Digest) {
        self.absorb(h, tag, digest);
    }

    /// Absorb `u64` scalar in little endian.
    #[inline]
    pub fn absorb_u64<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, v: u64) {
        self.absorb(h, tag, &v.to_le_bytes());
    }

    /// Absorb one or more [`Ext3`] elements (`24 B` each) into a single contiguous buffer.
    #[inline(never)]
    pub fn absorb_ext3<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, elems: &[Ext3]) {
        const MAX_INLINE: usize = 8;
        if elems.len() <= MAX_INLINE {
            let byte_len = elems.len() * EXT3_BYTES;
            let mut buf = [0u8; 37 + MAX_INLINE * EXT3_BYTES];
            buf[..32].copy_from_slice(&self.state);
            buf[32] = tag;
            buf[33..37].copy_from_slice(&(byte_len as u32).to_le_bytes());
            for (i, e) in elems.iter().enumerate() {
                buf[37 + i * EXT3_BYTES..37 + (i + 1) * EXT3_BYTES].copy_from_slice(&e.to_bytes());
            }
            self.state = h.keccak256(&buf[..37 + byte_len]);
            self.counter = 0;
        } else {
            // Stream in 8-element chunks while preserving exact domain separation.
            let total_bytes = (elems.len() * EXT3_BYTES) as u32;
            self.absorb_u64(h, tag, total_bytes as u64);
            for chunk in elems.chunks(MAX_INLINE) {
                self.absorb_ext3(h, tag ^ 0x80, chunk);
            }
        }
    }

    /// Squeeze 32 uniform pseudorandom bytes using one `k = 1` Keccak-256 call.
    #[inline(never)]
    pub fn squeeze32<H: Keccak256Oracle>(&mut self, h: &H) -> Digest {
        let mut frame = [0u8; 37];
        frame[..32].copy_from_slice(&self.state);
        frame[32] = 0xFF;
        frame[33..37].copy_from_slice(&self.counter.to_le_bytes());
        self.counter = self.counter.wrapping_add(1);
        h.keccak256(&frame)
    }

    /// Squeeze one [`Ext3`] challenge (`192` uniform bits, 1 Keccak-256 call).
    #[inline(never)]
    pub fn challenge_ext3<H: Keccak256Oracle>(&mut self, h: &H) -> Ext3 {
        let raw = self.squeeze32(h);
        Ext3::from_bytes(raw[..EXT3_BYTES].try_into().unwrap())
    }

    /// Squeeze a nonzero [`Ext3`] challenge.
    #[inline]
    pub fn challenge_nonzero_ext3<H: Keccak256Oracle>(&mut self, h: &H) -> Ext3 {
        loop {
            let c = self.challenge_ext3(h);
            if !c.is_zero() {
                return c;
            }
        }
    }

    /// Squeeze `dst.len()` [`Ext3`] challenges into `dst`.
    #[inline]
    pub fn fill_challenges<H: Keccak256Oracle>(&mut self, h: &H, dst: &mut [Ext3]) {
        for slot in dst.iter_mut() {
            *slot = self.challenge_ext3(h);
        }
    }

    /// Verify a `[HKKTW26]` pre-query PoW grinding nonce (`pow_bits` trailing zero bits) and bind it.
    #[inline(never)]
    pub fn verify_pow<H: Keccak256Oracle>(&mut self, h: &H, pow_bits: u32, nonce: u64) -> bool {
        if pow_bits > 63 {
            return false;
        }
        let mut frame = [0u8; 32 + 4 + 8];
        frame[..32].copy_from_slice(&self.state);
        frame[32..36].copy_from_slice(b"POW1");
        frame[36..44].copy_from_slice(&nonce.to_le_bytes());
        let digest = h.keccak256(&frame);
        let lo = u64::from_le_bytes([
            digest[0], digest[1], digest[2], digest[3], digest[4], digest[5], digest[6], digest[7],
        ]);
        if pow_bits > 0 && lo.trailing_zeros() < pow_bits {
            return false;
        }
        self.absorb_u64(h, 0xF0, nonce);
        true
    }

    /// Draw `count` query indices in `0..num_fibers` (power of two `<= 2^24`) into `out`,
    /// then sort & deduplicate in place, returning the number of distinct sorted fibers.
    #[inline(never)]
    pub fn sample_sorted_unique_queries<H: Keccak256Oracle>(
        &mut self,
        h: &H,
        num_fibers: usize,
        count: usize,
        out: &mut [u32],
    ) -> usize {
        debug_assert!(num_fibers.is_power_of_two() && num_fibers <= (1 << 24) && out.len() >= count);
        let mask = (num_fibers - 1) as u32;
        // Up to `2^16` fibers one draw is 2 bytes; above that it is 4.
        let width = if num_fibers <= 65536 { 2usize } else { 4usize };
        let mut drawn = 0usize;
        while drawn < count {
            let blk = self.squeeze32(h);
            let mut off = 0usize;
            while off + width <= 32 && drawn < count {
                let raw = if width == 2 {
                    u16::from_le_bytes([blk[off], blk[off + 1]]) as u32
                } else {
                    u32::from_le_bytes([blk[off], blk[off + 1], blk[off + 2], blk[off + 3]])
                };
                out[drawn] = raw & mask;
                drawn += 1;
                off += width;
            }
        }
        // In-place insertion sort (`count <= 256` -> ~10k comparisons max, zero stack/heap).
        for i in 1..count {
            let key = out[i];
            let mut j = i;
            while j > 0 && out[j - 1] > key {
                out[j] = out[j - 1];
                j -= 1;
            }
            out[j] = key;
        }
        let mut write = 0usize;
        for read in 0..count {
            if write == 0 || out[read] != out[write - 1] {
                out[write] = out[read];
                write += 1;
            }
        }
        write
    }
}
