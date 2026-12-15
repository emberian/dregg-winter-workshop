//! Zero-alloc Keccak-256 Fiat–Shamir transcript (identical on host and Solana `sol_keccak256`).

use crate::field::{EXT3_BYTES, EXT5_BYTES, Ext3, Ext5, SlabExt};
use crate::keccak::{DIGEST48_BYTES, Digest, Digest48, Keccak256Oracle};

const DOMAIN_INIT: &[u8] = b"DSIG.SOLANA.KECCAK.SLAB.v2";
/// Domain-separated `Standard128` transcript initialization tag (`384`-bit state over `Ext5`).
const DOMAIN_INIT_S128: &[u8] = b"DSIG.SOLANA.KECCAK.SLAB.S128.v2";

/// Stable byte passes over the masked query indices. The temporary buffer
/// lives in its own SBF frame, separate from the caller's query array.
/// Both transcript widths draw the same indices as before sorting.
#[inline(never)]
pub(crate) fn sort_distinct_queries(out: &mut [u32], num_fibers: usize) -> usize {
    const CAP: usize = crate::pcs::MAX_QUERIES_S128;
    if out.len() < 64 || out.len() > CAP || num_fibers > (1 << 24) {
        // Also handles host callers outside the on-chain schedule sizes.
        for i in 1..out.len() {
            let key = out[i];
            let mut j = i;
            while j > 0 && out[j - 1] > key {
                out[j] = out[j - 1];
                j -= 1;
            }
            out[j] = key;
        }
    } else {
        let mut tmp = [0u32; CAP];
        let tmp = &mut tmp[..out.len()];
        radix_pass(out, tmp, 0);
        radix_pass(tmp, out, 8);
        if num_fibers > 65536 {
            radix_pass(out, tmp, 16);
            out.copy_from_slice(tmp);
        }
    }
    let mut write = 0usize;
    for read in 0..out.len() {
        if write == 0 || out[read] != out[write - 1] {
            out[write] = out[read];
            write += 1;
        }
    }
    write
}

fn radix_pass(src: &[u32], dst: &mut [u32], shift: u32) {
    // All counts and offsets are bounded by MAX_QUERIES_S128.
    const { assert!(crate::pcs::MAX_QUERIES_S128 <= u16::MAX as usize) }
    let digit = |v: u32| ((v >> shift) & 255) as usize;
    let mut offsets = [0u16; 256];
    for &v in src {
        offsets[digit(v)] += 1;
    }
    let mut sum = 0;
    for p in &mut offsets {
        let count = *p;
        *p = sum;
        sum += count;
    }
    for &v in src {
        let p = &mut offsets[digit(v)];
        dst[*p as usize] = v;
        *p += 1;
    }
}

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
        sort_distinct_queries(&mut out[..count], num_fibers)
    }
}

/// Compact 52-byte (`48 B` `384`-bit state + `4 B` counter) domain-separated Fiat–Shamir
/// transcript for `SolanaSecurityTier::Standard128` (`Ext5 = GF(2^320)` + `384`-bit digests).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakTranscript48 {
    pub state: Digest48,
    pub counter: u32,
}

impl KeccakTranscript48 {
    pub const BYTES: usize = DIGEST48_BYTES + 4;

    /// Initialize a `Standard128` transcript with domain separator `DOMAIN_INIT_S128 || label`.
    pub fn new<H: Keccak256Oracle>(h: &H, label: &[u8]) -> Self {
        let state = h.keccak384_slices(&[DOMAIN_INIT_S128, label]);
        Self { state, counter: 0 }
    }

    #[inline]
    pub const fn to_bytes(self) -> [u8; Self::BYTES] {
        let c = self.counter.to_le_bytes();
        let mut out = [0u8; Self::BYTES];
        let mut i = 0;
        while i < DIGEST48_BYTES {
            out[i] = self.state[i];
            i += 1;
        }
        out[48] = c[0];
        out[49] = c[1];
        out[50] = c[2];
        out[51] = c[3];
        out
    }

    #[inline]
    pub const fn from_bytes(b: &[u8; Self::BYTES]) -> Self {
        let mut state = [0u8; DIGEST48_BYTES];
        let mut i = 0;
        while i < DIGEST48_BYTES {
            state[i] = b[i];
            i += 1;
        }
        let counter = u32::from_le_bytes([b[48], b[49], b[50], b[51]]);
        Self { state, counter }
    }

    #[inline(never)]
    pub fn absorb<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, data: &[u8]) {
        let len_le = (data.len() as u32).to_le_bytes();
        let mut hdr = [0u8; DIGEST48_BYTES + 1 + 4];
        hdr[..DIGEST48_BYTES].copy_from_slice(&self.state);
        hdr[DIGEST48_BYTES] = tag;
        hdr[DIGEST48_BYTES + 1..DIGEST48_BYTES + 5].copy_from_slice(&len_le);
        self.state = h.keccak384_slices(&[&hdr, data]);
        self.counter = 0;
    }

    #[inline]
    pub fn absorb_digest<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, digest: &[u8]) {
        self.absorb(h, tag, digest);
    }

    #[inline]
    pub fn absorb_u64<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, v: u64) {
        self.absorb(h, tag, &v.to_le_bytes());
    }

    #[inline(never)]
    pub fn absorb_ext5<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, elems: &[Ext5]) {
        const MAX_INLINE: usize = 4;
        if elems.len() <= MAX_INLINE {
            let byte_len = elems.len() * EXT5_BYTES;
            let mut buf = [0u8; DIGEST48_BYTES + 5 + MAX_INLINE * EXT5_BYTES];
            buf[..DIGEST48_BYTES].copy_from_slice(&self.state);
            buf[DIGEST48_BYTES] = tag;
            buf[DIGEST48_BYTES + 1..DIGEST48_BYTES + 5]
                .copy_from_slice(&(byte_len as u32).to_le_bytes());
            for (i, e) in elems.iter().enumerate() {
                let off = DIGEST48_BYTES + 5 + i * EXT5_BYTES;
                buf[off..off + EXT5_BYTES].copy_from_slice(&e.to_bytes());
            }
            self.state = h.keccak384(&buf[..DIGEST48_BYTES + 5 + byte_len]);
            self.counter = 0;
        } else {
            let total_bytes = (elems.len() * EXT5_BYTES) as u32;
            self.absorb_u64(h, tag, total_bytes as u64);
            for chunk in elems.chunks(MAX_INLINE) {
                self.absorb_ext5(h, tag ^ 0x80, chunk);
            }
        }
    }

    #[inline(never)]
    pub fn squeeze48<H: Keccak256Oracle>(&mut self, h: &H) -> Digest48 {
        let mut frame = [0u8; DIGEST48_BYTES + 5];
        frame[..DIGEST48_BYTES].copy_from_slice(&self.state);
        frame[DIGEST48_BYTES] = 0xFF;
        frame[DIGEST48_BYTES + 1..DIGEST48_BYTES + 5].copy_from_slice(&self.counter.to_le_bytes());
        self.counter = self.counter.wrapping_add(1);
        h.keccak384(&frame)
    }

    #[inline(never)]
    pub fn challenge_ext5<H: Keccak256Oracle>(&mut self, h: &H) -> Ext5 {
        let raw = self.squeeze48(h);
        Ext5::from_bytes(raw[..EXT5_BYTES].try_into().unwrap())
    }

    #[inline]
    pub fn challenge_nonzero_ext5<H: Keccak256Oracle>(&mut self, h: &H) -> Ext5 {
        loop {
            let c = self.challenge_ext5(h);
            if !c.is_zero() {
                return c;
            }
        }
    }

    #[inline(never)]
    pub fn verify_pow<H: Keccak256Oracle>(&mut self, h: &H, pow_bits: u32, nonce: u64) -> bool {
        if pow_bits > 63 {
            return false;
        }
        let mut frame = [0u8; DIGEST48_BYTES + 4 + 8];
        frame[..DIGEST48_BYTES].copy_from_slice(&self.state);
        frame[DIGEST48_BYTES..DIGEST48_BYTES + 4].copy_from_slice(b"POW2");
        frame[DIGEST48_BYTES + 4..DIGEST48_BYTES + 12].copy_from_slice(&nonce.to_le_bytes());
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
        let width = if num_fibers <= 65536 { 2usize } else { 4usize };
        let mut drawn = 0usize;
        while drawn < count {
            let blk = self.squeeze48(h);
            let mut off = 0usize;
            while off + width <= DIGEST48_BYTES && drawn < count {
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
        sort_distinct_queries(&mut out[..count], num_fibers)
    }
}

/// Generic transcript interface unifying `Everyday80` ([`KeccakTranscript`]) and
/// `Standard128` ([`KeccakTranscript48`]).
pub trait SlabTranscript<F: SlabExt>: Copy {
    const STATE_BYTES: usize;
    fn init<H: Keccak256Oracle>(h: &H, label: &[u8]) -> Self;
    fn read_state(buf: &[u8], off: usize) -> Self;
    fn write_state(self, buf: &mut [u8], off: usize);
    fn absorb_bytes<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, data: &[u8]);
    fn absorb_u64_val<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, v: u64);
    fn absorb_elems<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, elems: &[F]);
    fn challenge<H: Keccak256Oracle>(&mut self, h: &H) -> F;
    fn challenge_nonzero<H: Keccak256Oracle>(&mut self, h: &H) -> F;
    fn fill_chal<H: Keccak256Oracle>(&mut self, h: &H, dst: &mut [F]);
    fn check_pow<H: Keccak256Oracle>(&mut self, h: &H, pow_bits: u32, nonce: u64) -> bool;
    fn sample_queries<H: Keccak256Oracle>(
        &mut self,
        h: &H,
        num_fibers: usize,
        count: usize,
        out: &mut [u32],
    ) -> usize;
    fn state_slice(&self) -> &[u8];
    fn pow_domain() -> &'static [u8; 4];
}

impl SlabTranscript<Ext3> for KeccakTranscript {
    const STATE_BYTES: usize = 36;
    #[inline]
    fn init<H: Keccak256Oracle>(h: &H, label: &[u8]) -> Self { Self::new(h, label) }
    #[inline]
    fn read_state(buf: &[u8], off: usize) -> Self {
        Self::from_bytes(buf[off..off + 36].try_into().unwrap())
    }
    #[inline]
    fn write_state(self, buf: &mut [u8], off: usize) {
        buf[off..off + 36].copy_from_slice(&self.to_bytes());
    }
    #[inline]
    fn absorb_bytes<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, data: &[u8]) {
        self.absorb(h, tag, data);
    }
    #[inline]
    fn absorb_u64_val<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, v: u64) {
        self.absorb_u64(h, tag, v);
    }
    #[inline]
    fn absorb_elems<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, elems: &[Ext3]) {
        self.absorb_ext3(h, tag, elems);
    }
    #[inline]
    fn challenge<H: Keccak256Oracle>(&mut self, h: &H) -> Ext3 { self.challenge_ext3(h) }
    #[inline]
    fn challenge_nonzero<H: Keccak256Oracle>(&mut self, h: &H) -> Ext3 {
        self.challenge_nonzero_ext3(h)
    }
    #[inline]
    fn fill_chal<H: Keccak256Oracle>(&mut self, h: &H, dst: &mut [Ext3]) {
        self.fill_challenges(h, dst);
    }
    #[inline]
    fn check_pow<H: Keccak256Oracle>(&mut self, h: &H, pow_bits: u32, nonce: u64) -> bool {
        self.verify_pow(h, pow_bits, nonce)
    }
    #[inline]
    fn sample_queries<H: Keccak256Oracle>(
        &mut self,
        h: &H,
        num_fibers: usize,
        count: usize,
        out: &mut [u32],
    ) -> usize {
        self.sample_sorted_unique_queries(h, num_fibers, count, out)
    }
    #[inline]
    fn state_slice(&self) -> &[u8] { &self.state }
    #[inline]
    fn pow_domain() -> &'static [u8; 4] { b"POW1" }
}

impl SlabTranscript<Ext5> for KeccakTranscript48 {
    const STATE_BYTES: usize = Self::BYTES;
    #[inline]
    fn init<H: Keccak256Oracle>(h: &H, label: &[u8]) -> Self { Self::new(h, label) }
    #[inline]
    fn read_state(buf: &[u8], off: usize) -> Self {
        Self::from_bytes(buf[off..off + Self::BYTES].try_into().unwrap())
    }
    #[inline]
    fn write_state(self, buf: &mut [u8], off: usize) {
        buf[off..off + Self::BYTES].copy_from_slice(&self.to_bytes());
    }
    #[inline]
    fn absorb_bytes<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, data: &[u8]) {
        self.absorb(h, tag, data);
    }
    #[inline]
    fn absorb_u64_val<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, v: u64) {
        self.absorb_u64(h, tag, v);
    }
    #[inline]
    fn absorb_elems<H: Keccak256Oracle>(&mut self, h: &H, tag: u8, elems: &[Ext5]) {
        self.absorb_ext5(h, tag, elems);
    }
    #[inline]
    fn challenge<H: Keccak256Oracle>(&mut self, h: &H) -> Ext5 { self.challenge_ext5(h) }
    #[inline]
    fn challenge_nonzero<H: Keccak256Oracle>(&mut self, h: &H) -> Ext5 {
        self.challenge_nonzero_ext5(h)
    }
    #[inline]
    fn fill_chal<H: Keccak256Oracle>(&mut self, h: &H, dst: &mut [Ext5]) {
        for slot in dst.iter_mut() {
            *slot = self.challenge_ext5(h);
        }
    }
    #[inline]
    fn check_pow<H: Keccak256Oracle>(&mut self, h: &H, pow_bits: u32, nonce: u64) -> bool {
        self.verify_pow(h, pow_bits, nonce)
    }
    #[inline]
    fn sample_queries<H: Keccak256Oracle>(
        &mut self,
        h: &H,
        num_fibers: usize,
        count: usize,
        out: &mut [u32],
    ) -> usize {
        self.sample_sorted_unique_queries(h, num_fibers, count, out)
    }
    #[inline]
    fn state_slice(&self) -> &[u8] { &self.state }
    #[inline]
    fn pow_domain() -> &'static [u8; 4] { b"POW2" }
}

#[cfg(test)]
mod query_tests {
    use super::*;
    use crate::keccak::HostKeccak256;

    #[test]
    fn sorted_queries_match_independent_draws_and_transcript_state() {
        // Cover all shipped counts, both byte widths, the crossover, empty
        // lists, many collisions and a host list beyond the on-chain cap.
        let h = HostKeccak256;
        for fibers in [1usize, 128, 65536, 131072, 1 << 24] {
            for n in [0usize, 1, 43, 59, 63, 64, 174, 195, 307, 312, 313] {
                macro_rules! check {
                    ($transcript:ty, $squeeze:ident) => {{
                        let mut t = <$transcript>::new(&h, b"sample");
                        let mut reference = t;
                        let mut out = [u32::MAX; 314];
                        let m = t.sample_sorted_unique_queries(&h, fibers, n, &mut out);
                        let mut raw = [0u32; 313];
                        let mut drawn = 0;
                        let width = if fibers <= 65536 { 2 } else { 4 };
                        while drawn < n {
                            let block = reference.$squeeze(&h);
                            for chunk in block.chunks_exact(width).take(n - drawn) {
                                let mut word = [0u8; 4];
                                word[..width].copy_from_slice(chunk);
                                raw[drawn] = u32::from_le_bytes(word) & (fibers as u32 - 1);
                                drawn += 1;
                            }
                        }
                        raw[..n].sort_unstable();
                        let mut unique = 0;
                        for i in 0..n {
                            if i == 0 || raw[i - 1] != raw[i] {
                                assert_eq!(out[unique], raw[i]);
                                unique += 1;
                            }
                        }
                        assert_eq!(m, unique);
                        assert_eq!(out[n], u32::MAX);
                        assert_eq!(t, reference);
                    }};
                }
                check!(KeccakTranscript, squeeze32);
                check!(KeccakTranscript48, squeeze48);
            }
        }
    }
}
