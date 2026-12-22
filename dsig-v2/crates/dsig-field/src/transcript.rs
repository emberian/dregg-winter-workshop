//! Fiat-Shamir transcript: a TurboSHAKE256 duplex (12-round `Keccak-p[1600]`, capacity 512).
//!
//! Every absorbed message is framed as `len(label) | label | len(data) | data` (lengths as
//! 8-byte little-endian), so distinct message sequences never collide. A challenge is the
//! TurboSHAKE256 output of the absorbed prefix under [`DOMAIN_TRANSCRIPT`]; the output block is
//! then absorbed back, so every later challenge depends on every earlier one.

use crate::ext5::Ext5;
#[cfg(feature = "alloc")]
use crate::field::Field;
use crate::field::FromXof;
use crate::fp::Fp;
use crate::keccak::{DOMAIN_TRANSCRIPT, Digest, Digest32, Sponge};
#[cfg(feature = "std")]
use crate::keccak::keccak_p12_batch;
#[cfg(feature = "std")]
use crate::par;
#[cfg(feature = "alloc")]
use alloc::vec::Vec;

/// What a Fiat-Shamir transcript offers a protocol that runs on either of the tree's two
/// transcripts (`notes/wire.md` 2.4): this byte-framed [`Transcript`] of the prime-field systems,
/// and the binary proof system's transcript, on which the sum-check helpers of
/// [`crate::sumcheck`] and the prime-field and lattice protocols inside a binary proof also speak.
///
/// A message is a list of whole 64-bit words under a label; a challenge is built from drawn
/// words ([`FromXof`]). On [`Transcript`] a message absorbs `label` and the words' little-endian
/// bytes, exactly what [`Transcript::absorb_field`] absorbs for the same field elements.
pub trait WordChannel {
    /// Absorb one message of whole words.
    fn absorb_words(&mut self, label: &[u8], words: &[u64]);

    /// Absorb one message that is a byte string (a descriptor, a context, a packing that is not
    /// whole words). On [`Transcript`] it is `absorb(label, bytes)`; on the binary system's
    /// transcript it is a header byte string (wire.md 2.2).
    fn absorb_bytes(&mut self, label: &[u8], bytes: &[u8]);

    /// Draw the next 64-bit word.
    fn draw_word(&mut self) -> u64;

    /// The smallest nonce `n` such that absorbing `n` as one word under `label` and drawing one
    /// word gives a word whose low `bits` bits are zero (proof-of-work grinding).
    #[cfg(feature = "std")]
    fn find_pow_nonce(&self, label: &[u8], bits: u32, workers_override: Option<usize>) -> u64;

    /// How a protocol expands a 32-byte seed drawn from this channel into public randomness (a
    /// projection matrix sampled after a message). The channel decides, so a protocol run on a
    /// transcript an EVM verifier replays also expands its seeds with the EVM's `KECCAK256`.
    fn seed_expansion(&self) -> SeedExpansion {
        SeedExpansion::TurboShake
    }

    /// Four drawn words as 32 little-endian bytes (a seed or a salt).
    fn challenge_bytes32(&mut self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for i in 0..4 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.draw_word().to_le_bytes());
        }
        out
    }

    /// Absorb field elements as one message: each element is its little-endian words
    /// (`Fp` and `GF(2^64)` one, `Ext5` and `GF(2^320)` five).
    #[cfg(feature = "alloc")]
    fn absorb_field<F: Field>(&mut self, label: &[u8], values: &[F])
    where
        Self: Sized,
    {
        let mut bytes = Vec::with_capacity(8 * values.len());
        for v in values {
            v.append_bytes(&mut bytes);
        }
        assert!(bytes.len() % 8 == 0, "a field element is whole words");
        let words: Vec<u64> = bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
        self.absorb_words(label, &words);
    }

    /// Draw a challenge.
    #[inline]
    fn challenge<C: FromXof>(&mut self) -> C
    where
        Self: Sized,
    {
        C::from_channel(self)
    }
}

/// The stream a 32-byte seed drawn from a [`WordChannel`] expands into
/// ([`WordChannel::seed_expansion`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeedExpansion {
    /// [`crate::rng::XofRng`]: counter-mode TurboSHAKE256 over `Keccak-p[1600, 12]`.
    TurboShake,
    /// Block `i` is `keccak256(seed || i)`, `i` a 32-byte big-endian word ([`keccak256_block`]):
    /// one `KECCAK256` of 64 bytes per 32 bytes of stream on the EVM.
    Keccak256,
}

/// `keccak256(seed || index)` with `index` a 32-byte big-endian word.
pub fn keccak256_block(seed: &[u8; 32], index: u64) -> [u8; 32] {
    let mut buf = [0u8; 64];
    buf[..32].copy_from_slice(seed);
    buf[56..].copy_from_slice(&index.to_be_bytes());
    crate::keccak::keccak256(&buf)
}

#[derive(Clone)]
pub struct Transcript {
    sponge: Sponge,
    buffer: [u8; 136],
    used: usize,
}

impl Transcript {
    /// A transcript bound to a protocol label under the default domain `"dsig-v2/transcript"`.
    pub fn new(protocol: &[u8]) -> Self {
        Self::with_domain(b"dsig-v2/transcript", protocol)
    }

    /// A transcript bound to an explicit domain separator and protocol label.
    pub fn with_domain(domain: &[u8], protocol: &[u8]) -> Self {
        let mut t = Self { sponge: Sponge::new(12), buffer: [0; 136], used: 136 };
        t.absorb(domain, protocol);
        t
    }

    /// The duplex's sponge: after an absorb, everything later challenges depend on.
    pub fn sponge(&self) -> &Sponge {
        &self.sponge
    }

    /// Snapshot `(sponge_state, sponge_pos, buffer, used)` for zero-alloc cursor checkpointing.
    #[inline]
    pub const fn raw_parts(&self) -> ([u64; 25], usize, [u8; 136], usize) {
        let (st, pos, _) = self.sponge.raw_parts();
        (st, pos, self.buffer, self.used)
    }

    /// Restore a TurboSHAKE256 (12-round) [`Transcript`] from a checkpoint; `None` if indices are out of range.
    #[inline]
    pub const fn from_raw_parts(
        state: [u64; 25],
        pos: usize,
        buffer: [u8; 136],
        used: usize,
    ) -> Option<Self> {
        if used > 136 {
            return None;
        }
        match Sponge::from_raw_parts(state, pos, 12) {
            Some(sponge) => Some(Self { sponge, buffer, used }),
            None => None,
        }
    }

    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        self.sponge.absorb(&(label.len() as u64).to_le_bytes());
        self.sponge.absorb(label);
        self.sponge.absorb(&(data.len() as u64).to_le_bytes());
        self.sponge.absorb(data);
        self.used = self.buffer.len();
    }

    /// `absorb(label, le bytes of words)`, streamed into the sponge.
    fn absorb_words_framed(&mut self, label: &[u8], words: &[u64]) {
        self.sponge.absorb(&(label.len() as u64).to_le_bytes());
        self.sponge.absorb(label);
        self.sponge.absorb(&(8 * words.len() as u64).to_le_bytes());
        for w in words {
            self.sponge.absorb(&w.to_le_bytes());
        }
        self.used = self.buffer.len();
    }

    #[cfg(feature = "alloc")]
    pub fn absorb_field<F: Field>(&mut self, label: &[u8], values: &[F]) {
        let mut bytes = Vec::with_capacity(8 * values.len());
        for v in values {
            v.append_bytes(&mut bytes);
        }
        self.absorb(label, &bytes);
    }

    #[cfg(feature = "alloc")]
    pub fn absorb_fp(&mut self, label: &[u8], values: &[Fp]) {
        self.absorb_field(label, values);
    }

    #[cfg(feature = "alloc")]
    pub fn absorb_ext(&mut self, label: &[u8], values: &[Ext5]) {
        self.absorb_field(label, values);
    }

    pub fn absorb_digest(&mut self, label: &[u8], digest: &Digest) {
        self.absorb(label, digest);
    }

    pub fn absorb_digest32(&mut self, label: &[u8], digest: &Digest32) {
        self.absorb(label, digest);
    }

    /// Squeeze 32 uniform challenge bytes (e.g. a per-round Merkle tree salt).
    pub fn challenge_bytes32(&mut self) -> [u8; 32] {
        WordChannel::challenge_bytes32(self)
    }

    fn refill(&mut self) {
        let mut block = [0u8; 136];
        self.sponge.clone().finalize_into(DOMAIN_TRANSCRIPT, &mut block);
        self.sponge.absorb(b"squeeze");
        self.sponge.absorb(&block);
        self.buffer = block;
        self.used = 0;
    }

    /// Squeeze the next 64 bits from the duplex stream.
    pub fn next_u64(&mut self) -> u64 {
        if self.used + 8 > self.buffer.len() {
            self.refill();
        }
        let v = u64::from_le_bytes(self.buffer[self.used..self.used + 8].try_into().unwrap());
        self.used += 8;
        v
    }

    /// Squeeze a generic challenge implementing [`FromXof`].
    #[inline]
    pub fn challenge<C: FromXof>(&mut self) -> C {
        C::from_channel(self)
    }

    /// Squeeze `n` generic challenges implementing [`FromXof`].
    #[cfg(feature = "alloc")]
    pub fn challenges<C: FromXof>(&mut self, n: usize) -> Vec<C> {
        (0..n).map(|_| self.challenge()).collect()
    }

    /// A uniform base-field element (rejection sampling on 61-bit words).
    pub fn challenge_fp(&mut self) -> Fp {
        Fp::from_channel(self)
    }

    /// A uniform element of the challenge field.
    pub fn challenge_ext(&mut self) -> Ext5 {
        Ext5::from_channel(self)
    }

    #[cfg(feature = "alloc")]
    pub fn challenge_exts(&mut self, n: usize) -> Vec<Ext5> {
        self.challenges(n)
    }

    /// Find the smallest `u64` nonce `n` such that absorbing `(label, n.to_le_bytes())` and
    /// squeezing `next_u64()` has its low `bits` bits equal to zero, using multi-way SIMD
    /// `Keccak-p[1600, 12]` on the shared persistent thread pool.
    ///
    /// Pass `workers_override = Some(w)` in tests to verify thread-count invariance without
    /// mutating process-wide environment variables.
    #[cfg(feature = "std")]
    pub fn find_pow_nonce(&self, label: &[u8], bits: u32, workers_override: Option<usize>) -> u64 {
        assert!((1..=63).contains(&bits));
        let mask = (1u64 << bits) - 1;
        let workers = workers_override.unwrap_or_else(par::threads).max(1);
        // Pre-absorb the framed header once: `len(label) | label | 8u64`.
        let mut base = self.sponge.clone();
        base.absorb(&(label.len() as u64).to_le_bytes());
        base.absorb(label);
        base.absorb(&8u64.to_le_bytes());

        const CHUNK: u64 = 1 << 12;
        let best = std::sync::atomic::AtomicU64::new(u64::MAX);
        let search_worker = |j: usize| {
            let mut c = j as u64;
            let mut states = [[0u64; 25]; 8];
            let w = crate::keccak::simd::width().max(1);
            while c * CHUNK < best.load(std::sync::atomic::Ordering::Relaxed) {
                let start = c * CHUNK;
                let end = start + CHUNK;
                let mut n = start;
                while n < end {
                    let batch = w.min((end - n) as usize);
                    for k in 0..batch {
                        let mut s = base.clone();
                        s.absorb(&(n + k as u64).to_le_bytes());
                        states[k] = s.into_padded_state(DOMAIN_TRANSCRIPT);
                    }
                    keccak_p12_batch(&mut states[..batch]);
                    for k in 0..batch {
                        if states[k][0] & mask == 0 {
                            best.fetch_min(n + k as u64, std::sync::atomic::Ordering::Relaxed);
                            return;
                        }
                    }
                    n += batch as u64;
                }
                c += workers as u64;
            }
        };
        if workers == 1 {
            search_worker(0);
        } else if workers <= par::threads() {
            par::for_each_worker(workers, search_worker);
        } else {
            // Only reached when a test explicitly overrides workers > par::threads().
            std::thread::scope(|sc| {
                for j in 0..workers {
                    sc.spawn(move || search_worker(j));
                }
            });
        }
        best.into_inner()
    }

    /// A uniform index in `[0, 2^bits)`.
    pub fn challenge_index(&mut self, bits: usize) -> usize {
        assert!(bits < 64);
        if bits == 0 {
            return 0;
        }
        (self.next_u64() & ((1u64 << bits) - 1)) as usize
    }
}

impl WordChannel for Transcript {
    #[inline]
    fn absorb_words(&mut self, label: &[u8], words: &[u64]) {
        self.absorb_words_framed(label, words);
    }

    #[inline]
    fn absorb_bytes(&mut self, label: &[u8], bytes: &[u8]) {
        self.absorb(label, bytes);
    }

    #[inline]
    fn draw_word(&mut self) -> u64 {
        self.next_u64()
    }

    #[cfg(feature = "std")]
    #[inline]
    fn find_pow_nonce(&self, label: &[u8], bits: u32, workers_override: Option<usize>) -> u64 {
        Transcript::find_pow_nonce(self, label, bits, workers_override)
    }

    #[cfg(feature = "alloc")]
    #[inline]
    fn absorb_field<F: Field>(&mut self, label: &[u8], values: &[F]) {
        Transcript::absorb_field(self, label, values);
    }

    #[inline]
    fn challenge<C: FromXof>(&mut self) -> C {
        C::from_channel(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn challenges_depend_on_everything() {
        let mut a = Transcript::new(b"t");
        let mut b = Transcript::new(b"t");
        a.absorb(b"x", b"12");
        b.absorb(b"x1", b"2");
        assert_ne!(a.challenge_ext(), b.challenge_ext());
        let mut c = Transcript::new(b"t");
        c.absorb(b"x", b"12");
        let first: Ext5 = c.challenge();
        assert_ne!(first, c.challenge());
        let mut d = Transcript::new(b"t");
        d.absorb(b"x", b"12");
        assert_eq!(first, d.challenge_ext());
    }

    #[test]
    fn find_pow_nonce_matches_naive_across_alignments_and_threads() {
        for pad_len in [0usize, 1, 7, 100, 104, 105, 111, 112, 113, 127, 128, 135] {
            let mut t = Transcript::new(b"pow-test");
            t.absorb(b"pad", &vec![0x5Au8; pad_len]);
            let bits = 8;
            let mask = (1u64 << bits) - 1;
            let want = (0u64..)
                .find(|&n| {
                    let mut x = t.clone();
                    x.absorb(b"whir/pow", &n.to_le_bytes());
                    x.next_u64() & mask == 0
                })
                .unwrap();
            for w in [1, 3, 8] {
                assert_eq!(t.find_pow_nonce(b"whir/pow", bits, Some(w)), want, "pad={pad_len}, w={w}");
            }
        }
    }
}
