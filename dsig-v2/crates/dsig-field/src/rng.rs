//! Randomness: [`SplitMix64`] for tests and benchmarks (not cryptographic) and [`XofRng`], a
//! TurboSHAKE256 stream seeded from the operating system, for prover coins (masks, salts).

use crate::ext5::Ext5;
use crate::fp::{Fp, P};
use crate::keccak::{DOMAIN_RNG, RATE, State, keccak_p12_batch};
#[cfg(feature = "alloc")]
use crate::keccak::{DOMAIN_PROVER_RNG, Sponge, keccak_p12};

const XOF_BATCH_BLOCKS: usize = 8;
const XOF_BUF_BYTES: usize = XOF_BATCH_BLOCKS * RATE;

#[inline(always)]
fn xof_state(seed_words: &[u64; 4], counter: u64) -> State {
    let mut s = [0u64; 25];
    s[0] = seed_words[0];
    s[1] = seed_words[1];
    s[2] = seed_words[2];
    s[3] = seed_words[3];
    s[4] = counter;
    s[5] = DOMAIN_RNG as u64;
    s[16] = 0x8000_0000_0000_0000;
    s
}

#[inline(always)]
fn squeeze_rate_block(s: &State, out: &mut [u8]) {
    debug_assert_eq!(out.len(), RATE);
    for i in 0..17 {
        out[8 * i..8 * i + 8].copy_from_slice(&s[i].to_le_bytes());
    }
}

fn fill_blocks_simd(seed_words: &[u64; 4], start_counter: u64, out: &mut [u8]) {
    debug_assert!(out.len().is_multiple_of(RATE));
    let total_blocks = out.len() / RATE;
    let mut states = [[0u64; 25]; XOF_BATCH_BLOCKS];
    let mut done = 0usize;
    while done < total_blocks {
        let take = XOF_BATCH_BLOCKS.min(total_blocks - done);
        for k in 0..take {
            states[k] = xof_state(seed_words, start_counter + (done + k) as u64);
        }
        keccak_p12_batch(&mut states[..take]);
        for k in 0..take {
            let off = (done + k) * RATE;
            squeeze_rate_block(&states[k], &mut out[off..off + RATE]);
        }
        done += take;
    }
}

#[derive(Clone, Debug)]
pub struct SplitMix64(u64);

impl SplitMix64 {
    pub const fn new(seed: u64) -> Self {
        Self(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    pub fn next_u128(&mut self) -> u128 {
        (self.next_u64() as u128) << 64 | self.next_u64() as u128
    }

    pub fn fp(&mut self) -> Fp {
        Fp::new(self.next_u64() % P)
    }

    pub fn ext5(&mut self) -> Ext5 {
        Ext5([(); 5].map(|_| self.fp()))
    }

    pub fn fill(&mut self, out: &mut [u8]) {
        for chunk in out.chunks_mut(8) {
            let v = self.next_u64().to_le_bytes();
            chunk.copy_from_slice(&v[..chunk.len()]);
        }
    }
}

/// A TurboSHAKE256 output stream: block `i` is `TurboSHAKE256(seed | i, 0x1D, 136)`.
///
/// Generates 8 counter-mode blocks in lockstep through SIMD `keccak_p12_batch` (and parallelizes
/// multi-kilobyte `fill` calls across worker threads under `std`) while preserving exact byte
/// parity with scalar `TurboSHAKE256`.
pub struct XofRng {
    seed_words: [u64; 4],
    counter: u64,
    buf: [u8; XOF_BUF_BYTES],
    used: usize,
}

impl XofRng {
    /// This stream from where it stands, to draw the same words a second time (a table rebuilt
    /// instead of held). Two uses of one stream are one set of coins.
    pub fn again(&self) -> Self {
        Self { seed_words: self.seed_words, counter: self.counter, buf: self.buf, used: self.used }
    }

    pub fn from_seed(seed: [u8; 32]) -> Self {
        let seed_words: [u64; 4] =
            core::array::from_fn(|i| u64::from_le_bytes(seed[8 * i..8 * i + 8].try_into().unwrap()));
        Self { seed_words, counter: 0, buf: [0; XOF_BUF_BYTES], used: XOF_BUF_BYTES }
    }

    /// Seeded from the operating system's random number generator.
    #[cfg(feature = "std")]
    pub fn from_os() -> std::io::Result<Self> {
        let mut seed = [0u8; 32];
        #[cfg(not(windows))]
        {
            use std::io::Read;
            std::fs::File::open("/dev/urandom")?.read_exact(&mut seed)?;
        }
        #[cfg(windows)]
        {
            #[link(name = "bcrypt")]
            unsafe extern "system" {
                #[link_name = "BCryptGenRandom"]
                fn gen_random(provider: *mut core::ffi::c_void, buf: *mut u8, len: u32, flags: u32) -> i32;
            }
            const BCRYPT_USE_SYSTEM_PREFERRED_RNG: u32 = 2;
            // SAFETY: the system provider takes a null handle and a writable 32-byte buffer.
            let status = unsafe {
                gen_random(core::ptr::null_mut(), seed.as_mut_ptr(), seed.len() as u32, BCRYPT_USE_SYSTEM_PREFERRED_RNG)
            };
            if status < 0 {
                return Err(std::io::Error::other(format!("BCryptGenRandom returned NTSTATUS {status:#010x}")));
            }
        }
        Ok(Self::from_seed(seed))
    }

    #[inline]
    fn refill(&mut self) {
        fill_blocks_simd(&self.seed_words, self.counter, &mut self.buf);
        self.counter += XOF_BATCH_BLOCKS as u64;
        self.used = 0;
    }

    pub fn fill(&mut self, mut out: &mut [u8]) {
        if out.is_empty() {
            return;
        }
        if self.used < XOF_BUF_BYTES {
            let take = (XOF_BUF_BYTES - self.used).min(out.len());
            out[..take].copy_from_slice(&self.buf[self.used..self.used + take]);
            self.used += take;
            out = &mut out[take..];
            if out.is_empty() {
                return;
            }
        }
        // Directly fill whole `RATE`-byte blocks without copying through `self.buf`.
        let full_blocks = out.len() / RATE;
        if full_blocks >= XOF_BATCH_BLOCKS {
            let direct_bytes = full_blocks * RATE;
            let (head, tail) = out.split_at_mut(direct_bytes);
            let start_counter = self.counter;
            let seed_words = self.seed_words;
            #[cfg(feature = "std")]
            if full_blocks >= 64 {
                crate::par::for_each_aligned_chunk_mut(head, RATE, 64, |byte_off, chunk| {
                    fill_blocks_simd(&seed_words, start_counter + (byte_off / RATE) as u64, chunk);
                });
            } else {
                fill_blocks_simd(&seed_words, start_counter, head);
            }
            #[cfg(not(feature = "std"))]
            fill_blocks_simd(&seed_words, start_counter, head);
            self.counter += full_blocks as u64;
            out = tail;
            if out.is_empty() {
                return;
            }
        }
        while !out.is_empty() {
            self.refill();
            let take = XOF_BUF_BYTES.min(out.len());
            out[..take].copy_from_slice(&self.buf[..take]);
            self.used = take;
            out = &mut out[take..];
        }
    }

    /// The stream's seed words and the number of bytes drawn from it so far.
    pub fn position(&self) -> ([u64; 4], u64) {
        (self.seed_words, self.counter * RATE as u64 - (XOF_BUF_BYTES - self.used) as u64)
    }

    /// Draw `n` bytes without producing them: the stream goes on as after a [`Self::fill`] of
    /// `n` bytes (a device that holds the seed makes them; [`Self::bytes_at`] reads any of them).
    pub fn skip(&mut self, n: u64) {
        let to = self.position().1 + n;
        if self.used as u64 + n <= XOF_BUF_BYTES as u64 {
            self.used += n as usize;
            return;
        }
        let block = to / RATE as u64;
        fill_blocks_simd(&self.seed_words, block, &mut self.buf);
        self.counter = block + XOF_BATCH_BLOCKS as u64;
        self.used = (to % RATE as u64) as usize;
    }

    /// Bytes `pos .. pos + out.len()` of the stream of `seed_words`.
    #[cfg(feature = "alloc")]
    pub fn bytes_at(seed_words: &[u64; 4], pos: u64, out: &mut [u8]) {
        if out.is_empty() {
            return;
        }
        let first = pos / RATE as u64;
        let last = (pos + out.len() as u64 - 1) / RATE as u64;
        let mut blocks = alloc::vec![0u8; (last - first + 1) as usize * RATE];
        fill_blocks_simd(seed_words, first, &mut blocks);
        let at = (pos - first * RATE as u64) as usize;
        out.copy_from_slice(&blocks[at..at + out.len()]);
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        if self.used + 8 <= XOF_BUF_BYTES {
            let v = u64::from_le_bytes(self.buf[self.used..self.used + 8].try_into().unwrap());
            self.used += 8;
            return v;
        }
        let mut b = [0u8; 8];
        self.fill(&mut b);
        u64::from_le_bytes(b)
    }

    /// Fill `out` with the words `out.len()` calls of [`Self::next_u64`] return, whole blocks at a
    /// time and spread over the worker pool ([`Self::fill`]).
    pub fn fill_words(&mut self, out: &mut [u64]) {
        // SAFETY: every byte pattern is a `u64`, and the bytes of `out` are its own.
        let bytes = unsafe { core::slice::from_raw_parts_mut(out.as_mut_ptr().cast::<u8>(), core::mem::size_of_val(out)) };
        self.fill(bytes);
        #[cfg(target_endian = "big")]
        out.iter_mut().for_each(|w| *w = w.swap_bytes());
    }

    pub fn fp(&mut self) -> Fp {
        loop {
            let v = self.next_u64() & ((1 << 61) - 1);
            if v < P {
                return Fp::from_canonical(v).unwrap();
            }
        }
    }

    pub fn ext5(&mut self) -> Ext5 {
        Ext5([(); 5].map(|_| self.fp()))
    }

    /// A prover's generator keyed on the caller's `seed` and on what is being proved: `label`,
    /// the byte strings `parts` (each framed by its length) and the word tables `tables` (each by
    /// its [`table_digest`]). A seed reused with a different witness or statement gives an
    /// unrelated stream, so two proofs never share masks, pads or blinds unless they prove the
    /// same thing from the same seed, and then they are the same proof.
    #[cfg(feature = "alloc")]
    pub fn bound(seed: [u8; 32], label: &[u8], parts: &[&[u8]], tables: &[&[u64]]) -> Self {
        Self::bound_inner(seed, label, parts, None, tables)
    }

    /// Like [`Self::bound`] with an additional first table, the concatenation of the slices
    /// passed to `write`. Only one group of eight chunks and the chunk digests are buffered.
    #[cfg(feature = "alloc")]
    pub fn bound_streaming(
        seed: [u8; 32],
        label: &[u8],
        parts: &[&[u8]],
        emit: impl FnOnce(&mut dyn FnMut(&[u64])),
        tables: &[&[u64]],
    ) -> Self {
        let first = {
            let mut batch = alloc::vec::Vec::new();
            let mut digests = alloc::vec::Vec::new();
            emit(&mut |mut words| {
                while !words.is_empty() {
                    let n = words.len().min(8 * CHUNK_WORDS - batch.len());
                    batch.extend_from_slice(&words[..n]);
                    words = &words[n..];
                    if batch.len() == 8 * CHUNK_WORDS {
                        digests.extend(words_digest_x8(&batch));
                        batch.clear();
                    }
                }
            });
            finish_table_digest(&digests, &batch)
        };
        Self::bound_inner(seed, label, parts, Some(first), tables)
    }

    #[cfg(feature = "alloc")]
    fn bound_inner(seed: [u8; 32], label: &[u8], parts: &[&[u8]], first: Option<[u8; 32]>, tables: &[&[u64]]) -> Self {
        let mut s = Sponge::new(12);
        s.absorb(&(label.len() as u64).to_le_bytes());
        s.absorb(label);
        s.absorb(&seed);
        s.absorb(&(parts.len() as u64).to_le_bytes());
        for p in parts {
            s.absorb(&(p.len() as u64).to_le_bytes());
            s.absorb(p);
        }
        s.absorb(&(tables.len() as u64 + u64::from(first.is_some())).to_le_bytes());
        if let Some(digest) = first {
            s.absorb(&digest);
        }
        for t in tables {
            s.absorb(&table_digest(t));
        }
        let mut key = [0u8; 32];
        s.finalize_into(DOMAIN_PROVER_RNG, &mut key);
        Self::from_seed(key)
    }

    /// Rekey in place: the next 32 bytes of this stream become the seed of [`Self::bound`].
    #[cfg(feature = "alloc")]
    pub fn rebind(&mut self, label: &[u8], parts: &[&[u8]], tables: &[&[u64]]) {
        let mut seed = [0u8; 32];
        self.fill(&mut seed);
        *self = Self::bound(seed, label, parts, tables);
    }
}

/// `TurboSHAKE256(words little-endian, DOMAIN_PROVER_RNG, 32)`, absorbed a lane at a time.
#[cfg(feature = "alloc")]
fn words_digest(words: &[u64]) -> [u8; 32] {
    const RATE_LANES: usize = RATE / 8;
    let mut st: State = [0u64; 25];
    let mut blocks = words.chunks_exact(RATE_LANES);
    for b in &mut blocks {
        for (lane, &w) in st.iter_mut().zip(b) {
            *lane ^= w;
        }
        keccak_p12(&mut st);
    }
    let rem = blocks.remainder();
    for (lane, &w) in st.iter_mut().zip(rem) {
        *lane ^= w;
    }
    st[rem.len()] ^= DOMAIN_PROVER_RNG as u64;
    st[RATE_LANES - 1] ^= 0x8000_0000_0000_0000;
    keccak_p12(&mut st);
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
    }
    out
}

/// [`words_digest`] of each of eight equally long runs of words that lie one after another, absorbed side by side.
#[cfg(feature = "alloc")]
fn words_digest_x8(words: &[u64]) -> [[u8; 32]; 8] {
    const RATE_LANES: usize = RATE / 8;
    let len = words.len() / 8;
    let mut st: [State; 8] = [[0u64; 25]; 8];
    let mut absorb = |at: usize, n: usize, last: bool| {
        for (st, run) in st.iter_mut().zip(words.chunks_exact(len)) {
            for (lane, &w) in st.iter_mut().zip(&run[at..at + n]) {
                *lane ^= w;
            }
            if last {
                st[n] ^= DOMAIN_PROVER_RNG as u64;
                st[RATE_LANES - 1] ^= 0x8000_0000_0000_0000;
            }
        }
        keccak_p12_batch(&mut st);
    };
    let blocks = len / RATE_LANES;
    (0..blocks).for_each(|b| absorb(b * RATE_LANES, RATE_LANES, false));
    absorb(blocks * RATE_LANES, len % RATE_LANES, true);
    st.map(|st| {
        let mut out = [0u8; 32];
        out.chunks_exact_mut(8).zip(st).for_each(|(o, w)| o.copy_from_slice(&w.to_le_bytes()));
        out
    })
}

#[cfg(feature = "alloc")]
const CHUNK_WORDS: usize = 1 << 15;

/// A 32-byte digest of a word table: [`words_digest`] of each `2^15`-word chunk (eight at a time, and in
/// parallel), then `TurboSHAKE256(len || chunk digests)`. One pass over the table at hashing speed, spread
/// over the worker pool.
#[cfg(feature = "alloc")]
pub fn table_digest(words: &[u64]) -> [u8; 32] {
    let (eights, rest) = words.split_at(words.len() - words.len() % (8 * CHUNK_WORDS));
    let first = crate::par::map_range(eights.len() / (8 * CHUNK_WORDS), 1, |i| {
        words_digest_x8(&eights[8 * CHUNK_WORDS * i..][..8 * CHUNK_WORDS])
    });
    finish_table_digest(first.as_flattened(), rest)
}

#[cfg(feature = "alloc")]
fn finish_table_digest(first: &[[u8; 32]], rest: &[u64]) -> [u8; 32] {
    let len = first.len() as u64 * CHUNK_WORDS as u64 + rest.len() as u64;
    let last = crate::par::map_range(rest.len().div_ceil(CHUNK_WORDS), 1, |i| {
        words_digest(&rest[CHUNK_WORDS * i..((i + 1) * CHUNK_WORDS).min(rest.len())])
    });
    let mut s = Sponge::new(12);
    s.absorb(&len.to_le_bytes());
    for p in first.iter().chain(&last) {
        s.absorb(p);
    }
    let mut out = [0u8; 32];
    s.finalize_into(DOMAIN_PROVER_RNG, &mut out);
    out
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::keccak::turboshake256;

    #[test]
    fn table_digest_is_turboshake_over_chunks_and_bound_streams_separate_witnesses() {
        let mut g = SplitMix64::new(9);
        for n in [0usize, 1, 16, 17, 18, 1 << 15, (1 << 15) + 5, 3 << 15, 8 << 15, (17 << 15) + 5] {
            let words: alloc::vec::Vec<u64> = (0..n).map(|_| g.next_u64()).collect();
            let mut cat = (n as u64).to_le_bytes().to_vec();
            for c in words.chunks(1 << 15) {
                let bytes: alloc::vec::Vec<u8> = c.iter().flat_map(|w| w.to_le_bytes()).collect();
                let mut d = [0u8; 32];
                turboshake256(&bytes, DOMAIN_PROVER_RNG, &mut d);
                cat.extend_from_slice(&d);
            }
            let mut expect = [0u8; 32];
            turboshake256(&cat, DOMAIN_PROVER_RNG, &mut expect);
            assert_eq!(table_digest(&words), expect, "n={n}");
            let streamed = XofRng::bound_streaming([7; 32], b"t", &[b"stmt"], |write| {
                write(&[]);
                for part in words.chunks(1031) {
                    write(part);
                }
            }, &[&[42]]);
            let flat = XofRng::bound([7; 32], b"t", &[b"stmt"], &[&words, &[42]]);
            assert_eq!(streamed.position(), flat.position(), "n={n}");
        }

        let seed = [7u8; 32];
        let a = [1u64, 2, 3];
        let b = [1u64, 2, 4];
        let first = |mut r: XofRng| r.next_u64();
        let ra = first(XofRng::bound(seed, b"t", &[b"stmt"], &[&a]));
        assert_eq!(ra, first(XofRng::bound(seed, b"t", &[b"stmt"], &[&a])), "same seed, same witness: same stream");
        assert_ne!(ra, first(XofRng::bound(seed, b"t", &[b"stmt"], &[&b])), "same seed, other witness");
        assert_ne!(ra, first(XofRng::bound(seed, b"t", &[b"stmT"], &[&a])), "same seed, other statement");
        assert_ne!(ra, first(XofRng::bound([8; 32], b"t", &[b"stmt"], &[&a])), "other seed");
        // Framing: moving a byte between parts changes the key.
        assert_ne!(
            first(XofRng::bound(seed, b"t", &[b"ab", b"c"], &[])),
            first(XofRng::bound(seed, b"t", &[b"a", b"bc"], &[]))
        );
    }

    #[test]
    fn fill_words_is_the_stream_of_next_u64() {
        for (skip, n) in [(0usize, 0usize), (0, 1), (3, 100), (5, 4096), (0, 50_000), (17, 50_001)] {
            let (mut a, mut b) = (XofRng::from_seed([0x5a; 32]), XofRng::from_seed([0x5a; 32]));
            // An unaligned start in the buffer too.
            a.fill(&mut alloc::vec![0u8; skip]);
            b.fill(&mut alloc::vec![0u8; skip]);
            let mut out = alloc::vec![0u64; n];
            a.fill_words(&mut out);
            assert!(out.iter().all(|&w| w == b.next_u64()), "skip={skip} n={n}");
            assert_eq!(a.next_u64(), b.next_u64(), "the streams go on together, skip={skip} n={n}");
        }
    }

    #[test]
    fn xof_rng_batched_and_parallel_match_scalar_stream() {
        let seed = [0x42u8; 32];
        let mut ref_bytes = alloc::vec![0u8; 25_000];
        let mut counter = 0u64;
        for chunk in ref_bytes.chunks_mut(RATE) {
            let mut input = [0u8; 40];
            input[..32].copy_from_slice(&seed);
            input[32..].copy_from_slice(&counter.to_le_bytes());
            let mut blk = [0u8; RATE];
            turboshake256(&input, DOMAIN_RNG, &mut blk);
            chunk.copy_from_slice(&blk[..chunk.len()]);
            counter += 1;
        }

        // Mixed unaligned small + large fills.
        let mut rng = XofRng::from_seed(seed);
        let mut got = alloc::vec![0u8; ref_bytes.len()];
        let mut off = 0usize;
        for &sz in &[1usize, 7, 8, 13, 136, 1087, 1088, 1089, 15_000] {
            let take = sz.min(got.len() - off);
            rng.fill(&mut got[off..off + take]);
            off += take;
        }
        rng.fill(&mut got[off..]);
        assert_eq!(got, ref_bytes);

        // `next_u64` stream parity.
        let mut rng2 = XofRng::from_seed(seed);
        for (i, chunk) in ref_bytes.chunks_exact(8).take(400).enumerate() {
            assert_eq!(rng2.next_u64(), u64::from_le_bytes(chunk.try_into().unwrap()), "u64 {i}");
        }

        // Skipping bytes leaves the stream where drawing them would, at its position; any bytes
        // can be read back from the seed.
        let mut rng3 = XofRng::from_seed(seed);
        let mut pos = 0usize;
        for &(skip, take) in &[(0usize, 3usize), (5, 8), (1080, 16), (2, 1), (7000, 40), (136, 136), (13, 9)] {
            rng3.skip(skip as u64);
            pos += skip;
            assert_eq!(rng3.position(), (XofRng::from_seed(seed).seed_words, pos as u64));
            let mut got = alloc::vec![0u8; take];
            rng3.fill(&mut got);
            assert_eq!(got, ref_bytes[pos..pos + take], "after skipping to {pos}");
            let mut again = alloc::vec![0u8; take];
            XofRng::bytes_at(&rng3.position().0, pos as u64, &mut again);
            assert_eq!(again, got, "bytes at {pos}");
            pos += take;
        }
    }
}
