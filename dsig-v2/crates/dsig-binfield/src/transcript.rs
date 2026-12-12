//! The binary proof system's Fiat–Shamir transcript.
//!
//! Every absorb and every draw of the binary system goes through a typed, word-level method of
//! [`BinTranscript`]: field elements, words, counts, digests, small parameters and the header's
//! byte strings. Each method names what it absorbs, so the encoding is decided here and nowhere
//! else (`notes/wire.md` section 9). Today the transcript is the byte-framed
//! [`dsig_field::Transcript`] and each method absorbs `label` with the value's bytes, which are
//! the bytes the call sites absorbed before; the switch to the word duplex of wire.md 2.1 changes
//! this file and not its callers.
//!
//! A protocol of another field (an `Fp` or lattice protocol on a binary proof's transcript, the
//! shared sum-check helpers) speaks through [`WordChannel`], which this transcript implements.

use dsig_field::keccak::{Digest, Digest32, Sponge};
use dsig_field::{Field, Transcript, WordChannel};

use crate::ext::BinExt;
use crate::gf64::GF2_64;
use crate::merkle::BinDigest;

#[derive(Clone)]
pub struct BinTranscript(Transcript);

impl BinTranscript {
    /// A transcript for the application context `context` (a protocol label today).
    pub fn new(context: &[u8]) -> Self {
        Self(Transcript::with_domain(b"dsig-v2/bin-transcript", context))
    }

    #[inline]
    pub fn inner(&self) -> &Transcript {
        &self.0
    }

    #[inline]
    pub fn inner_mut(&mut self) -> &mut Transcript {
        &mut self.0
    }

    #[inline]
    pub fn absorb(&mut self, label: &[u8], data: &[u8]) {
        self.0.absorb(label, data);
    }

    /// `GF(2^64)` elements, one word each.
    #[inline]
    pub fn absorb_gf64(&mut self, label: &[u8], values: &[GF2_64]) {
        self.0.absorb_field(label, values);
    }

    /// `GF(2^320)` elements, five words each, `c0` first.
    #[inline]
    pub fn absorb_ext(&mut self, label: &[u8], values: &[BinExt]) {
        self.0.absorb_field(label, values);
    }

    /// Words: indices, parameters, packed bits, nonces.
    #[inline]
    pub fn absorb_words(&mut self, label: &[u8], words: &[u64]) {
        WordChannel::absorb_words(&mut self.0, label, words);
    }

    /// One word.
    #[inline]
    pub fn absorb_word(&mut self, label: &[u8], word: u64) {
        self.absorb_words(label, &[word]);
    }

    /// A count or a length, one word.
    #[inline]
    pub fn absorb_count(&mut self, label: &[u8], count: usize) {
        self.absorb_words(label, &[count as u64]);
    }

    /// A digest of the binary system's Merkle trees ([`BinDigest`]).
    #[inline]
    pub fn absorb_digest(&mut self, label: &[u8], digest: &BinDigest) {
        self.0.absorb(label, digest);
    }

    /// An application digest (`Digest50`: a nullifier, a key, a statement digest) absorbed on a
    /// binary proof's transcript. Its width is the application's, not the proof system's.
    #[inline]
    pub fn absorb_app_digest(&mut self, label: &[u8], digest: &Digest) {
        self.0.absorb(label, digest);
    }

    /// A 32-byte digest (the `Everyday80` trees of the hiding openings).
    #[inline]
    pub fn absorb_digest32(&mut self, label: &[u8], digest: &Digest32) {
        self.0.absorb(label, digest);
    }

    /// Small parameters (tags, tiers, shift amounts), each below 256 and one byte today.
    #[inline]
    pub fn absorb_small(&mut self, label: &[u8], params: &[u8]) {
        self.0.absorb(label, params);
    }

    /// A byte string of the header (wire.md 2.2): the application's context, a descriptor or a
    /// layout until it is words, an external proof-of-work header.
    #[inline]
    pub fn absorb_header(&mut self, label: &[u8], bytes: &[u8]) {
        self.0.absorb(label, bytes);
    }

    #[inline]
    pub fn next_u64(&mut self) -> u64 {
        self.0.next_u64()
    }

    /// The next drawn word.
    #[inline]
    pub fn draw_word(&mut self) -> u64 {
        self.0.next_u64()
    }

    /// A uniform element of `GF(2^64)` (every 64-bit string is canonical, zero rejection).
    #[inline]
    pub fn challenge_gf64(&mut self) -> GF2_64 {
        self.0.challenge()
    }

    /// A uniform element of `GF(2^320)` (every 320-bit string is canonical, zero rejection).
    #[inline]
    pub fn challenge_ext(&mut self) -> BinExt {
        self.0.challenge()
    }

    #[inline]
    pub fn challenge_exts(&mut self, count: usize) -> Vec<BinExt> {
        self.0.challenges(count)
    }

    /// A uniform index in `[0, 2^bits)`: the low bits of one drawn word.
    #[inline]
    pub fn challenge_index(&mut self, bits: usize) -> usize {
        self.0.challenge_index(bits)
    }

    /// Four drawn words as 32 bytes (a seed: per-round tree salts, an off-transcript grind).
    #[inline]
    pub fn challenge_bytes32(&mut self) -> [u8; 32] {
        WordChannel::challenge_bytes32(self)
    }

    /// The smallest nonce `n` such that absorbing `n` under `label` (as [`Self::absorb_word`])
    /// and drawing one word gives a word whose low `bits` bits are zero.
    #[inline]
    pub fn find_pow_nonce(&self, label: &[u8], bits: u32, workers_override: Option<usize>) -> u64 {
        self.0.find_pow_nonce(label, bits, workers_override)
    }

    /// The byte-framed transcript's sponge, read by the tests that hand a verifier program the
    /// state its opening resumes from. The switch replaces it by the duplex's 25 words.
    #[inline]
    pub fn framed_sponge(&self) -> &Sponge {
        self.0.sponge()
    }
}

impl WordChannel for BinTranscript {
    #[inline]
    fn absorb_words(&mut self, label: &[u8], words: &[u64]) {
        BinTranscript::absorb_words(self, label, words);
    }

    #[inline]
    fn absorb_bytes(&mut self, label: &[u8], bytes: &[u8]) {
        self.absorb_header(label, bytes);
    }

    #[inline]
    fn draw_word(&mut self) -> u64 {
        BinTranscript::draw_word(self)
    }

    #[inline]
    fn find_pow_nonce(&self, label: &[u8], bits: u32, workers_override: Option<usize>) -> u64 {
        BinTranscript::find_pow_nonce(self, label, bits, workers_override)
    }

    #[inline]
    fn absorb_field<F: Field>(&mut self, label: &[u8], values: &[F]) {
        self.0.absorb_field(label, values);
    }
}
