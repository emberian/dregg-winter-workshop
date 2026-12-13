//! The binary proof system's Fiat–Shamir transcript: the word duplex of `notes/wire.md` 2.1
//! ([`dsig_field::Duplex`]), with no labels and no lengths.
//!
//! Every absorb and every draw of the binary system goes through a typed, word-level method of
//! [`BinTranscript`]: field elements, words, counts, digests, small parameters and the header's
//! byte strings (wire.md 2.2). The labels the methods take name the call site for a reader and
//! are not absorbed: what separates two messages is the schedule (wire.md 2.5), fixed by the
//! header, the program and the layout.
//!
//! A protocol of another field (an `Fp` or lattice protocol on a binary proof's transcript, the
//! shared sum-check helpers) speaks through [`WordChannel`], which this transcript implements.

use dsig_field::keccak::{Digest, Digest32, State};
use dsig_field::{Duplex, WordChannel};

use crate::ext::BinExt;
use crate::gf64::GF2_64;
use crate::merkle::BinDigest;

/// The format word, `"dsig/w1\0"` read as a little-endian word (wire.md 2.3 item 1).
pub const FORMAT_WORD: u64 = u64::from_le_bytes(*b"dsig/w1\0");

#[derive(Clone)]
pub struct BinTranscript(Duplex);

/// Bytes as little-endian words, the last one padded with zeros (no length word: for values of
/// a width the schedule fixes).
fn words_of(bytes: &[u8]) -> impl Iterator<Item = u64> + '_ {
    bytes.chunks(8).map(|c| {
        let mut w = [0u8; 8];
        w[..c.len()].copy_from_slice(c);
        u64::from_le_bytes(w)
    })
}

impl BinTranscript {
    /// A transcript for the application context `context`: the format word, then the context as
    /// a byte string (wire.md 2.3 items 1 and 2).
    pub fn new(context: &[u8]) -> Self {
        let mut d = Duplex::new();
        d.absorb(FORMAT_WORD);
        d.absorb_bytes(context);
        Self(d)
    }

    /// The transcript an aligned one handed over as its 25 state words (a verifier program
    /// resuming an opening inside a proof).
    pub fn from_aligned_state(state: State) -> Self {
        Self(Duplex::from_aligned_state(state))
    }

    /// `GF(2^64)` elements, one word each.
    #[inline]
    pub fn absorb_gf64(&mut self, _label: &[u8], values: &[GF2_64]) {
        for v in values {
            self.0.absorb(v.0);
        }
    }

    /// `GF(2^320)` elements, five words each, `c0` first.
    #[inline]
    pub fn absorb_ext(&mut self, label: &[u8], values: &[BinExt]) {
        WordChannel::absorb_field(self, label, values);
    }

    /// Words: indices, parameters, packed bits, nonces.
    #[inline]
    pub fn absorb_words(&mut self, _label: &[u8], words: &[u64]) {
        self.0.absorb_words(words);
    }

    /// One word.
    #[inline]
    pub fn absorb_word(&mut self, _label: &[u8], word: u64) {
        self.0.absorb(word);
    }

    /// A count or a length, one word.
    #[inline]
    pub fn absorb_count(&mut self, _label: &[u8], count: usize) {
        self.0.absorb(count as u64);
    }

    /// A digest of the binary system's Merkle trees ([`BinDigest`]), six words.
    #[inline]
    pub fn absorb_digest(&mut self, _label: &[u8], digest: &BinDigest) {
        self.0.absorb_digest48(digest);
    }

    /// An application digest (`Digest50`: a nullifier, a key, a statement digest) absorbed on a
    /// binary proof's transcript: seven words, the last zero-padded. Its width is the
    /// application's, not the proof system's.
    #[inline]
    pub fn absorb_app_digest(&mut self, _label: &[u8], digest: &Digest) {
        words_of(digest).for_each(|w| self.0.absorb(w));
    }

    /// A 32-byte digest (the `Everyday80` trees of the hiding openings), four words.
    #[inline]
    pub fn absorb_digest32(&mut self, _label: &[u8], digest: &Digest32) {
        words_of(digest).for_each(|w| self.0.absorb(w));
    }

    /// Small parameters (tags, tiers, shift amounts), one word each.
    #[inline]
    pub fn absorb_small(&mut self, _label: &[u8], params: &[u8]) {
        params.iter().for_each(|&b| self.0.absorb(b as u64));
    }

    /// A byte string of the header (wire.md 2.2): one word holding its length in bytes, then the
    /// bytes as little-endian words, zero-padded.
    #[inline]
    pub fn absorb_header(&mut self, _label: &[u8], bytes: &[u8]) {
        self.0.absorb_bytes(bytes);
    }

    /// Close the pending block (wire.md 2.3): where an opening inside a proof starts, so a
    /// program verifying it resumes from the 25 state words with nothing pending.
    #[inline]
    pub fn align(&mut self) {
        self.0.align();
    }

    /// Whether nothing is pending (as after [`Self::align`]).
    #[inline]
    pub fn is_aligned(&self) -> bool {
        self.0.is_aligned()
    }

    /// The duplex's 25 state words (meaningful as a hand-over only when [`Self::is_aligned`]).
    #[inline]
    pub fn state(&self) -> &State {
        self.0.state()
    }

    /// Number of pending un-flushed absorbed words in the underlying [`Duplex`].
    #[inline]
    pub const fn pending_len(&self) -> usize {
        self.0.pending_len()
    }

    /// Current word position in the active 17-word squeeze block (`None` when absorbing).
    #[inline]
    pub const fn squeeze_pos(&self) -> Option<usize> {
        self.0.squeeze_pos()
    }

    /// The next drawn word.
    #[inline]
    pub fn draw_word(&mut self) -> u64 {
        self.0.draw()
    }

    /// A uniform element of `GF(2^64)`: one drawn word (every 64-bit string is canonical).
    #[inline]
    pub fn challenge_gf64(&mut self) -> GF2_64 {
        WordChannel::challenge(self)
    }

    /// A uniform element of `GF(2^320)`: five drawn words, `c0` first.
    #[inline]
    pub fn challenge_ext(&mut self) -> BinExt {
        WordChannel::challenge(self)
    }

    #[inline]
    pub fn challenge_exts(&mut self, count: usize) -> Vec<BinExt> {
        (0..count).map(|_| self.challenge_ext()).collect()
    }

    /// A uniform index in `[0, 2^bits)`: the low bits of one drawn word.
    #[inline]
    pub fn challenge_index(&mut self, bits: usize) -> usize {
        assert!(bits < 64);
        (self.0.draw_index(bits as u32)) as usize
    }

    /// Four drawn words as 32 bytes (a seed: per-round tree salts, an off-transcript grind).
    #[inline]
    pub fn challenge_bytes32(&mut self) -> [u8; 32] {
        WordChannel::challenge_bytes32(self)
    }

    /// The padded `Keccak-p[1600, 12]` base state and nonce word index (`0..16`) for
    /// [`Self::find_pow_nonce`].
    #[inline]
    pub fn pow_base(&self) -> (State, usize) {
        self.0.pow_base()
    }

    /// The smallest nonce `n` such that absorbing `n` (as [`Self::absorb_word`]) and drawing one
    /// word gives a word whose low `bits` bits are zero (wire.md 2.4). The label is not absorbed.
    #[inline]
    pub fn find_pow_nonce(&self, _label: &[u8], bits: u32, workers_override: Option<usize>) -> u64 {
        self.0.find_pow_nonce(bits, workers_override)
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

}
