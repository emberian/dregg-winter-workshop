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

use crate::ext::{BinExt, ChallengeField};
use crate::gf64::GF2_64;
use crate::merkle::BinDigest;

/// The format word, `"dsig/w1\0"` read as a little-endian word (wire.md 2.3 item 1).
pub const FORMAT_WORD: u64 = u64::from_le_bytes(*b"dsig/w1\0");

#[derive(Clone)]
pub struct BinTranscript(Engine);

#[derive(Clone)]
enum Engine {
    Native(Duplex),
    Evm(evm::Chain),
}

mod evm;

pub use evm::{ChainEvent, swap_chain_tap, with_chain_tap};

#[cfg(feature = "verification-trace")]
pub use evm::EvmTranscriptCall;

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
        Self(Engine::Native(d))
    }

    /// The transcript of a proof a chain verifies (Lean `Dsig.Emit.KeccakChain`,
    /// `BinPcsVerify.Transcript.chain`): the word schedule of [`Self::new`] on a native Keccak-256
    /// hash chain, which the EVM's `KECCAK256` and Solana's `sol_keccak256` compute.
    /// Each block is the concatenation of two native KECCAK256 outputs on
    /// `limb || op || consumed || "DRGF1" || chain64 || pending`. Limb is byte
    /// 4 then 5. Op is byte 0 for draws, 1 for alignment. Consumed is the
    /// number of u64 words read from the preceding output (0..8). Start at
    /// 64 zero bytes. Pending words and challenge words are little-endian.
    /// Absorbing after a draw discards unread words. The next block binds the
    /// full previous output even if only one word was consumed. A new block
    /// is drawn after eight consecutive words. Align closes any pending
    /// absorbs or draws and leaves the chain ready for another frame.
    ///
    /// Its Fiat–Shamir statement is over Keccak-256 as a random oracle on these frames (the limb and
    /// op bytes separate them from the Merkle suite's `0x1A`/`0x1B` headers). The duplex's state
    /// export ([`Self::state`], [`Self::pow_base`]) does not apply.
    pub fn new_evm(context: &[u8]) -> Self {
        Self::with_evm_chain(context, evm::Chain::new())
    }

    fn with_evm_chain(context: &[u8], chain: evm::Chain) -> Self {
        let mut t = Self(Engine::Evm(chain));
        t.absorb_word(b"format", FORMAT_WORD);
        t.absorb_header(b"context", context);
        t
    }

    /// Whether this transcript uses the full-round EVM hash chain.
    pub const fn is_evm(&self) -> bool {
        match &self.0 {
            Engine::Native(_) => false,
            Engine::Evm(_) => true,
        }
    }

    /// The current limb-4 frame: header, chain, and pending absorbed words.
    /// This is the next hash input if a draw needs a new output block.
    pub fn evm_pending_frame(&self) -> Option<&[u8]> {
        match &self.0 {
            Engine::Native(_) => None,
            Engine::Evm(d) => Some(&d.frame),
        }
    }

    /// The transcript an aligned one handed over as its 25 state words (a verifier program
    /// resuming an opening inside a proof).
    pub fn from_aligned_state(state: State) -> Self {
        Self(Engine::Native(Duplex::from_aligned_state(state)))
    }

    /// The transcript whose duplex [`Self::device_duplex`] exported, at any point of its schedule.
    pub fn from_device_duplex(words: &[u64; 44]) -> Option<Self> {
        Duplex::import(words).map(|d| Self(Engine::Native(d)))
    }

    /// `GF(2^64)` elements, one word each.
    #[inline]
    pub fn absorb_gf64(&mut self, _label: &[u8], values: &[GF2_64]) {
        for v in values {
            self.absorb_word(_label, v.0);
        }
    }

    /// Challenge-field elements, [`ChallengeField::WORDS`] words each, `c0` first.
    #[inline]
    pub fn absorb_ext<E: ChallengeField>(&mut self, label: &[u8], values: &[E]) {
        WordChannel::absorb_field(self, label, values);
    }

    /// Words: indices, parameters, packed bits, nonces.
    #[inline]
    pub fn absorb_words(&mut self, _label: &[u8], words: &[u64]) {
        for &w in words {
            self.absorb_word(_label, w);
        }
    }

    /// One word.
    #[inline]
    pub fn absorb_word(&mut self, _label: &[u8], word: u64) {
        match &mut self.0 {
            Engine::Native(d) => d.absorb(word),
            Engine::Evm(d) => d.absorb(word),
        }
    }

    /// A count or a length, one word.
    #[inline]
    pub fn absorb_count(&mut self, _label: &[u8], count: usize) {
        self.absorb_word(_label, count as u64);
    }

    /// A 48-byte digest ([`BinDigest`]), six words.
    #[inline]
    pub fn absorb_digest(&mut self, _label: &[u8], digest: &BinDigest) {
        words_of(digest).for_each(|w| self.absorb_word(_label, w));
    }

    /// A Merkle digest of `width`: its `width.words()` words.
    #[inline]
    pub fn absorb_digest_at(&mut self, _label: &[u8], digest: &BinDigest, width: crate::merkle::DigestWidth) {
        words_of(digest).take(width.words()).for_each(|w| self.absorb_word(_label, w));
    }

    /// An application digest (`Digest50`: a nullifier, a key, a statement digest) absorbed on a
    /// binary proof's transcript: seven words, the last zero-padded. Its width is the
    /// application's, not the proof system's.
    #[inline]
    pub fn absorb_app_digest(&mut self, _label: &[u8], digest: &Digest) {
        words_of(digest).for_each(|w| self.absorb_word(_label, w));
    }

    /// A 32-byte digest (the `Everyday80` trees of the hiding openings), four words.
    #[inline]
    pub fn absorb_digest32(&mut self, _label: &[u8], digest: &Digest32) {
        words_of(digest).for_each(|w| self.absorb_word(_label, w));
    }

    /// Small parameters (tags, tiers, shift amounts), one word each.
    #[inline]
    pub fn absorb_small(&mut self, _label: &[u8], params: &[u8]) {
        params.iter().for_each(|&b| self.absorb_word(_label, b as u64));
    }

    /// A byte string of the header (wire.md 2.2): one word holding its length in bytes, then the
    /// bytes as little-endian words, zero-padded.
    #[inline]
    pub fn absorb_header(&mut self, _label: &[u8], bytes: &[u8]) {
        self.absorb_count(_label, bytes.len());
        words_of(bytes).for_each(|w| self.absorb_word(_label, w));
    }

    /// Close the pending block (wire.md 2.3): where an opening inside a proof starts, so a
    /// program verifying it resumes from the 25 state words with nothing pending.
    #[inline]
    pub fn align(&mut self) {
        match &mut self.0 {
            Engine::Native(d) => d.align(),
            Engine::Evm(d) => d.align(),
        };
    }

    /// Whether nothing is pending (as after [`Self::align`]).
    #[inline]
    pub fn is_aligned(&self) -> bool {
        self.pending_len() == 0 && self.squeeze_pos().is_none()
    }

    /// The duplex's 25 state words (meaningful as a hand-over only when [`Self::is_aligned`]).
    /// Panics for EVM frames. Clone the transcript to retain the backend.
    #[inline]
    pub fn state(&self) -> &State {
        match &self.0 {
            Engine::Native(d) => d.state(),
            Engine::Evm(_) => panic!("P12 duplex state unavailable on an EVM transcript"),
        }
    }

    /// The words a device continuing this transcript starts from ([`Duplex::export`]); `None`
    /// for an EVM chain, which only the host runs.
    #[inline]
    pub fn device_duplex(&self) -> Option<[u64; 44]> {
        match &self.0 {
            Engine::Native(d) => Some(d.export()),
            Engine::Evm(_) => None,
        }
    }

    /// Number of pending un-flushed absorbed words in the underlying [`Duplex`].
    #[inline]
    pub const fn pending_len(&self) -> usize {
        match &self.0 {
            Engine::Native(d) => d.pending_len(),
            Engine::Evm(d) => d.pending_len(),
        }
    }

    /// Current word position in the active squeeze block (17 native or 8 EVM words) (`None` when absorbing).
    #[inline]
    pub const fn squeeze_pos(&self) -> Option<usize> {
        match &self.0 {
            Engine::Native(d) => d.squeeze_pos(),
            Engine::Evm(d) => d.squeeze_pos(),
        }
    }

    /// The next drawn word.
    #[inline]
    pub fn draw_word(&mut self) -> u64 {
        match &mut self.0 {
            Engine::Native(d) => d.draw(),
            Engine::Evm(d) => d.draw(),
        }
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

    /// A uniform element of the challenge field `E`: [`ChallengeField::WORDS`] drawn words, `c0` first.
    #[inline]
    pub fn challenge_field<E: ChallengeField>(&mut self) -> E {
        WordChannel::challenge(self)
    }

    #[inline]
    pub fn challenge_fields<E: ChallengeField>(&mut self, count: usize) -> Vec<E> {
        (0..count).map(|_| self.challenge_field()).collect()
    }

    /// A uniform index in `[0, 2^bits)`: the low bits of one drawn word.
    #[inline]
    pub fn challenge_index(&mut self, bits: usize) -> usize {
        assert!(bits < 64);
        (self.draw_word() & ((1u64 << bits) - 1)) as usize
    }

    /// Four drawn words as 32 bytes (a seed: per-round tree salts, an off-transcript grind).
    #[inline]
    pub fn challenge_bytes32(&mut self) -> [u8; 32] {
        WordChannel::challenge_bytes32(self)
    }

    /// The padded `Keccak-p[1600, 12]` base state and nonce word index (`0..16`) for
    /// [`Self::find_pow_nonce`].
    /// Panics for EVM frames, which use full-round Keccak.
    #[inline]
    pub fn pow_base(&self) -> (State, usize) {
        match &self.0 {
            Engine::Native(d) => d.pow_base(),
            Engine::Evm(_) => panic!("P12 duplex pow_base unavailable on an EVM transcript"),
        }
    }

    /// The smallest nonce `n` such that absorbing `n` (as [`Self::absorb_word`]) and drawing one
    /// word gives a word whose low `bits` bits are zero (wire.md 2.4). The label is not absorbed.
    #[inline]
    pub fn find_pow_nonce(&self, _label: &[u8], bits: u32, workers_override: Option<usize>) -> u64 {
        match &self.0 {
            Engine::Native(d) => d.find_pow_nonce(bits, workers_override),
            Engine::Evm(d) => d.find_pow_nonce(bits, workers_override),
        }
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
