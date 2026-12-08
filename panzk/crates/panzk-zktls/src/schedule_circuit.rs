//! The TLS 1.3 key schedule of [`crate::key_schedule`] on the word spine.
//!
//! Twenty embeddings of the Lean-emitted `sha256_compress.wprog` compute, from eight hidden words
//! holding the handshake secret, the six `HMAC-SHA256` values of the chain: `SHTS`, `derived`,
//! the master secret, the application traffic secret, the write key and the write IV. An `HMAC`
//! under a 32-byte key and a one-block message is four compressions, two of which (the `ipad` and
//! `opad` blocks) are shared by every `HMAC` under the same key.
//!
//! A SHA-256 word is the low half of a 64-bit trace word; high halves are unconstrained and
//! nothing reads them. Chaining is by naming the same trace word: a compression's output words
//! are the next one's chaining value or message words. Everything public (the SHA-256 IV, the
//! `HkdfLabel` blocks with both transcript hashes, padding, the opened `SHTS`, the record's
//! sequence number, the ChaCha20 block counters) is pinned by the wiring; `xor3.wprog` forms the
//! key pads and `nonce = write_iv XOR seq`; and the write key and nonce reach the ChaCha20
//! gadgets by bit equalities that undo SHA-256's big-endian byte order.

use dsig_realcrypto::sha256::{H0, sha256};
use dsig_slab::Layout;
use dsig_slab::wiring::Wiring;
use dsig_slab::word_ops::{WordAndZkCo, WordSystem, WordSystemComposer};

use crate::key_schedule::{Tls13KeyBinding, hkdf_label_message};

/// Words of `sha256_compress.wprog` holding the input chaining value `a..h`
/// (`PanZk.ZkTls.HkdfSha256Emit.sha256Compress_input_words`).
const COMPRESS_CV_WORDS: [usize; 8] = [211, 210, 209, 208, 279, 278, 277, 276];
/// First of the eight output chaining words; the sixteen block words are words `0..16`
/// (`sha256Compress_io_words`).
const COMPRESS_OUT_WORD: usize = 920;
pub(crate) const COMPRESS_WORDS: usize = 936;
pub(crate) const COMPRESS_ROWS: usize = 912;

/// Where the key schedule lives in a record's word system.
pub(crate) struct ScheduleLayout {
    /// The hidden handshake secret, one big-endian 32-bit word per trace word.
    handshake_secret: [usize; 8],
    /// `(word, value, bits)`: the low `bits` bits of `word` are public and equal `value`.
    fixes: Vec<(usize, u64, usize)>,
    key_out: [usize; 8],
    iv_out: [usize; 8],
    /// `write_iv[4..12]` as one little-endian word, the layout of the ChaCha20 nonce word.
    iv_tail: usize,
    /// Words the prover does not compute by hand: the row solver fills them.
    pub(crate) unknown: Vec<usize>,
}

struct Builder<'a> {
    comp: &'a mut WordSystemComposer,
    compress: &'a WordSystem,
    xor3: &'a WordSystem,
    fixes: Vec<(usize, u64, usize)>,
    unknown: Vec<usize>,
    sha_iv: [usize; 8],
    ipad: usize,
    opad: usize,
    pad_bit: usize,
    zero: usize,
    digest_block_bits: usize,
}

/// The chaining values after an `HMAC` key's `ipad` and `opad` blocks.
struct HmacKey {
    inner: [usize; 8],
    outer: [usize; 8],
}

impl Builder<'_> {
    /// A fresh word whose 64 bits are public.
    fn public_word(&mut self, value: u64) -> usize {
        let word = self.comp.alloc_word();
        self.fixes.push((word, value, 64));
        word
    }

    fn solved_word(&mut self) -> usize {
        let word = self.comp.alloc_word();
        self.unknown.push(word);
        word
    }

    fn compress(&mut self, chaining: [usize; 8], block: [usize; 16]) -> [usize; 8] {
        let mut map = [usize::MAX; COMPRESS_WORDS];
        for (slot, word) in COMPRESS_CV_WORDS.iter().zip(chaining) {
            map[*slot] = word;
        }
        map[..16].copy_from_slice(&block);
        for slot in map.iter_mut().filter(|slot| **slot == usize::MAX) {
            *slot = self.comp.alloc_word();
            self.unknown.push(*slot);
        }
        self.comp.embed(self.compress, &map).expect("embed sha256_compress");
        map[COMPRESS_OUT_WORD..COMPRESS_OUT_WORD + 8].try_into().unwrap()
    }

    /// `first = second XOR third`.
    fn xor3(&mut self, first: usize, second: usize, third: usize) {
        self.comp.embed(self.xor3, &[first, second, third]).expect("embed xor3");
    }

    fn hmac_key(&mut self, key: [usize; 8]) -> HmacKey {
        let mut inner_block = [self.ipad; 16];
        let mut outer_block = [self.opad; 16];
        for j in 0..8 {
            inner_block[j] = self.solved_word();
            outer_block[j] = self.solved_word();
            self.xor3(inner_block[j], key[j], self.ipad);
            self.xor3(outer_block[j], key[j], self.opad);
        }
        HmacKey { inner: self.compress(self.sha_iv, inner_block), outer: self.compress(self.sha_iv, outer_block) }
    }

    /// `HMAC(key, message)` for a public message of at most 55 bytes: one padded block after the
    /// key's `ipad` block, then the digest and its padding after the `opad` block.
    fn hmac(&mut self, key: &HmacKey, message: &[u8]) -> [usize; 8] {
        assert!(message.len() <= 55, "the message and its padding fit one SHA-256 block");
        let mut block = [0u8; 64];
        block[..message.len()].copy_from_slice(message);
        block[message.len()] = 0x80;
        block[56..].copy_from_slice(&((64 + message.len() as u64) * 8).to_be_bytes());
        let words: [usize; 16] =
            core::array::from_fn(|j| self.public_word(u32::from_be_bytes(block[4 * j..4 * j + 4].try_into().unwrap()) as u64));
        let digest = self.compress(key.inner, words);
        let mut outer = [self.zero; 16];
        outer[..8].copy_from_slice(&digest);
        outer[8] = self.pad_bit;
        outer[15] = self.digest_block_bits;
        self.compress(key.outer, outer)
    }
}

/// Embed the key schedule for `binding`, deriving the ChaCha20 key words `key`, the nonce words
/// `nonce_w` and each encryption block's counter word.
pub(crate) fn embed_key_schedule(
    comp: &mut WordSystemComposer,
    compress: &WordSystem,
    xor3: &WordSystem,
    binding: &Tls13KeyBinding,
    nonce_w: &[usize; 2],
    block_counters: &[usize],
) -> ScheduleLayout {
    let handshake_secret = comp.alloc_words::<8>();
    let mut b = Builder {
        comp,
        compress,
        xor3,
        fixes: Vec::new(),
        unknown: Vec::new(),
        sha_iv: [0; 8],
        ipad: 0,
        opad: 0,
        pad_bit: 0,
        zero: 0,
        digest_block_bits: 0,
    };
    b.sha_iv = core::array::from_fn(|i| b.public_word(H0[i] as u64));
    b.ipad = b.public_word(0x3636_3636);
    b.opad = b.public_word(0x5c5c_5c5c);
    b.pad_bit = b.public_word(0x8000_0000);
    b.zero = b.public_word(0);
    b.digest_block_bits = b.public_word((64 + 32) * 8);

    let handshake_key = b.hmac_key(handshake_secret);
    let shts = b.hmac(&handshake_key, &hkdf_label_message(32, b"s hs traffic", &binding.hello_hash));
    for (i, &word) in shts.iter().enumerate() {
        let opened = u32::from_be_bytes(binding.server_handshake_traffic_secret[4 * i..4 * i + 4].try_into().unwrap());
        b.fixes.push((word, opened as u64, 32));
    }
    let derived = b.hmac(&handshake_key, &hkdf_label_message(32, b"derived", &sha256(b"")));
    let derived_key = b.hmac_key(derived);
    let master_secret = b.hmac(&derived_key, &[0u8; 32]);
    let master_key = b.hmac_key(master_secret);
    let traffic_secret =
        b.hmac(&master_key, &hkdf_label_message(32, binding.direction.application_label(), &binding.handshake_hash));
    let traffic_key = b.hmac_key(traffic_secret);
    let key_out = b.hmac(&traffic_key, &hkdf_label_message(32, b"key", b""));
    let iv_out = b.hmac(&traffic_key, &hkdf_label_message(12, b"iv", b""));

    // nonce = write_iv XOR (0^4 || be64(seq)). The first nonce word is `(0, iv[0..4])`: its low
    // lane is the block counter of the one-time-key block, zero. The second is `iv[4..12]`, as a
    // little-endian word, XOR the sequence number in that byte order.
    b.fixes.push((nonce_w[0], 0, 32));
    let iv_tail = b.comp.alloc_word();
    let seq = b.public_word(binding.record_seq.swap_bytes());
    b.xor3(nonce_w[1], iv_tail, seq);
    for (index, &counter_word) in block_counters.iter().enumerate() {
        let counter = b.public_word(index as u64 + 1);
        b.xor3(counter_word, nonce_w[0], counter);
    }
    ScheduleLayout { handshake_secret, fixes: b.fixes, key_out, iv_out, iv_tail, unknown: b.unknown }
}

/// Pin the schedule's public words and carry the derived key and IV, byte by byte, into the
/// ChaCha20 words: byte `B` of a SHA-256 output is bits `24 - 8 (B mod 4) ..` of word `B / 4`,
/// and byte `m` of a ChaCha20 word is its bits `8 m ..`.
pub(crate) fn wire_key_schedule(
    w: &mut Wiring,
    spine_layout: &Layout,
    word_co: &WordAndZkCo<'_>,
    schedule: &ScheduleLayout,
    key: &[usize; 4],
    nonce_w: &[usize; 2],
) {
    let pos = |word: usize, bit: usize| word_co.bit_position(spine_layout, word, bit);
    let sha_byte = |out: &[usize; 8], byte: usize| pos(out[byte / 4], 24 - 8 * (byte % 4));
    for &(word, value, bits) in &schedule.fixes {
        w.fix_word(pos(word, 0), value, bits);
    }
    for byte in 0..32 {
        w.equal_run(pos(key[byte / 8], 8 * (byte % 8)), sha_byte(&schedule.key_out, byte), 8);
    }
    for byte in 0..4 {
        w.equal_run(pos(nonce_w[0], 32 + 8 * byte), sha_byte(&schedule.iv_out, byte), 8);
    }
    for byte in 4..12 {
        w.equal_run(pos(schedule.iv_tail, 8 * (byte - 4)), sha_byte(&schedule.iv_out, byte), 8);
    }
}

/// Write the schedule's inputs into the witness: the handshake secret, the public words and the
/// IV's tail. Every other schedule word is left to the row solver.
pub(crate) fn fill_key_schedule(words: &mut [u64], schedule: &ScheduleLayout, handshake_secret: &[u8; 32], write_iv: &[u8; 12]) {
    for (i, &word) in schedule.handshake_secret.iter().enumerate() {
        words[word] = u32::from_be_bytes(handshake_secret[4 * i..4 * i + 4].try_into().unwrap()) as u64;
    }
    for &(word, value, bits) in &schedule.fixes {
        if bits == 64 {
            words[word] = value;
        }
    }
    words[schedule.iv_tail] = u64::from_le_bytes(write_iv[4..12].try_into().unwrap());
}

/// Whether the solved schedule outputs are the key and IV the prover derived natively.
pub(crate) fn schedule_outputs_match(words: &[u64], schedule: &ScheduleLayout, key: &[u8; 32], write_iv: &[u8; 12]) -> bool {
    let out_bytes = |out: &[usize; 8]| -> Vec<u8> { out.iter().flat_map(|&word| (words[word] as u32).to_be_bytes()).collect() };
    out_bytes(&schedule.key_out) == key && out_bytes(&schedule.iv_out)[..12] == write_iv[..]
}
