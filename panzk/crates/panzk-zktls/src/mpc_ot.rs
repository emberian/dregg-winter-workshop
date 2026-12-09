//! Oblivious transfer for the dealerless handshake ([`crate::distributed_handshake`]): the source
//! of every Beaver triple, so that no dealer exists anywhere in the protocol.
//!
//! Three layers, each a two-party protocol between an ordered pair of notary seats:
//!
//! 1. **Base OT** from `ML-KEM-768` (Masny-Rindal "endemic" OT from a key encapsulation
//!    mechanism): 128 one-of-two transfers of 128-bit seeds. The receiver sends two elements of
//!    the key space, of which it knows a decapsulation key for exactly one; the sender
//!    encapsulates to both. Run once per pair of a committee; the seeds are reused by every later
//!    extension under a fresh batch number. No elliptic curve is involved.
//! 2. **OT extension** (Ishai-Kilian-Nissim-Petrank): the seeds are stretched with `ChaCha20` into
//!    any number of correlated rows `t_k = q_k XOR r_k * delta`, where the extension sender holds
//!    `q_k` and `delta` and the receiver holds `t_k` and its choice bit `r_k`.
//! 3. **Correlated OT** on those rows, hashing a row to a pad: over `GF(2)` it yields XOR shares of
//!    `r_k AND c_k` for a sender bit `c_k`; over `GF(2^255 - 19)`, 256 of them yield additive
//!    shares of a product (Gilboa).
//!
//! [`CommitteeOt::generate_triples`] runs layers 2 and 3 between every pair of seats and sums the
//! cross terms into `n`-party triples: seat `i` holds `(a_i, b_i, c_i)` with
//! `XOR c_i = (XOR a_i) AND (XOR b_i)`, and the same additively over the field.
//!
//! Security. Every layer is secure against a passive (honest-but-curious) adversary: one that
//! follows the protocol learns nothing about the other seat's triple shares beyond its own, under
//! module-LWE with `SHA-256` as a random oracle (base OT: an `ML-KEM` key is pseudorandom in the
//! key space, and its encapsulations hide their secrets), `ChaCha20` as a pseudorandom generator
//! (extension), and the `ChaCha20` block function keyed by the row as a correlation-robust hash
//! (the pads). All three hold against a quantum adversary recording the transcripts, at 128-bit
//! row width. None of it is secure against a seat that deviates: there is no consistency check
//! on the extension matrix and the triples carry no MACs. That bound is inherited by the whole
//! handshake and stated there.

use core::ops::Range;

use dsig_field::rng::XofRng;
use dsig_realcrypto::mlkem::{offset_encapsulation_key, uniform_encapsulation_key};
use dsig_realcrypto::mlkem768::{self, MlKem768DecapsKey};
use dsig_realcrypto::sha256::sha256;

use crate::ZkTlsError;
use crate::fe25519::Fe;

/// The computational security parameter: the number of base OTs and the width of an extension row.
pub const KAPPA: usize = 128;

/// A base-OT seed.
pub type Seed = [u8; 16];

fn handshake<T>(why: impl Into<String>) -> Result<T, ZkTlsError> {
    Err(ZkTlsError::Handshake(why.into()))
}

// ---------------------------------------------------------------------------------------------
// ChaCha20, eight blocks at a time.
// ---------------------------------------------------------------------------------------------

const LANES: usize = 8;
type Lanes = [u32; LANES];
const SIGMA: [u32; 4] = [0x6170_7865, 0x3320_646E, 0x7962_2D32, 0x6B20_6574];
/// The last eight key bytes of the extension's `ChaCha20` stream: `"IKNP-prg"`.
const PRG_KEY_TAIL: [u32; 2] = [0x504E_4B49, 0x6772_702D];
/// The nonce word that separates row pads from everything else keyed alike.
const PAD_DOMAIN: u32 = 0x5041_4421;

#[inline(always)]
fn add(a: Lanes, b: Lanes) -> Lanes {
    core::array::from_fn(|l| a[l].wrapping_add(b[l]))
}

#[inline(always)]
fn xor_rotate(a: Lanes, b: Lanes, by: u32) -> Lanes {
    core::array::from_fn(|l| (a[l] ^ b[l]).rotate_left(by))
}

macro_rules! quarter_round {
    ($a:ident, $b:ident, $c:ident, $d:ident) => {
        $a = add($a, $b);
        $d = xor_rotate($d, $a, 16);
        $c = add($c, $d);
        $b = xor_rotate($b, $c, 12);
        $a = add($a, $b);
        $d = xor_rotate($d, $a, 8);
        $c = add($c, $d);
        $b = xor_rotate($b, $c, 7);
    };
}

/// The `ChaCha20` block function (RFC 8439 §2.3) on eight independent states, word by word. The
/// state words are locals so that each lane-wise operation compiles to vector instructions.
fn chacha20_blocks(input: &[Lanes; 16]) -> [Lanes; 16] {
    let [mut x0, mut x1, mut x2, mut x3, mut x4, mut x5, mut x6, mut x7, mut x8, mut x9, mut x10, mut x11, mut x12, mut x13, mut x14, mut x15] =
        *input;
    for _ in 0..10 {
        quarter_round!(x0, x4, x8, x12);
        quarter_round!(x1, x5, x9, x13);
        quarter_round!(x2, x6, x10, x14);
        quarter_round!(x3, x7, x11, x15);
        quarter_round!(x0, x5, x10, x15);
        quarter_round!(x1, x6, x11, x12);
        quarter_round!(x2, x7, x8, x13);
        quarter_round!(x3, x4, x9, x14);
    }
    let out = [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15];
    core::array::from_fn(|i| add(out[i], input[i]))
}

fn seed_words(seed: &Seed) -> [u32; 4] {
    core::array::from_fn(|i| u32::from_le_bytes(seed[4 * i..4 * i + 4].try_into().unwrap()))
}

/// The `ChaCha20` keystream under the key `seed || le64(batch) || "IKNP-prg"` and the zero nonce,
/// from block zero, as little-endian 64-bit words.
fn prg(seed: &Seed, batch: u64, out: &mut [u64]) {
    let mut state = [[0u32; LANES]; 16];
    let key = seed_words(seed);
    for l in 0..LANES {
        for i in 0..4 {
            state[i][l] = SIGMA[i];
            state[4 + i][l] = key[i];
        }
        state[8][l] = batch as u32;
        state[9][l] = (batch >> 32) as u32;
        state[10][l] = PRG_KEY_TAIL[0];
        state[11][l] = PRG_KEY_TAIL[1];
    }
    for (chunk_index, chunk) in out.chunks_mut(8 * LANES).enumerate() {
        for l in 0..LANES {
            state[12][l] = (chunk_index * LANES + l) as u32;
        }
        let stream = chacha20_blocks(&state);
        for (i, o) in chunk.iter_mut().enumerate() {
            let (lane, word) = (i / 8, i % 8);
            *o = stream[2 * word][lane] as u64 | (stream[2 * word + 1][lane] as u64) << 32;
        }
    }
}

/// What makes the pads of one extension batch of one pair of seats distinct from every other's.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct PadTweak {
    pair_tag: u64,
    batch: u64,
}

/// The pads of eight rows `rows[i] XOR offset` at indices `first_index..first_index + 8`: the
/// `ChaCha20` block keyed by `row || pair_tag || batch` at counter and nonce `(index, PAD_DOMAIN)`.
/// Keyed by the row, the block function stands in for a correlation-robust hash.
fn row_pads(rows: &[u128], offset: u128, tweak: PadTweak, first_index: u64) -> [Lanes; 16] {
    let mut state = [[0u32; LANES]; 16];
    for l in 0..LANES {
        let row = rows[l] ^ offset;
        let index = first_index + l as u64;
        for i in 0..4 {
            state[i][l] = SIGMA[i];
            state[4 + i][l] = (row >> (32 * i)) as u32;
        }
        state[8][l] = tweak.pair_tag as u32;
        state[9][l] = (tweak.pair_tag >> 32) as u32;
        state[10][l] = tweak.batch as u32;
        state[11][l] = (tweak.batch >> 32) as u32;
        state[12][l] = index as u32;
        state[13][l] = (index >> 32) as u32;
        state[14][l] = PAD_DOMAIN;
    }
    chacha20_blocks(&state)
}

/// One pad bit per row, packed: bit `k` of the result is the pad of `rows[k] XOR offset`.
fn pad_bits(rows: &[u128], offset: u128, tweak: PadTweak, first_index: u64) -> Vec<u64> {
    debug_assert_eq!(rows.len() % 64, 0);
    rows.chunks(64)
        .enumerate()
        .map(|(w, chunk)| {
            let mut word = 0u64;
            for (j, eight) in chunk.chunks(LANES).enumerate() {
                let pads = row_pads(eight, offset, tweak, first_index + (64 * w + LANES * j) as u64);
                for l in 0..LANES {
                    word |= ((pads[0][l] & 1) as u64) << (LANES * j + l);
                }
            }
            word
        })
        .collect()
}

/// One field pad per row, for `rows.len()` a multiple of eight.
fn pad_fields(rows: &[u128], offset: u128, tweak: PadTweak, first_index: u64) -> Vec<Fe> {
    debug_assert_eq!(rows.len() % LANES, 0);
    let mut out = Vec::with_capacity(rows.len());
    for (j, eight) in rows.chunks(LANES).enumerate() {
        let pads = row_pads(eight, offset, tweak, first_index + (LANES * j) as u64);
        for l in 0..LANES {
            let limb = |i: usize| (0..4).fold(0u128, |acc, w| acc | (pads[4 * i + w][l] as u128) << (32 * w));
            out.push(Fe::from_wide([limb(0), limb(1), limb(2)]));
        }
    }
    out
}

/// A uniform element of `GF(2^255 - 19)` (within `2^-128`).
pub(crate) fn random_field(rng: &mut XofRng) -> Fe {
    let mut bytes = [0u8; 48];
    rng.fill(&mut bytes);
    Fe::from_wide(core::array::from_fn(|i| u128::from_le_bytes(bytes[16 * i..16 * i + 16].try_into().unwrap())))
}

fn random_32(rng: &mut XofRng) -> [u8; 32] {
    let mut bytes = [0u8; 32];
    rng.fill(&mut bytes);
    bytes
}

// ---------------------------------------------------------------------------------------------
// Base OT.
// ---------------------------------------------------------------------------------------------

/// The rank of the base OT's `ML-KEM-768`.
const KEM_RANK: usize = 3;

/// The seed of the key-space offset that hides which of the receiver's two elements is a key:
/// a hash of the other element, the transfer and which element it is for.
fn offset_seed(tag: &[u8], index: usize, which: u8, other: &[u8]) -> [u8; 32] {
    let mut m = Vec::with_capacity(48 + tag.len() + other.len());
    m.extend_from_slice(b"PZKTLS/DH/v2/base-ot/offset");
    m.extend_from_slice(&(tag.len() as u16).to_le_bytes());
    m.extend_from_slice(tag);
    m.extend_from_slice(&(index as u16).to_le_bytes());
    m.push(which);
    m.extend_from_slice(other);
    sha256(&m)
}

fn base_ot_seed(tag: &[u8], index: usize, which: u8, shared_secret: &[u8; 32]) -> Seed {
    let mut m = Vec::with_capacity(80 + tag.len());
    m.extend_from_slice(b"PZKTLS/DH/v2/base-ot/seed");
    m.extend_from_slice(&(tag.len() as u16).to_le_bytes());
    m.extend_from_slice(tag);
    m.extend_from_slice(&(index as u16).to_le_bytes());
    m.push(which);
    m.extend_from_slice(shared_secret);
    sha256(&m)[..16].try_into().unwrap()
}

/// The receiver's message of one base OT: two elements `r_0, r_1` of the `ML-KEM-768` key space.
pub struct BaseOtOffer {
    elements: [Vec<u8>; 2],
}

/// The sender's reply to one base OT: an encapsulation to each of the two keys.
pub struct BaseOtReply {
    ciphertexts: [Vec<u8>; 2],
}

/// The receiver of [`KAPPA`] base OTs, between its offer and the sender's reply.
pub struct BaseOtReceiver {
    choices: u128,
    keys: Vec<MlKem768DecapsKey>,
}

fn ek_array(ek: &[u8]) -> Result<&[u8; mlkem768::EK_BYTES], ZkTlsError> {
    match ek.try_into() {
        Ok(ek) => Ok(ek),
        Err(_) => handshake("a base-OT key is not an ML-KEM-768 encapsulation key"),
    }
}

impl BaseOtReceiver {
    /// Offer [`KAPPA`] transfers with choice bits `choices`. For transfer `k` with choice `c` the
    /// receiver makes a key pair, draws `r_{1-c}` uniformly from the key space, and sets
    /// `r_c = ek - H_c(r_{1-c})`. The sender will use `r_b + H_b(r_{1-b})` as key `b`: key `c` is
    /// the receiver's, and key `1 - c` is `r_{1-c}` shifted by a hash of `r_c`, which was fixed
    /// only after `r_{1-c}` was: a uniform key nobody can decapsulate for.
    pub fn offer(tag: &[u8], choices: u128, rng: &mut XofRng) -> Result<(Self, Vec<BaseOtOffer>), ZkTlsError> {
        let mut keys = Vec::with_capacity(KAPPA);
        let mut offers = Vec::with_capacity(KAPPA);
        for k in 0..KAPPA {
            let c = ((choices >> k) & 1) as usize;
            let key = MlKem768DecapsKey::keygen_from_seed(&random_32(rng), &random_32(rng));
            let ek = key.encapsulation_key();
            let rho: [u8; 32] = ek[mlkem768::EK_BYTES - 32..].try_into().unwrap();
            let other = uniform_encapsulation_key::<KEM_RANK>(&rho, &random_32(rng));
            let Ok(chosen) = offset_encapsulation_key::<KEM_RANK>(ek, &offset_seed(tag, k, c as u8, &other), true) else {
                return handshake("an ML-KEM key did not encode");
            };
            let mut elements = [chosen, other];
            if c == 1 {
                elements.swap(0, 1);
            }
            offers.push(BaseOtOffer { elements });
            keys.push(key);
        }
        Ok((Self { choices, keys }, offers))
    }

    /// The chosen seeds: the decapsulation of ciphertext `c` of every reply.
    pub fn finish(&self, tag: &[u8], replies: &[BaseOtReply]) -> Result<Vec<Seed>, ZkTlsError> {
        if replies.len() != KAPPA {
            return handshake("a base-OT reply is not one pair of ciphertexts per transfer");
        }
        replies
            .iter()
            .zip(&self.keys)
            .enumerate()
            .map(|(k, (reply, key))| {
                let c = ((self.choices >> k) & 1) as usize;
                let Ok(ct) = <&[u8; mlkem768::CT_BYTES]>::try_from(reply.ciphertexts[c].as_slice()) else {
                    return handshake("a base-OT ciphertext is not an ML-KEM-768 ciphertext");
                };
                match key.decapsulate(ct) {
                    Ok(secret) => Ok(base_ot_seed(tag, k, c as u8, &secret)),
                    Err(_) => handshake("a base-OT ciphertext did not decapsulate"),
                }
            })
            .collect()
    }
}

/// The sender's side of [`KAPPA`] base OTs: its reply and both seeds of every transfer.
pub fn base_ot_send(tag: &[u8], offers: &[BaseOtOffer], rng: &mut XofRng) -> Result<(Vec<BaseOtReply>, Vec<(Seed, Seed)>), ZkTlsError> {
    if offers.len() != KAPPA {
        return handshake("a base-OT offer is not one pair of keys per transfer");
    }
    let mut replies = Vec::with_capacity(KAPPA);
    let mut seeds = Vec::with_capacity(KAPPA);
    for (k, offer) in offers.iter().enumerate() {
        let mut ciphertexts = [Vec::new(), Vec::new()];
        let mut pair = [[0u8; 16]; 2];
        for b in 0..2 {
            let (own, other) = (&offer.elements[b], &offer.elements[1 - b]);
            if own.len() != mlkem768::EK_BYTES || other.len() != mlkem768::EK_BYTES || own[own.len() - 32..] != other[other.len() - 32..] {
                return handshake("a base-OT offer is not two ML-KEM-768 keys over one matrix");
            }
            let Ok(ek) = offset_encapsulation_key::<KEM_RANK>(own, &offset_seed(tag, k, b as u8, other), false) else {
                return handshake("a base-OT offer holds a coefficient outside the field");
            };
            let Ok((ct, secret)) = mlkem768::encapsulate_deterministic(ek_array(&ek)?, &random_32(rng)) else {
                return handshake("a base-OT key did not encapsulate");
            };
            ciphertexts[b] = ct.to_vec();
            pair[b] = base_ot_seed(tag, k, b as u8, &secret);
        }
        replies.push(BaseOtReply { ciphertexts });
        seeds.push((pair[0], pair[1]));
    }
    Ok((replies, seeds))
}

/// Bytes of one direction-pair of [`KAPPA`] base OTs on the wire.
const BASE_OT_BYTES: usize = KAPPA * 2 * (mlkem768::EK_BYTES + mlkem768::CT_BYTES);

// ---------------------------------------------------------------------------------------------
// OT extension.
// ---------------------------------------------------------------------------------------------

/// The transpose of a 64 by 64 bit matrix: bit `l` of `a[k]` becomes bit `k` of `a[l]`.
fn transpose64(a: &mut [u64; 64]) {
    let mut j = 32;
    let mut mask = 0x0000_0000_FFFF_FFFFu64;
    while j != 0 {
        let mut k = 0;
        while k < 64 {
            let t = ((a[k] >> j) ^ a[k + j]) & mask;
            a[k + j] ^= t;
            a[k] ^= t << j;
            k = (k + j + 1) & !j;
        }
        j >>= 1;
        mask ^= mask << j;
    }
}

/// The rows of a matrix of [`KAPPA`] columns of `words * 64` bits: bit `l` of row `k` is bit `k`
/// of column `l`.
fn rows_from_columns(columns: &[u64], words: usize) -> Vec<u128> {
    debug_assert_eq!(columns.len(), KAPPA * words);
    let mut rows = Vec::with_capacity(64 * words);
    for w in 0..words {
        let mut low: [u64; 64] = core::array::from_fn(|l| columns[l * words + w]);
        let mut high: [u64; 64] = core::array::from_fn(|l| columns[(64 + l) * words + w]);
        transpose64(&mut low);
        transpose64(&mut high);
        rows.extend((0..64).map(|k| low[k] as u128 | (high[k] as u128) << 64));
    }
    rows
}

/// The receiver's one message of an extension batch: the [`KAPPA`] masked columns.
pub struct ExtensionMessage {
    columns: Vec<u64>,
}

impl ExtensionMessage {
    pub fn byte_len(&self) -> usize {
        8 * self.columns.len()
    }
}

/// The extension sender of a pair: the base-OT receiver, holding `delta` and one seed per column.
pub struct OtExtSender {
    delta: u128,
    seeds: Vec<Seed>,
    pair_tag: u64,
    batch: u64,
}

/// The extension receiver of a pair: the base-OT sender, holding both seeds per column.
pub struct OtExtReceiver {
    seeds: Vec<(Seed, Seed)>,
    pair_tag: u64,
    batch: u64,
}

/// The sender's rows of one batch: `q_k`, with `t_k = q_k XOR r_k * delta` on the other side.
pub struct SenderRows {
    rows: Vec<u128>,
    delta: u128,
    tweak: PadTweak,
}

/// The receiver's rows of one batch, `t_k`, and its choice bits.
pub struct ReceiverRows {
    rows: Vec<u128>,
    choices: Vec<u64>,
    tweak: PadTweak,
}

impl OtExtReceiver {
    /// Extend to `64 * choices.len()` transfers with the given packed choice bits.
    pub fn extend(&mut self, choices: &[u64]) -> (ExtensionMessage, ReceiverRows) {
        let words = choices.len();
        let mut t = vec![0u64; KAPPA * words];
        let mut u = vec![0u64; KAPPA * words];
        for (l, (zero, one)) in self.seeds.iter().enumerate() {
            let (t_col, u_col) = (&mut t[l * words..(l + 1) * words], &mut u[l * words..(l + 1) * words]);
            prg(zero, self.batch, t_col);
            prg(one, self.batch, u_col);
            for ((u_word, t_word), choice) in u_col.iter_mut().zip(t_col.iter()).zip(choices) {
                *u_word ^= t_word ^ choice;
            }
        }
        let tweak = PadTweak { pair_tag: self.pair_tag, batch: self.batch };
        self.batch += 1;
        (ExtensionMessage { columns: u }, ReceiverRows { rows: rows_from_columns(&t, words), choices: choices.to_vec(), tweak })
    }
}

impl OtExtSender {
    /// The sender's half of an extension to `64 * words` transfers.
    pub fn extend(&mut self, words: usize, message: &ExtensionMessage) -> Result<SenderRows, ZkTlsError> {
        if message.columns.len() != KAPPA * words {
            return handshake("an OT extension message is not 128 columns of the agreed length");
        }
        let mut q = vec![0u64; KAPPA * words];
        for (l, seed) in self.seeds.iter().enumerate() {
            let q_col = &mut q[l * words..(l + 1) * words];
            prg(seed, self.batch, q_col);
            if (self.delta >> l) & 1 == 1 {
                for (q_word, u_word) in q_col.iter_mut().zip(&message.columns[l * words..(l + 1) * words]) {
                    *q_word ^= u_word;
                }
            }
        }
        let tweak = PadTweak { pair_tag: self.pair_tag, batch: self.batch };
        self.batch += 1;
        Ok(SenderRows { rows: rows_from_columns(&q, words), delta: self.delta, tweak })
    }
}

impl SenderRows {
    /// Correlated bit OTs on the rows of the 64-bit words `words`: for the packed sender bits
    /// `correlation`, the sender's shares `x` and the correction to send, such that
    /// `x_k XOR y_k = r_k AND correlation_k` for the receiver's `y` of [`ReceiverRows::bit_cot`].
    pub fn bit_cot(&self, words: Range<usize>, correlation: &[u64]) -> (Vec<u64>, Vec<u64>) {
        debug_assert_eq!(correlation.len(), words.len());
        let rows = &self.rows[64 * words.start..64 * words.end];
        let first = 64 * words.start as u64;
        let shares = pad_bits(rows, 0, self.tweak, first);
        let other = pad_bits(rows, self.delta, self.tweak, first);
        let correction = shares.iter().zip(&other).zip(correlation).map(|((x, o), c)| x ^ o ^ c).collect();
        (shares, correction)
    }

    /// The sender's half of a field multiplication (Gilboa) on the 256 rows from `first_row`: its
    /// additive share of `a * b` and the 256 corrections, for the receiver's `b` whose bits are
    /// the choice bits of those rows.
    pub fn field_mul(&self, first_row: usize, a: &Fe) -> (Fe, Vec<Fe>) {
        let rows = &self.rows[first_row..first_row + 256];
        let zero = pad_fields(rows, 0, self.tweak, first_row as u64);
        let one = pad_fields(rows, self.delta, self.tweak, first_row as u64);
        let mut share = Fe::ZERO;
        let mut scaled = *a;
        let mut corrections = Vec::with_capacity(256);
        for (p0, p1) in zip_eq(&zero, &one) {
            share -= *p0;
            corrections.push(*p0 + scaled - *p1);
            scaled = scaled.double();
        }
        (share, corrections)
    }
}

fn zip_eq<'a, T>(a: &'a [T], b: &'a [T]) -> impl Iterator<Item = (&'a T, &'a T)> {
    debug_assert_eq!(a.len(), b.len());
    a.iter().zip(b)
}

impl ReceiverRows {
    /// The receiver's shares of the correlated bit OTs on the words `words`.
    pub fn bit_cot(&self, words: Range<usize>, correction: &[u64]) -> Result<Vec<u64>, ZkTlsError> {
        if correction.len() != words.len() {
            return handshake("a bit-OT correction is not one bit per transfer");
        }
        let pads = pad_bits(&self.rows[64 * words.start..64 * words.end], 0, self.tweak, 64 * words.start as u64);
        Ok(pads.iter().zip(&self.choices[words]).zip(correction).map(|((p, r), d)| p ^ (r & d)).collect())
    }

    /// The receiver's additive share of the field product on the 256 rows from `first_row`.
    pub fn field_mul(&self, first_row: usize, corrections: &[Fe]) -> Result<Fe, ZkTlsError> {
        if corrections.len() != 256 {
            return handshake("a field-OT correction is not one element per bit");
        }
        let pads = pad_fields(&self.rows[first_row..first_row + 256], 0, self.tweak, first_row as u64);
        let mut share = Fe::ZERO;
        for (k, (pad, correction)) in pads.iter().zip(corrections).enumerate() {
            let row = first_row + k;
            share += *pad;
            if (self.choices[row / 64] >> (row % 64)) & 1 == 1 {
                share += *correction;
            }
        }
        Ok(share)
    }
}

// ---------------------------------------------------------------------------------------------
// A committee's pairwise OT and its triples.
// ---------------------------------------------------------------------------------------------

/// One seat's share of a Beaver triple over the `P-256` base field.
#[derive(Clone, Copy)]
pub struct FieldTriple {
    pub a: Fe,
    pub b: Fe,
    pub c: Fe,
}

/// One seat's shares of the preprocessed triples: packed bit triples and field triples.
pub struct SeatTriples {
    pub a: Vec<u64>,
    pub b: Vec<u64>,
    pub c: Vec<u64>,
    pub field: Vec<FieldTriple>,
}

/// What generating a batch of triples cost.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PreprocessingStats {
    pub bit_triples: usize,
    pub field_triples: usize,
    /// Extended OTs over all pairs of seats.
    pub extended_ots: usize,
    /// Bytes on the wire over all pairs of seats.
    pub bytes_sent: usize,
}

struct PairOt {
    sender_seat: usize,
    receiver_seat: usize,
    sender: OtExtSender,
    receiver: OtExtReceiver,
}

/// The pairwise OT state of a committee of `n` seats, held here for all of them at once: seat `i`
/// is the extension sender towards every `j > i`. Each `PairOt` endpoint is the state of one seat
/// and is only ever touched by that seat's half of a pair protocol.
pub struct CommitteeOt {
    seats: usize,
    pairs: Vec<PairOt>,
    setup_bytes: usize,
}

struct PairShares {
    sender_bits: Vec<u64>,
    receiver_bits: Vec<u64>,
    sender_field: Vec<Fe>,
    receiver_field: Vec<Fe>,
    bytes_sent: usize,
    extended_ots: usize,
}

/// The view one seat brings to a pair protocol.
struct SeatRandomness<'a> {
    a: &'a [u64],
    b: &'a [u64],
    field_a: &'a [Fe],
    field_b: &'a [Fe],
}

fn pair_cross_terms(pair: &mut PairOt, sender: SeatRandomness<'_>, receiver: SeatRandomness<'_>) -> Result<PairShares, ZkTlsError> {
    let words = sender.a.len();
    let fields = sender.field_a.len();
    // The receiver's choice bits: its b and a bit vectors, then per field triple the bits of its b
    // and of its a.
    let mut choices = Vec::with_capacity(2 * words + 8 * fields);
    choices.extend_from_slice(receiver.b);
    choices.extend_from_slice(receiver.a);
    for (fa, fb) in receiver.field_a.iter().zip(receiver.field_b) {
        choices.extend_from_slice(&fb.limbs());
        choices.extend_from_slice(&fa.limbs());
    }
    let (message, receiver_rows) = pair.receiver.extend(&choices);
    let mut bytes_sent = message.byte_len();
    let sender_rows = pair.sender.extend(choices.len(), &message)?;

    // a_i AND b_j, then b_i AND a_j.
    let (x1, d1) = sender_rows.bit_cot(0..words, sender.a);
    let y1 = receiver_rows.bit_cot(0..words, &d1)?;
    let (x2, d2) = sender_rows.bit_cot(words..2 * words, sender.b);
    let y2 = receiver_rows.bit_cot(words..2 * words, &d2)?;
    bytes_sent += 8 * (d1.len() + d2.len());

    let mut sender_field = Vec::with_capacity(fields);
    let mut receiver_field = Vec::with_capacity(fields);
    for k in 0..fields {
        let first = 64 * (2 * words + 8 * k);
        let (s1, c1) = sender_rows.field_mul(first, &sender.field_a[k]);
        let r1 = receiver_rows.field_mul(first, &c1)?;
        let (s2, c2) = sender_rows.field_mul(first + 256, &sender.field_b[k]);
        let r2 = receiver_rows.field_mul(first + 256, &c2)?;
        bytes_sent += 32 * (c1.len() + c2.len());
        sender_field.push(s1 + s2);
        receiver_field.push(r1 + r2);
    }
    Ok(PairShares {
        sender_bits: x1.iter().zip(&x2).map(|(a, b)| a ^ b).collect(),
        receiver_bits: y1.iter().zip(&y2).map(|(a, b)| a ^ b).collect(),
        sender_field,
        receiver_field,
        bytes_sent,
        extended_ots: 64 * choices.len(),
    })
}

impl CommitteeOt {
    /// Run the base OTs between every pair of `rngs.len()` seats. `session` separates this
    /// committee's seeds from any other's.
    pub fn setup(session: &[u8], rngs: &mut [XofRng]) -> Result<Self, ZkTlsError> {
        let seats = rngs.len();
        if seats < 2 {
            return handshake("a dealerless handshake needs at least two seats");
        }
        let mut pairs = Vec::new();
        let mut setup_bytes = 0;
        for i in 0..seats {
            for j in i + 1..seats {
                let mut tag = session.to_vec();
                tag.extend_from_slice(&[i as u8, j as u8]);
                let pair_tag = u64::from_le_bytes(sha256(&[b"PZKTLS/DH/v2/pair".as_slice(), &tag].concat())[..8].try_into().unwrap());
                // Seat i, the extension sender, receives the base OTs with its delta as choice bits;
                // seat j, the extension receiver, sends them and keeps both seeds.
                let mut delta_bytes = [0u8; 16];
                rngs[i].fill(&mut delta_bytes);
                let delta = u128::from_le_bytes(delta_bytes);
                let (base_receiver, offers) = BaseOtReceiver::offer(&tag, delta, &mut rngs[i])?;
                let (replies, both) = base_ot_send(&tag, &offers, &mut rngs[j])?;
                let chosen = base_receiver.finish(&tag, &replies)?;
                setup_bytes += BASE_OT_BYTES;
                pairs.push(PairOt {
                    sender_seat: i,
                    receiver_seat: j,
                    sender: OtExtSender { delta, seeds: chosen, pair_tag, batch: 0 },
                    receiver: OtExtReceiver { seeds: both, pair_tag, batch: 0 },
                });
            }
        }
        Ok(Self { seats, pairs, setup_bytes })
    }

    pub fn seats(&self) -> usize {
        self.seats
    }

    /// Bytes the base OTs put on the wire, over all pairs.
    pub fn setup_bytes(&self) -> usize {
        self.setup_bytes
    }

    /// Generate at least `bit_triples` triples over `GF(2)` and `field_triples` over the `P-256`
    /// base field, shared among all seats. Every seat draws its own `a` and `b`; the cross terms
    /// `a_i * b_j + b_i * a_j` come from correlated OTs between seats `i` and `j`, the pairs
    /// running concurrently.
    pub fn generate_triples(
        &mut self,
        bit_triples: usize,
        field_triples: usize,
        rngs: &mut [XofRng],
    ) -> Result<(Vec<SeatTriples>, PreprocessingStats), ZkTlsError> {
        if rngs.len() != self.seats {
            return handshake("triple generation needs one source of randomness per seat");
        }
        let words = bit_triples.div_ceil(64);
        let mut seats: Vec<SeatTriples> = rngs
            .iter_mut()
            .map(|rng| {
                let mut draw = |n: usize| -> Vec<u64> { (0..n).map(|_| rng.next_u64()).collect() };
                let (a, b) = (draw(words), draw(words));
                let c = a.iter().zip(&b).map(|(x, y)| x & y).collect();
                let field = (0..field_triples)
                    .map(|_| {
                        let (a, b) = (random_field(rng), random_field(rng));
                        FieldTriple { a, b, c: a * b }
                    })
                    .collect();
                SeatTriples { a, b, c, field }
            })
            .collect();
        let field_parts: Vec<(Vec<Fe>, Vec<Fe>)> =
            seats.iter().map(|s| (s.field.iter().map(|t| t.a).collect(), s.field.iter().map(|t| t.b).collect())).collect();
        let view = |seat: usize| SeatRandomness {
            a: &seats[seat].a,
            b: &seats[seat].b,
            field_a: &field_parts[seat].0,
            field_b: &field_parts[seat].1,
        };
        let results: Vec<(usize, usize, Result<PairShares, ZkTlsError>)> = std::thread::scope(|scope| {
            let handles: Vec<_> = self
                .pairs
                .iter_mut()
                .map(|pair| {
                    let (i, j) = (pair.sender_seat, pair.receiver_seat);
                    let (sender, receiver) = (view(i), view(j));
                    (i, j, scope.spawn(move || pair_cross_terms(pair, sender, receiver)))
                })
                .collect();
            handles.into_iter().map(|(i, j, h)| (i, j, h.join().expect("a pair's triple generation panicked"))).collect()
        });
        let mut stats = PreprocessingStats { bit_triples: 64 * words, field_triples, ..Default::default() };
        for (i, j, shares) in results {
            let shares = shares?;
            stats.bytes_sent += shares.bytes_sent;
            stats.extended_ots += shares.extended_ots;
            for (seat, bits, field) in
                [(i, &shares.sender_bits, &shares.sender_field), (j, &shares.receiver_bits, &shares.receiver_field)]
            {
                for (c, x) in seats[seat].c.iter_mut().zip(bits) {
                    *c ^= x;
                }
                for (triple, x) in seats[seat].field.iter_mut().zip(field) {
                    triple.c += *x;
                }
            }
        }
        Ok((seats, stats))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::aead::chacha20_xor;

    #[test]
    fn the_extension_prg_is_the_rfc8439_chacha20_keystream() {
        let seed: Seed = core::array::from_fn(|i| 0x10 + i as u8);
        let batch = 0x0102_0304_0506_0708u64;
        let mut key = [0u8; 32];
        key[..16].copy_from_slice(&seed);
        key[16..24].copy_from_slice(&batch.to_le_bytes());
        key[24..].copy_from_slice(b"IKNP-prg");
        // 23 words: a whole call of eight blocks, a second partial one.
        let mut words = vec![0u64; 87];
        prg(&seed, batch, &mut words);
        let stream = chacha20_xor(&key, 0, &[0u8; 12], &vec![0u8; 8 * words.len()]);
        let ours: Vec<u8> = words.iter().flat_map(|w| w.to_le_bytes()).collect();
        assert_eq!(ours, stream);
    }

    #[test]
    fn transpose64_is_the_bit_matrix_transpose() {
        let mut rng = XofRng::from_seed([0x71; 32]);
        let a: [u64; 64] = core::array::from_fn(|_| rng.next_u64());
        let mut t = a;
        transpose64(&mut t);
        for k in 0..64 {
            for l in 0..64 {
                assert_eq!((t[k] >> l) & 1, (a[l] >> k) & 1, "({k}, {l})");
            }
        }
    }

    #[test]
    fn base_ot_gives_the_receiver_exactly_its_chosen_seeds() {
        let (mut rs, mut rr) = (XofRng::from_seed([1; 32]), XofRng::from_seed([2; 32]));
        let choices = 0xDEAD_BEEF_0123_4567_89AB_CDEF_F00D_FACEu128;
        let (receiver, offers) = BaseOtReceiver::offer(b"t", choices, &mut rr).unwrap();
        let (replies, both) = base_ot_send(b"t", &offers, &mut rs).unwrap();
        let chosen = receiver.finish(b"t", &replies).unwrap();
        for k in 0..KAPPA {
            let (mine, other) = if (choices >> k) & 1 == 1 { (both[k].1, both[k].0) } else { (both[k].0, both[k].1) };
            assert_eq!(chosen[k], mine);
            assert_ne!(chosen[k], other);
            // The two offered elements are distinct keys over one matrix, and neither is the
            // receiver's own key in the clear.
            assert_ne!(offers[k].elements[0], offers[k].elements[1]);
            assert!(offers[k].elements.iter().all(|e| e.as_slice() != receiver.keys[k].encapsulation_key().as_slice()));
        }
        // The receiver cannot decapsulate the other ciphertext to the sender's other seed: its
        // key is for one element only.
        let c0 = (choices & 1) as usize;
        let wrong = receiver.keys[0].decapsulate(replies[0].ciphertexts[1 - c0].as_slice().try_into().unwrap()).unwrap();
        let other_seed = if c0 == 0 { both[0].1 } else { both[0].0 };
        assert_ne!(base_ot_seed(b"t", 0, (1 - c0) as u8, &wrong), other_seed);
        // Another tag is another transfer: the sender derives other keys, so nothing matches.
        let (_, other_tag) = base_ot_send(b"u", &offers, &mut rs).unwrap();
        assert!(receiver.finish(b"t", &replies).unwrap().iter().zip(&other_tag).all(|(s, (a, b))| s != a && s != b));
        // A truncated offer, a coefficient outside the field, and two matrices are refused.
        let mutate = |f: &dyn Fn(&mut BaseOtOffer)| {
            let mut bad: Vec<BaseOtOffer> = offers.iter().map(|o| BaseOtOffer { elements: o.elements.clone() }).collect();
            f(&mut bad[5]);
            base_ot_send(b"t", &bad, &mut XofRng::from_seed([3; 32])).is_err()
        };
        assert!(mutate(&|o| o.elements[0].truncate(100)));
        assert!(mutate(&|o| o.elements[1][..2].copy_from_slice(&[0xFF, 0xFF])));
        assert!(mutate(&|o| *o.elements[0].last_mut().unwrap() ^= 1));
        assert!(!mutate(&|_| {}));
    }

    #[test]
    fn triples_multiply_for_two_three_and_five_seats() {
        for n in [2usize, 3, 5] {
            let mut rngs: Vec<XofRng> = (0..n).map(|i| XofRng::from_seed([0x30 + i as u8; 32])).collect();
            let mut ot = CommitteeOt::setup(b"triples", &mut rngs).unwrap();
            // Two batches under the same base OTs: the second must be fresh.
            let mut first_c = Vec::new();
            for batch in 0..2 {
                let (seats, stats) = ot.generate_triples(200, 3, &mut rngs).unwrap();
                assert_eq!(stats.bit_triples, 256);
                assert_eq!(stats.extended_ots, n * (n - 1) / 2 * (2 * 256 + 2 * 256 * 3));
                assert_eq!(ot.setup_bytes(), n * (n - 1) / 2 * BASE_OT_BYTES);
                let fold = |f: fn(&SeatTriples) -> &Vec<u64>| -> Vec<u64> {
                    (0..4).map(|w| seats.iter().fold(0u64, |acc, s| acc ^ f(s)[w])).collect()
                };
                let (a, b, c) = (fold(|s| &s.a), fold(|s| &s.b), fold(|s| &s.c));
                for w in 0..4 {
                    assert_eq!(a[w] & b[w], c[w], "n = {n}, batch {batch}, word {w}");
                }
                // No seat's own share is the product: the cross terms are really there.
                assert!(seats.iter().all(|s| s.c != c));
                for k in 0..3 {
                    let sum = |f: fn(&FieldTriple) -> Fe| seats.iter().fold(Fe::ZERO, |acc, s| acc + f(&s.field[k]));
                    assert_eq!((sum(|t| t.a) * sum(|t| t.b)).to_bytes(), sum(|t| t.c).to_bytes(), "n = {n}, field triple {k}");
                }
                if batch == 0 {
                    first_c = c;
                } else {
                    assert_ne!(first_c, c);
                }
            }
        }
    }
}
