//! Dead drop: a content-addressed epoch board with private pickup.
//!
//! The condenser posts each result into a fixed-size slot of the current epoch's [`Board`] and hands the
//! owner a [`Receipt`] (epoch, slot, content address) over its private channel. The owner later fetches
//! that slot without telling the board's servers which slot it wants, using one of two private
//! information retrieval (PIR) schemes over the same board:
//!
//! * **Two-server XOR PIR** ([`xor_query`], [`xor_answer`], [`xor_reconstruct`]). The client sends a uniform
//!   bit-vector `q0` to one server and `q0 xor e_i` to the other; each returns the XOR of the selected
//!   slots, and the XOR of the two answers is slot `i`. Each server's query is *exactly uniform*, so it
//!   learns 0 bits about `i`, information-theoretically, **provided the two servers do not collude**.
//!   Cost: `n_slots / 8` bytes up, `slot_bytes` back, per server.
//! * **Single-server LWE PIR** ([`LwePirServer`], [`LwePirClient`]), in the SimplePIR style over the
//!   power-of-two modulus `q = 2^32` (native `u32` wrapping arithmetic) with plaintext modulus `p = 2^8`
//!   (one board byte per matrix entry). The board is the `slot_bytes x n_slots` byte matrix `D`, one slot
//!   per column. A public matrix `A` (`n_slots x lwe_dim`) is expanded from a public seed. For each epoch the
//!   server publishes the hint `H = D A` (`slot_bytes x lwe_dim`). To fetch slot `c` the client sends
//!   `qu = A s + e + Delta u_c` with `Delta = q / p = 2^24`, a fresh secret `s` and small noise `e`
//!   (centered binomial, standard deviation about 6.3). The server returns `ans = D qu`, and the client
//!   computes `ans - H s = D e + Delta D[:, c]` and rounds each entry to the nearest multiple of `Delta`.
//!   Correctness needs `|D e| < Delta / 2`; with `n_slots <= 2^20` that is more than 8 standard
//!   deviations for any byte contents, and the parameters are checked on construction. Each coordinate
//!   of `qu` is individually uniform; its joint distribution is indistinguishable from uniform under
//!   the decisional LWE assumption with the parameters `lwe_dim = 1024`, `q = 2^32`, noise s.d. 6.3,
//!   which are the published SimplePIR setting (this module did not re-run a lattice estimator). Under that
//!   assumption a single server learns 0 bits about `c`. Cost: `4 * n_slots` bytes up, `4 * slot_bytes`
//!   back, and a per-epoch hint of `4 * slot_bytes * lwe_dim` bytes.
//!
//! Neither scheme authenticates the servers: a lying server can corrupt the answer but cannot make a
//! corrupted slot pass [`open_slot`], which recomputes the content address from the retrieved bytes and
//! compares it with the address in the receipt.
//!
//! Randomness comes from an [`Xof`] supplied by the caller; [`os_rng`] seeds one from the operating system.

use crate::program::{IMat, Op, Outsourcer, ProgramError, TensorProgram, WeightRef, ONE};
use dragons_breath_core::field::Xof;
use sha2::{Digest, Sha256};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DeadDropError {
    BadParams(&'static str),
    PayloadTooLarge { have: usize, max: usize },
    BoardFull,
    IndexOutOfRange { index: usize, n_slots: usize },
    QueryLength { have: usize, want: usize },
    /// The retrieved slot does not hash to the address in the receipt.
    Integrity,
    Program(ProgramError),
}

impl From<ProgramError> for DeadDropError {
    fn from(e: ProgramError) -> Self {
        DeadDropError::Program(e)
    }
}
impl std::fmt::Display for DeadDropError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for DeadDropError {}

/// An [`Xof`] keyed from the operating system's entropy source (not available on wasm32).
#[cfg(not(target_arch = "wasm32"))]
pub fn os_rng() -> Xof {
    let mut seed = [0u8; 32];
    getrandom::getrandom(&mut seed).expect("operating system entropy source");
    Xof::new(&[b"DRAGONSBREATH/DEADDROP/OSRNG/v1", &seed])
}

// ---------------------------------------------------------------------------------------------
// The board
// ---------------------------------------------------------------------------------------------

/// Slot header: 32-byte content address, then the payload length as `u32` little endian.
pub const SLOT_HEADER: usize = 36;

/// Content address of `payload` posted in `epoch`: `SHA-256` over a domain tag, the epoch, the length
/// and the payload.
pub fn content_address(epoch: u64, payload: &[u8]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(b"DRAGONSBREATH/DEADDROP/ADDR/v1");
    h.update(epoch.to_le_bytes());
    h.update((payload.len() as u64).to_le_bytes());
    h.update(payload);
    h.finalize().into()
}

/// What the poster hands to the result's owner.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Receipt {
    pub epoch: u64,
    pub slot: usize,
    pub address: [u8; 32],
}

impl Receipt {
    pub const BYTES: usize = 48;
    /// `epoch || slot` as `u64` little endian, then the content address.
    pub fn to_bytes(&self) -> [u8; Self::BYTES] {
        let mut b = [0u8; Self::BYTES];
        b[..8].copy_from_slice(&self.epoch.to_le_bytes());
        b[8..16].copy_from_slice(&(self.slot as u64).to_le_bytes());
        b[16..].copy_from_slice(&self.address);
        b
    }
    pub fn from_bytes(b: &[u8]) -> Option<Receipt> {
        if b.len() != Self::BYTES {
            return None;
        }
        Some(Receipt {
            epoch: u64::from_le_bytes(b[..8].try_into().ok()?),
            slot: usize::try_from(u64::from_le_bytes(b[8..16].try_into().ok()?)).ok()?,
            address: b[16..].try_into().ok()?,
        })
    }
}

/// One epoch's board: `n_slots` slots of `slot_bytes` bytes, filled in order. Unfilled slots are zero.
#[derive(Clone, Debug)]
pub struct Board {
    epoch: u64,
    n_slots: usize,
    slot_bytes: usize,
    data: Vec<u8>,
    filled: usize,
}

impl Board {
    pub fn new(epoch: u64, n_slots: usize, slot_bytes: usize) -> Result<Board, DeadDropError> {
        if n_slots == 0 || slot_bytes <= SLOT_HEADER {
            return Err(DeadDropError::BadParams("board needs at least one slot larger than the header"));
        }
        Ok(Board { epoch, n_slots, slot_bytes, data: vec![0; n_slots * slot_bytes], filled: 0 })
    }
    pub fn epoch(&self) -> u64 {
        self.epoch
    }
    pub fn n_slots(&self) -> usize {
        self.n_slots
    }
    pub fn slot_bytes(&self) -> usize {
        self.slot_bytes
    }
    pub fn filled(&self) -> usize {
        self.filled
    }
    pub fn max_payload(&self) -> usize {
        self.slot_bytes - SLOT_HEADER
    }
    pub fn slot(&self, i: usize) -> &[u8] {
        &self.data[i * self.slot_bytes..(i + 1) * self.slot_bytes]
    }
    /// Publish `payload` into the next free slot.
    pub fn post(&mut self, payload: &[u8]) -> Result<Receipt, DeadDropError> {
        if payload.len() > self.max_payload() {
            return Err(DeadDropError::PayloadTooLarge { have: payload.len(), max: self.max_payload() });
        }
        if self.filled == self.n_slots {
            return Err(DeadDropError::BoardFull);
        }
        let slot = self.filled;
        let address = content_address(self.epoch, payload);
        let s = &mut self.data[slot * self.slot_bytes..(slot + 1) * self.slot_bytes];
        s[..32].copy_from_slice(&address);
        s[32..36].copy_from_slice(&(payload.len() as u32).to_le_bytes());
        s[SLOT_HEADER..SLOT_HEADER + payload.len()].copy_from_slice(payload);
        self.filled += 1;
        Ok(Receipt { epoch: self.epoch, slot, address })
    }
    /// Digest of the whole board, for servers that want to confirm they hold the same replica.
    pub fn digest(&self) -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(b"DRAGONSBREATH/DEADDROP/BOARD/v1");
        h.update(self.epoch.to_le_bytes());
        h.update((self.n_slots as u64).to_le_bytes());
        h.update((self.slot_bytes as u64).to_le_bytes());
        h.update(&self.data);
        h.finalize().into()
    }
}

/// Check a retrieved raw slot against the receipt and return its payload.
pub fn open_slot(raw: &[u8], receipt: &Receipt) -> Result<Vec<u8>, DeadDropError> {
    if raw.len() <= SLOT_HEADER || raw[..32] != receipt.address {
        return Err(DeadDropError::Integrity);
    }
    let len = u32::from_le_bytes(raw[32..36].try_into().unwrap()) as usize;
    let payload = raw.get(SLOT_HEADER..SLOT_HEADER + len).ok_or(DeadDropError::Integrity)?;
    if content_address(receipt.epoch, payload) != receipt.address {
        return Err(DeadDropError::Integrity);
    }
    Ok(payload.to_vec())
}

// ---------------------------------------------------------------------------------------------
// Two-server XOR PIR
// ---------------------------------------------------------------------------------------------

/// A bit-vector selecting slots, `ceil(n_slots / 8)` bytes, bit `i` of byte `i / 8` at `1 << (i % 8)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct XorQuery(pub Vec<u8>);

/// The two queries for slot `index` of an `n_slots` board. Each is uniform on its own.
pub fn xor_query(n_slots: usize, index: usize, rng: &mut Xof) -> Result<[XorQuery; 2], DeadDropError> {
    if index >= n_slots {
        return Err(DeadDropError::IndexOutOfRange { index, n_slots });
    }
    let mut q0 = vec![0u8; n_slots.div_ceil(8)];
    rng.bytes(&mut q0);
    let mut q1 = q0.clone();
    q1[index / 8] ^= 1 << (index % 8);
    Ok([XorQuery(q0), XorQuery(q1)])
}

/// A server's answer: the XOR of the slots selected by `q`. Bits at positions `>= n_slots` are ignored.
pub fn xor_answer(board: &Board, q: &XorQuery) -> Result<Vec<u8>, DeadDropError> {
    let want = board.n_slots.div_ceil(8);
    if q.0.len() != want {
        return Err(DeadDropError::QueryLength { have: q.0.len(), want });
    }
    let mut acc = vec![0u8; board.slot_bytes];
    for i in 0..board.n_slots {
        if q.0[i / 8] >> (i % 8) & 1 == 1 {
            for (a, b) in acc.iter_mut().zip(board.slot(i)) {
                *a ^= b;
            }
        }
    }
    Ok(acc)
}

pub fn xor_reconstruct(a0: &[u8], a1: &[u8]) -> Vec<u8> {
    a0.iter().zip(a1).map(|(x, y)| x ^ y).collect()
}

/// Fetch and verify the slot named by `receipt` from two replicas of the board.
pub fn pickup_xor(boards: [&Board; 2], receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DeadDropError> {
    let [q0, q1] = xor_query(boards[0].n_slots, receipt.slot, rng)?;
    let raw = xor_reconstruct(&xor_answer(boards[0], &q0)?, &xor_answer(boards[1], &q1)?);
    open_slot(&raw, receipt)
}

// ---------------------------------------------------------------------------------------------
// Single-server LWE PIR over Z_{2^32}
// ---------------------------------------------------------------------------------------------

/// `Delta = q / p` for `q = 2^32`, `p = 2^8`.
const DELTA: u32 = 1 << 24;
/// Standard LWE dimension.
pub const LWE_DIM: usize = 1024;
/// Binomial noise half-width: each noise term is `Bin(80, 1/2) - Bin(80, 1/2)`, variance 40.
const NOISE_ETA: usize = 80;
/// Largest board the correctness bound covers.
pub const MAX_LWE_SLOTS: usize = 1 << 20;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LweParams {
    pub n_slots: usize,
    pub slot_bytes: usize,
    pub lwe_dim: usize,
}

impl LweParams {
    /// The published SimplePIR setting: `lwe_dim = 1024`.
    pub fn standard(n_slots: usize, slot_bytes: usize) -> Result<Self, DeadDropError> {
        Self::with_dim(n_slots, slot_bytes, LWE_DIM)
    }
    /// A custom LWE dimension. Dimensions below [`LWE_DIM`] are for tests and carry no security claim.
    pub fn with_dim(n_slots: usize, slot_bytes: usize, lwe_dim: usize) -> Result<Self, DeadDropError> {
        if n_slots == 0 || n_slots > MAX_LWE_SLOTS || slot_bytes == 0 || lwe_dim == 0 {
            return Err(DeadDropError::BadParams("n_slots in 1..=2^20, slot_bytes >= 1, lwe_dim >= 1"));
        }
        Ok(LweParams { n_slots, slot_bytes, lwe_dim })
    }
    pub fn query_bytes(&self) -> usize {
        4 * self.n_slots
    }
    pub fn answer_bytes(&self) -> usize {
        4 * self.slot_bytes
    }
    pub fn hint_bytes(&self) -> usize {
        4 * self.slot_bytes * self.lwe_dim
    }
}

/// The public matrix `A`, `n_slots x lwe_dim`, expanded from a public seed.
fn expand_a(seed: &[u8; 32], p: &LweParams) -> Vec<u32> {
    let mut x = Xof::new(&[b"DRAGONSBREATH/DEADDROP/LWE-A/v1", seed]);
    let mut bytes = vec![0u8; 4 * p.n_slots * p.lwe_dim];
    x.bytes(&mut bytes);
    bytes.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect()
}

/// `Bin(eta, 1/2) - Bin(eta, 1/2)` as a wrapping `u32`.
fn noise(rng: &mut Xof) -> u32 {
    let mut b = [0u8; 2 * NOISE_ETA / 8];
    rng.bytes(&mut b);
    let ones = |s: &[u8]| s.iter().map(|x| x.count_ones() as i32).sum::<i32>();
    (ones(&b[..NOISE_ETA / 8]) - ones(&b[NOISE_ETA / 8..])) as u32
}

/// What a server publishes once per epoch: the seed of `A` and the hint `H = D A`.
#[derive(Clone, Debug)]
pub struct LweHint {
    pub params: LweParams,
    pub a_seed: [u8; 32],
    /// `slot_bytes x lwe_dim`, row-major.
    pub h: Vec<u32>,
}

pub struct LwePirServer {
    params: LweParams,
    db: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LweQuery(pub Vec<u32>);

impl LwePirServer {
    /// Snapshot `board` and compute the epoch hint under the public seed `a_seed`.
    pub fn new(board: &Board, a_seed: [u8; 32], lwe_dim: usize) -> Result<(LwePirServer, LweHint), DeadDropError> {
        let params = LweParams::with_dim(board.n_slots, board.slot_bytes, lwe_dim)?;
        let a = expand_a(&a_seed, &params);
        let (n, l) = (params.lwe_dim, params.slot_bytes);
        let mut h = vec![0u32; l * n];
        for c in 0..params.n_slots {
            let arow = &a[c * n..(c + 1) * n];
            for (r, &byte) in board.slot(c).iter().enumerate() {
                let d = byte as u32;
                if d == 0 {
                    continue;
                }
                for (hv, &av) in h[r * n..(r + 1) * n].iter_mut().zip(arow) {
                    *hv = hv.wrapping_add(d.wrapping_mul(av));
                }
            }
        }
        Ok((LwePirServer { params, db: board.data.clone() }, LweHint { params, a_seed, h }))
    }
    pub fn params(&self) -> &LweParams {
        &self.params
    }
    /// `D qu`: one `u32` per byte of a slot.
    pub fn answer(&self, q: &LweQuery) -> Result<Vec<u32>, DeadDropError> {
        let p = &self.params;
        if q.0.len() != p.n_slots {
            return Err(DeadDropError::QueryLength { have: q.0.len(), want: p.n_slots });
        }
        let mut ans = vec![0u32; p.slot_bytes];
        for (c, &qv) in q.0.iter().enumerate() {
            let slot = &self.db[c * p.slot_bytes..(c + 1) * p.slot_bytes];
            for (a, &byte) in ans.iter_mut().zip(slot) {
                *a = a.wrapping_add((byte as u32).wrapping_mul(qv));
            }
        }
        Ok(ans)
    }
}

pub struct LwePirClient {
    hint: LweHint,
    a: Vec<u32>,
}

/// The client's per-query secret.
pub struct LweQueryState {
    s: Vec<u32>,
    slot: usize,
}

impl LwePirClient {
    pub fn new(hint: LweHint) -> LwePirClient {
        let a = expand_a(&hint.a_seed, &hint.params);
        LwePirClient { hint, a }
    }
    pub fn params(&self) -> &LweParams {
        &self.hint.params
    }
    /// Query for column `slot`: `A s + e + Delta u_slot`.
    pub fn query(&self, slot: usize, rng: &mut Xof) -> Result<(LweQuery, LweQueryState), DeadDropError> {
        let p = &self.hint.params;
        if slot >= p.n_slots {
            return Err(DeadDropError::IndexOutOfRange { index: slot, n_slots: p.n_slots });
        }
        let n = p.lwe_dim;
        let mut sb = vec![0u8; 4 * n];
        rng.bytes(&mut sb);
        let s: Vec<u32> = sb.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
        let mut q = Vec::with_capacity(p.n_slots);
        for c in 0..p.n_slots {
            let dot = self.a[c * n..(c + 1) * n].iter().zip(&s).fold(0u32, |acc, (&a, &s)| acc.wrapping_add(a.wrapping_mul(s)));
            let mut v = dot.wrapping_add(noise(rng));
            if c == slot {
                v = v.wrapping_add(DELTA);
            }
            q.push(v);
        }
        Ok((LweQuery(q), LweQueryState { s, slot }))
    }
    /// Decode the server's answer to the query that produced `state`; returns the raw slot bytes.
    pub fn recover(&self, state: &LweQueryState, ans: &[u32]) -> Result<Vec<u8>, DeadDropError> {
        let p = &self.hint.params;
        if ans.len() != p.slot_bytes {
            return Err(DeadDropError::QueryLength { have: ans.len(), want: p.slot_bytes });
        }
        let n = p.lwe_dim;
        debug_assert!(state.slot < p.n_slots);
        Ok(ans
            .iter()
            .enumerate()
            .map(|(r, &a)| {
                let hs = self.hint.h[r * n..(r + 1) * n].iter().zip(&state.s).fold(0u32, |acc, (&h, &s)| acc.wrapping_add(h.wrapping_mul(s)));
                (a.wrapping_sub(hs).wrapping_add(DELTA / 2) >> 24) as u8
            })
            .collect())
    }
}

/// Fetch and verify the slot named by `receipt` from a single server.
pub fn pickup_lwe(server: &LwePirServer, client: &LwePirClient, receipt: &Receipt, rng: &mut Xof) -> Result<Vec<u8>, DeadDropError> {
    let (q, st) = client.query(receipt.slot, rng)?;
    let raw = client.recover(&st, &server.answer(&q)?)?;
    open_slot(&raw, receipt)
}

// ---------------------------------------------------------------------------------------------
// Biometric batch search
// ---------------------------------------------------------------------------------------------

/// One query's outcome: the best gallery entry and its score (at scale `2^FRAC`, cosine similarity times
/// `ONE` for unit-norm embeddings).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Match {
    pub query: u32,
    pub gallery_index: u32,
    pub score: i64,
    /// Whether `score` reached the threshold.
    pub accepted: bool,
}

impl Match {
    pub const PAYLOAD_BYTES: usize = 17;
    pub fn to_payload(&self) -> [u8; Self::PAYLOAD_BYTES] {
        let mut b = [0u8; Self::PAYLOAD_BYTES];
        b[0..4].copy_from_slice(&self.query.to_le_bytes());
        b[4..8].copy_from_slice(&self.gallery_index.to_le_bytes());
        b[8..16].copy_from_slice(&self.score.to_le_bytes());
        b[16] = u8::from(self.accepted);
        b
    }
    pub fn from_payload(b: &[u8]) -> Option<Match> {
        if b.len() != Self::PAYLOAD_BYTES {
            return None;
        }
        Some(Match {
            query: u32::from_le_bytes(b[0..4].try_into().ok()?),
            gallery_index: u32::from_le_bytes(b[4..8].try_into().ok()?),
            score: i64::from_le_bytes(b[8..16].try_into().ok()?),
            accepted: b[16] == 1,
        })
    }
}

/// Scale each row to unit L2 norm and quantize to fixed point, so every entry is within `[-ONE, ONE]`.
pub fn quantize_embeddings(rows: &[Vec<f64>]) -> IMat {
    let d = rows.first().map_or(0, |r| r.len());
    IMat::from_f64(rows.len(), d, |i, j| {
        let norm = rows[i].iter().map(|v| v * v).sum::<f64>().sqrt().max(1e-12);
        rows[i][j] / norm
    })
}

/// A private batch of embeddings scored against a public gallery: `scores = Q G` is an outsourced
/// contraction (`Q` private `batch x dim`, `G` public `dim x gallery`), and the condenser takes the
/// per-row argmax. The contraction's range is statically checked like any other program.
pub struct BiometricSearch {
    pub prog: TensorProgram,
    pub queries: usize,
    pub gallery: WeightRef,
    scores: usize,
    pub batch: usize,
}

impl BiometricSearch {
    pub fn new(batch: usize, dim: usize, gallery_size: usize) -> Result<BiometricSearch, ProgramError> {
        let mut prog = TensorProgram::new();
        let q = prog.add(Op::Input { r: batch, c: dim, bound: ONE })?;
        let g = prog.add(Op::Public { r: dim, c: gallery_size, bound: ONE })?;
        let scores = prog.add(Op::Contract { a: q, w: g, trans_w: false })?;
        Ok(BiometricSearch { prog, queries: q, gallery: WeightRef(g), scores, batch })
    }
    /// Score `queries` (private) through `out`, then take the best match per row. `first_id` numbers the
    /// rows in the returned [`Match`]es; `threshold` is at scale `2^FRAC`.
    pub fn search(&self, out: &mut dyn Outsourcer, queries: &IMat, first_id: u32, threshold: i64) -> Result<Vec<Match>, ProgramError> {
        let leaves = std::collections::HashMap::from([(self.queries, queries.clone())]);
        let vals = crate::program::run_private(&self.prog, &leaves, out)?;
        let s = &vals[self.scores];
        Ok((0..s.r)
            .map(|i| {
                let row = &s.d[i * s.c..(i + 1) * s.c];
                let (best, &score) = row.iter().enumerate().fold((0usize, &row[0]), |acc, (j, v)| if v > acc.1 { (j, v) } else { acc });
                Match { query: first_id + i as u32, gallery_index: best as u32, score, accepted: score >= threshold }
            })
            .collect())
    }
}

/// Post one slot per match; returns the receipts in the same order.
pub fn post_matches(board: &mut Board, matches: &[Match]) -> Result<Vec<Receipt>, DeadDropError> {
    matches.iter().map(|m| board.post(&m.to_payload())).collect()
}

// ---------------------------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use crate::program::{ClearOutsourcer, FRAC};
    use std::sync::mpsc;
    use std::thread;

    fn rng(tag: &str) -> Xof {
        Xof::new(&[b"dead-drop-test", tag.as_bytes()])
    }

    fn random_board(epoch: u64, n: usize, slot_bytes: usize, tag: &str) -> (Board, Vec<(Vec<u8>, Receipt)>) {
        let mut x = rng(tag);
        let mut b = Board::new(epoch, n, slot_bytes).unwrap();
        let mut posted = Vec::new();
        for _ in 0..n {
            let len = x.below(b.max_payload() as u64 + 1) as usize;
            let mut p = vec![0u8; len];
            x.bytes(&mut p);
            let r = b.post(&p).unwrap();
            posted.push((p, r));
        }
        (b, posted)
    }

    #[test]
    fn board_posting_and_content_addressing() {
        let mut b = Board::new(7, 2, 64).unwrap();
        assert_eq!(b.max_payload(), 64 - SLOT_HEADER);
        let r0 = b.post(b"alpha").unwrap();
        let r1 = b.post(b"beta").unwrap();
        assert_eq!((r0.slot, r1.slot, r0.epoch), (0, 1, 7));
        assert_ne!(r0.address, r1.address);
        assert_eq!(r0.address, content_address(7, b"alpha"));
        assert_ne!(content_address(7, b"alpha"), content_address(8, b"alpha"));
        assert_eq!(b.post(b"gamma"), Err(DeadDropError::BoardFull));
        let mut b = Board::new(1, 4, 40).unwrap();
        assert_eq!(b.post(&[0; 5]), Err(DeadDropError::PayloadTooLarge { have: 5, max: 4 }));
        assert!(Board::new(1, 1, SLOT_HEADER).is_err());
        let d0 = b.digest();
        b.post(b"x").unwrap();
        assert_ne!(b.digest(), d0);
    }

    #[test]
    fn xor_pir_is_correct_over_random_boards() {
        for (n, sb) in [(1usize, 40usize), (2, 37), (7, 64), (8, 100), (9, 48), (64, 80), (257, 50)] {
            let (board, posted) = random_board(3, n, sb, &format!("xor-{n}"));
            let replica = board.clone();
            let mut r = rng(&format!("xor-q-{n}"));
            for (payload, receipt) in &posted {
                let got = pickup_xor([&board, &replica], receipt, &mut r).unwrap();
                assert_eq!(&got, payload, "n={n} slot={}", receipt.slot);
            }
        }
    }

    #[test]
    fn xor_query_shapes_and_errors() {
        let mut r = rng("shape");
        let [q0, q1] = xor_query(20, 11, &mut r).unwrap();
        assert_eq!(q0.0.len(), 3);
        let diff: Vec<u8> = q0.0.iter().zip(&q1.0).map(|(a, b)| a ^ b).collect();
        assert_eq!(diff, vec![0, 1 << 3, 0]); // exactly bit 11
        assert!(xor_query(20, 20, &mut r).is_err());
        let (b, _) = random_board(0, 20, 48, "shape-board");
        assert_eq!(xor_answer(&b, &XorQuery(vec![0; 2])), Err(DeadDropError::QueryLength { have: 2, want: 3 }));
    }

    /// Exact: for a 4-slot board, enumerate every value of the client's randomness. Each server's query
    /// takes every one of the 16 possible values exactly once, for every wanted index.
    #[test]
    fn xor_query_distribution_is_exactly_uniform() {
        for index in 0..4usize {
            let mut seen0 = [0u32; 16];
            let mut seen1 = [0u32; 16];
            for a in 0..16u8 {
                let q0 = a;
                let q1 = a ^ (1 << index);
                seen0[q0 as usize] += 1;
                seen1[q1 as usize] += 1;
            }
            assert!(seen0.iter().all(|&c| c == 1) && seen1.iter().all(|&c| c == 1), "index {index}");
        }
    }

    /// Statistical check of the implementation: per-bit marginals of both queries are 1/2 whatever the
    /// wanted index, and the Hamming-weight distribution does not depend on it.
    #[test]
    fn xor_query_marginals_do_not_depend_on_the_index() {
        let (n, trials) = (40usize, 6000usize);
        let mut r = rng("marginal");
        let mut weights = [Vec::new(), Vec::new()];
        for (k, index) in [13usize, 2].into_iter().enumerate() {
            let mut ones = [[0u32; 40]; 2];
            let mut wsum = [0f64; 2];
            for _ in 0..trials {
                let qs = xor_query(n, index, &mut r).unwrap();
                for (s, q) in qs.iter().enumerate() {
                    let mut w = 0;
                    for i in 0..n {
                        let bit = (q.0[i / 8] >> (i % 8) & 1) as u32;
                        ones[s][i] += bit;
                        w += bit;
                    }
                    wsum[s] += w as f64;
                }
            }
            // 6 standard deviations of Binomial(trials, 1/2)
            let tol = 6.0 * (trials as f64).sqrt() / 2.0;
            for s in 0..2 {
                for i in 0..n {
                    assert!((ones[s][i] as f64 - trials as f64 / 2.0).abs() < tol, "server {s} bit {i} index {index}: {}", ones[s][i]);
                }
                weights[k].push(wsum[s] / trials as f64);
            }
        }
        for s in 0..2 {
            assert!((weights[0][s] - weights[1][s]).abs() < 0.2, "mean weight differs: {:?}", weights);
            assert!((weights[0][s] - 20.0).abs() < 0.3);
        }
    }

    #[test]
    fn lwe_pir_is_correct_on_random_boards() {
        // standard dimension on a mid-size board, every slot
        let (board, posted) = random_board(5, 128, 80, "lwe-std");
        let (server, hint) = LwePirServer::new(&board, [9u8; 32], LWE_DIM).unwrap();
        let client = LwePirClient::new(hint);
        let mut r = rng("lwe-std-q");
        for (payload, receipt) in &posted {
            assert_eq!(&pickup_lwe(&server, &client, receipt, &mut r).unwrap(), payload);
        }
        // odd shapes at a small test dimension
        for (n, sb, dim) in [(1usize, 40usize, 16usize), (3, 37, 32), (200, 64, 48)] {
            let (board, posted) = random_board(6, n, sb, &format!("lwe-{n}"));
            let (server, hint) = LwePirServer::new(&board, [n as u8; 32], dim).unwrap();
            let client = LwePirClient::new(hint);
            let mut r = rng(&format!("lwe-q-{n}"));
            for (payload, receipt) in &posted {
                assert_eq!(&pickup_lwe(&server, &client, receipt, &mut r).unwrap(), payload);
            }
        }
    }

    #[test]
    fn lwe_pir_handles_worst_case_bytes_and_large_boards() {
        // 4096 columns of 0xFF payloads (high-weight bytes, large |D e|), well past the toy range
        let mut b = Board::new(1, 4096, 48).unwrap();
        let receipts: Vec<Receipt> = (0..4096).map(|_| b.post(&[0xFF; 12]).unwrap()).collect();
        let (server, hint) = LwePirServer::new(&b, [1u8; 32], LWE_DIM).unwrap();
        let client = LwePirClient::new(hint);
        let mut r = rng("lwe-big");
        for &i in &[0usize, 1, 2047, 4095] {
            assert_eq!(pickup_lwe(&server, &client, &receipts[i], &mut r).unwrap(), vec![0xFF; 12]);
        }
        // raw rows: every recovered byte of a full-0xFF-payload slot is exact, not only the payload
        let (q, st) = client.query(100, &mut r).unwrap();
        assert_eq!(client.recover(&st, &server.answer(&q).unwrap()).unwrap(), b.slot(100));
    }

    #[test]
    fn lwe_query_coordinates_are_uniform_and_parameters_are_validated() {
        let (board, posted) = random_board(2, 64, 48, "lwe-uni");
        let (_, hint) = LwePirServer::new(&board, [3u8; 32], 64).unwrap();
        let client = LwePirClient::new(hint);
        let mut r = rng("lwe-uni-q");
        // top 4 bits of the wanted-slot coordinate and of another coordinate, over many fresh queries
        let trials = 3200;
        let mut want = [0u32; 16];
        let mut other = [0u32; 16];
        for _ in 0..trials {
            let (q, _) = client.query(posted[17].1.slot, &mut r).unwrap();
            want[(q.0[17] >> 28) as usize] += 1;
            other[(q.0[40] >> 28) as usize] += 1;
        }
        let e = trials as f64 / 16.0;
        for h in [want, other] {
            let chi2: f64 = h.iter().map(|&c| (c as f64 - e).powi(2) / e).sum();
            assert!(chi2 < 50.0, "chi2 {chi2} with 15 dof: {h:?}"); // p ~ 1e-5
        }
        assert!(LweParams::standard(0, 8).is_err());
        assert!(LweParams::standard(MAX_LWE_SLOTS + 1, 8).is_err());
        assert!(client.query(64, &mut r).is_err());
        let p = LweParams::standard(4096, 64).unwrap();
        assert_eq!((p.query_bytes(), p.answer_bytes(), p.hint_bytes()), (16384, 256, 262144));
    }

    #[test]
    fn async_batch_of_users_each_recover_their_own_slot() {
        let (board, posted) = random_board(9, 96, 64, "async");
        let replica = board.clone();
        let (server, hint) = LwePirServer::new(&board, [8u8; 32], LWE_DIM).unwrap();
        let client = std::sync::Arc::new(LwePirClient::new(hint));
        let want: Vec<(usize, Vec<u8>, Receipt)> = (0..12).map(|u| (u, posted[(u * 7 + 3) % 96].0.clone(), posted[(u * 7 + 3) % 96].1)).collect();

        // single-server scheme: a server thread answers queries in arrival order; users send from threads
        let (qtx, qrx) = mpsc::channel::<(usize, LweQuery)>();
        let (atx, arx) = mpsc::channel::<(usize, Vec<u32>)>();
        let srv = thread::spawn(move || {
            while let Ok((uid, q)) = qrx.recv() {
                atx.send((uid, server.answer(&q).unwrap())).unwrap();
            }
        });
        let mut users = Vec::new();
        let mut states = std::collections::HashMap::new();
        for (uid, _, receipt) in &want {
            let (c, qtx) = (client.clone(), qtx.clone());
            let (uid, receipt) = (*uid, *receipt);
            users.push(thread::spawn(move || {
                let mut r = rng(&format!("user-{uid}"));
                let (q, st) = c.query(receipt.slot, &mut r).unwrap();
                qtx.send((uid, q)).unwrap();
                (uid, st)
            }));
        }
        drop(qtx);
        for u in users {
            let (uid, st) = u.join().unwrap();
            states.insert(uid, st);
        }
        srv.join().unwrap();
        let mut answers: Vec<(usize, Vec<u32>)> = arx.iter().collect();
        assert_eq!(answers.len(), 12);
        answers.reverse(); // any arrival order works
        for (uid, ans) in answers {
            let (_, payload, receipt) = &want[uid];
            let raw = client.recover(&states[&uid], &ans).unwrap();
            assert_eq!(&open_slot(&raw, receipt).unwrap(), payload, "user {uid}");
        }

        // two-server scheme with the same users, answered out of order
        let mut r = rng("async-xor");
        let queries: Vec<_> = want.iter().map(|(uid, _, rc)| (*uid, xor_query(96, rc.slot, &mut r).unwrap())).collect();
        let mut a0: Vec<_> = queries.iter().map(|(u, q)| (*u, xor_answer(&board, &q[0]).unwrap())).collect();
        let mut a1: Vec<_> = queries.iter().map(|(u, q)| (*u, xor_answer(&replica, &q[1]).unwrap())).collect();
        a0.reverse();
        a1.sort_by_key(|(u, _)| (*u * 5) % 12);
        for (uid, x0) in &a0 {
            let x1 = &a1.iter().find(|(u, _)| u == uid).unwrap().1;
            let (_, payload, receipt) = &want[*uid];
            assert_eq!(&open_slot(&xor_reconstruct(x0, x1), receipt).unwrap(), payload);
        }
    }

    #[test]
    fn corrupted_or_substituted_slots_fail_the_content_address_check() {
        let (board, posted) = random_board(4, 32, 64, "integrity");
        let replica = board.clone();
        let (payload, receipt) = &posted[10];
        let mut r = rng("integrity-q");
        assert_eq!(&pickup_xor([&board, &replica], receipt, &mut r).unwrap(), payload);

        // a lying server flips a bit in a slot it holds
        let mut bad = replica.clone();
        let off = 10 * bad.slot_bytes + SLOT_HEADER;
        bad.data[off] ^= 1;
        if !payload.is_empty() {
            // the corrupted slot is in the bad server's selection half of the time
            let outcomes: Vec<_> = (0..24).map(|_| pickup_xor([&board, &bad], receipt, &mut r)).collect();
            assert!(outcomes.iter().any(|o| *o == Err(DeadDropError::Integrity)));
            assert!(outcomes.iter().all(|o| *o == Err(DeadDropError::Integrity) || o.as_ref() == Ok(payload)));
        }
        // a different (valid) slot's contents, or the wrong epoch, never opens under this receipt
        let other = posted[11].1;
        assert_eq!(open_slot(board.slot(11), receipt), Err(DeadDropError::Integrity));
        assert!(open_slot(board.slot(11), &other).is_ok());
        let wrong_epoch = Receipt { epoch: receipt.epoch + 1, ..*receipt };
        assert_eq!(open_slot(board.slot(10), &wrong_epoch), Err(DeadDropError::Integrity));
        // a slot whose stored digest matches but whose payload was swapped
        let mut forged = board.slot(10).to_vec();
        if !payload.is_empty() {
            forged[SLOT_HEADER] ^= 0x80;
            assert_eq!(open_slot(&forged, receipt), Err(DeadDropError::Integrity));
        }
        let mut forged = board.slot(10).to_vec();
        forged[32..36].copy_from_slice(&u32::MAX.to_le_bytes());
        assert_eq!(open_slot(&forged, receipt), Err(DeadDropError::Integrity));
        // LWE: a corrupted answer decodes to garbage that fails the check
        let (server, hint) = LwePirServer::new(&board, [2u8; 32], 64).unwrap();
        let client = LwePirClient::new(hint);
        let (q, st) = client.query(receipt.slot, &mut r).unwrap();
        let mut ans = server.answer(&q).unwrap();
        ans[3] = ans[3].wrapping_add(1 << 30);
        let raw = client.recover(&st, &ans).unwrap();
        assert_eq!(open_slot(&raw, receipt), Err(DeadDropError::Integrity));
    }

    fn unit_vec(x: &mut Xof, d: usize) -> Vec<f64> {
        (0..d).map(|_| x.unit_f64() * 2.0 - 1.0).collect()
    }

    #[test]
    fn biometric_batch_search_posts_to_the_board_and_is_picked_up_privately() {
        let (dim, gallery, batch) = (64usize, 300usize, 10usize);
        let mut x = rng("bio");
        let gal: Vec<Vec<f64>> = (0..gallery).map(|_| unit_vec(&mut x, dim)).collect();
        // queries: noisy copies of known identities, the last two are strangers
        let truth: Vec<Option<usize>> = (0..batch).map(|i| if i < batch - 2 { Some((i * 37 + 5) % gallery) } else { None }).collect();
        let qs: Vec<Vec<f64>> = truth
            .iter()
            .map(|t| match t {
                Some(g) => gal[*g].iter().map(|v| v + 0.15 * (x.unit_f64() - 0.5)).collect(),
                None => unit_vec(&mut x, dim),
            })
            .collect();
        let gal_q = quantize_embeddings(&gal); // gallery rows are people; `G` is dim x gallery
        let qry_q = quantize_embeddings(&qs);

        let search = BiometricSearch::new(batch, dim, gallery).unwrap();
        let mut out = ClearOutsourcer::new();
        out.insert(search.gallery, gal_q.t().to_field());
        let threshold = (0.8 * ONE as f64) as i64;
        let matches = search.search(&mut out, &qry_q, 1000, threshold).unwrap();
        assert_eq!(out.calls, 1);

        // reference: float argmax of the same quantized vectors
        for (i, m) in matches.iter().enumerate() {
            let (mut best, mut bs) = (0usize, i64::MIN);
            for g in 0..gallery {
                let s: i64 = (0..dim).map(|j| qry_q.d[i * dim + j] * gal_q.d[g * dim + j]).sum();
                if s > bs {
                    (best, bs) = (g, s);
                }
            }
            assert_eq!(m.gallery_index as usize, best);
            assert_eq!(m.score, (bs + (1 << (FRAC - 1))) >> FRAC);
            assert_eq!(m.query, 1000 + i as u32);
            match truth[i] {
                Some(g) => assert!(m.accepted && m.gallery_index as usize == g, "query {i}"),
                None => assert!(!m.accepted, "stranger {i} accepted at {}", m.score),
            }
        }

        // results go onto the epoch board; owners pick up by receipt through both PIR schemes
        let mut board = Board::new(21, 16, 64).unwrap();
        let receipts = post_matches(&mut board, &matches).unwrap();
        let replica = board.clone();
        let (server, hint) = LwePirServer::new(&board, [5u8; 32], LWE_DIM).unwrap();
        let client = LwePirClient::new(hint);
        let mut r = rng("bio-pickup");
        for (m, rc) in matches.iter().zip(&receipts) {
            let a = Match::from_payload(&pickup_xor([&board, &replica], rc, &mut r).unwrap()).unwrap();
            let b = Match::from_payload(&pickup_lwe(&server, &client, rc, &mut r).unwrap()).unwrap();
            assert_eq!((&a, &b), (m, m));
        }
        assert_eq!(Match::from_payload(&[0; 3]), None);
    }

    #[test]
    fn biometric_contraction_range_is_checked() {
        // 16383 dims of unit-range embeddings still fit; past 2^30 / 2^16 = 16384 they do not
        assert!(BiometricSearch::new(1, 16383, 2).is_ok());
        assert!(matches!(BiometricSearch::new(1, 16385, 2), Err(ProgramError::Range { .. })));
    }

    /// Timing and sizes for a 16384-slot board; run with `--ignored --nocapture`.
    #[test]
    #[ignore]
    fn measure_pir_costs() {
        use std::time::Instant;
        let (n, sb) = (16384usize, 64usize);
        let mut b = Board::new(1, n, sb).unwrap();
        let mut x = rng("measure");
        let mut rcs = Vec::new();
        for _ in 0..n {
            let mut p = [0u8; 17];
            x.bytes(&mut p);
            rcs.push(b.post(&p).unwrap());
        }
        let t = Instant::now();
        let (server, hint) = LwePirServer::new(&b, [1u8; 32], LWE_DIM).unwrap();
        let t_setup = t.elapsed();
        let t = Instant::now();
        let client = LwePirClient::new(hint);
        let t_expand = t.elapsed();
        let params = *client.params();
        let t = Instant::now();
        let (q, st) = client.query(777, &mut x).unwrap();
        let t_query = t.elapsed();
        let t = Instant::now();
        let ans = server.answer(&q).unwrap();
        let t_answer = t.elapsed();
        let t = Instant::now();
        let raw = client.recover(&st, &ans).unwrap();
        let t_recover = t.elapsed();
        assert!(open_slot(&raw, &rcs[777]).is_ok());
        eprintln!(
            "LWE n_slots={n} slot={sb}B: setup(hint) {t_setup:?}, client A-expand {t_expand:?}, query {t_query:?}, answer {t_answer:?}, recover {t_recover:?}; up {} B, down {} B, hint {} B",
            params.query_bytes(), params.answer_bytes(), params.hint_bytes()
        );
        let t = Instant::now();
        let [q0, q1] = xor_query(n, 777, &mut x).unwrap();
        let a0 = xor_answer(&b, &q0).unwrap();
        let a1 = xor_answer(&b, &q1).unwrap();
        eprintln!("XOR n_slots={n}: query+2 answers {:?}; up {} B/server, down {} B/server", t.elapsed(), q0.0.len(), a0.len());
        assert!(open_slot(&xor_reconstruct(&a0, &a1), &rcs[777]).is_ok());
    }
}
