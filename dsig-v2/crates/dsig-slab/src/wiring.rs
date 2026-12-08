//! Wiring: public copy and constant constraints between positions of the table.
//!
//! The statement is a list of pairs `(p, q)` ("bit `p` equals bit `q`") and a list `(p, c)`
//! ("bit `p` is `c`"). Number the constraints `i = 0 .. M`, pairs first, and let
//! `d_i = m(p_i) + m(q_i)` for a pair and `d_i = m(p_i) + c_i` for a constant. All constraints
//! hold iff `d = 0`.
//!
//! With `r` drawn after the commitment and `e_i = eq(r, i)`, the verifier checks
//! `sum_i e_i d_i = 0`, which for `d != 0` holds with probability at most `ceil(log2 M) / |E|`
//! (the left side is the multilinear extension of `d` at `r`). That is the error of the weighting
//! alone; the sumcheck below adds at most `2 n / |E|` for its `n` degree-2 rounds, and the
//! returned claim is only as good as the table's opening. Moving the constants to the right,
//!
//! ```text
//! sum_x W(x) m(x) = sum_{constants with c_i = 1} e_i,    W(x) = sum_i e_i ([x = p_i] + [x = q_i])
//! ```
//!
//! which one degree-2 sumcheck over the `n` table variables reduces to `W~(rho) m~(rho)`. The
//! prover sends `m~(rho)`, which becomes the coprocessor's single claim; the verifier computes
//! `W~(rho) = sum_i e_i (eq(rho, p_i) + eq(rho, q_i))` from the public lists.
//!
//! Round messages are `[c0, c2]` of `g(X) = c0 + c1 X + c2 X^2`; in characteristic 2,
//! `g(0) + g(1) = c1 + c2`, so `c1 = claim + c2`.

use dsig_binfield::ext::{dot, mul_slice, pair_products_c02, scale_slice};
use dsig_binfield::poly::{eq_eval, eq_table, fold};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::par;
use dsig_field::rng::XofRng;

use crate::layout::Layout;
use crate::slab::{Claim, CoProver, CoVerifier, Bits};

const LABEL: &[u8] = b"dsig-spine/wiring";
const LABEL_ROUND: &[u8] = b"dsig-spine/wiring/round";
const LABEL_VALUE: &[u8] = b"dsig-spine/wiring/value";

/// Copy and constant constraints on table positions.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Wiring {
    pub equal: Vec<(usize, usize)>,
    pub fixed: Vec<(usize, bool)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiringProof {
    pub rounds: Vec<[BinExt; 2]>,
    /// `m~(rho)`.
    pub value: BinExt,
}

impl WiringProof {
    pub fn byte_len(&self) -> usize {
        dsig_binfield::BIN_EXT_BYTES * (2 * self.rounds.len() + 1)
    }

    /// Length of [`Self::to_bytes`]: the `u32` round count, then [`Self::byte_len`].
    pub fn wire_len(&self) -> usize {
        4 + self.byte_len()
    }

    /// `u32_le(rounds.len())`, then each round's `c0, c2`, then `value`, every element as
    /// [`BinExt::to_bytes`] (40 bytes, five little-endian limbs).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_len());
        let rounds = u32::try_from(self.rounds.len()).expect("fewer than 2^32 rounds");
        out.extend_from_slice(&rounds.to_le_bytes());
        for [c0, c2] in &self.rounds {
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
        }
        out.extend_from_slice(&self.value.to_bytes());
        out
    }

    /// The inverse of [`Self::to_bytes`]. Every 40-byte string is a field element, so the
    /// encoding is canonical once the length is exact; a short or long input is refused.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        const E: usize = dsig_binfield::BIN_EXT_BYTES;
        let (count, rest) = bytes.split_first_chunk::<4>()?;
        let rounds = u32::from_le_bytes(*count) as usize;
        if rest.len() != rounds.checked_mul(2 * E)?.checked_add(E)? {
            return None;
        }
        let ext = |i: usize| BinExt::from_bytes(rest[i * E..(i + 1) * E].try_into().expect("40 bytes"));
        Some(Self { rounds: (0..rounds).map(|r| [ext(2 * r), ext(2 * r + 1)]).collect(), value: ext(2 * rounds) })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum WiringError {
    /// A constraint names a position outside the table.
    Position,
    Shape,
    /// The sumcheck's final claim is not `W~(rho) m~(rho)`.
    Final,
}

/// The weights `e_i = eq(r, i)` of [`Wiring`], as the product of two half tables
/// (`O(2^(mu/2))` field elements instead of `2^mu`).
struct EqWeights {
    lo: Vec<BinExt>,
    hi: Vec<BinExt>,
    lo_vars: usize,
}

impl EqWeights {
    fn new(r: &[BinExt]) -> Self {
        let lo_vars = r.len() / 2;
        Self { lo: eq_table(&r[..lo_vars]), hi: eq_table(&r[lo_vars..]), lo_vars }
    }

    #[inline(always)]
    fn at(&self, i: usize) -> BinExt {
        self.lo[i & ((1 << self.lo_vars) - 1)] * self.hi[i >> self.lo_vars]
    }

    /// Fill `dst` with `self.at(start + k)` for `k in 0..dst.len()` using vectorized `scale_slice`.
    fn fill_range(&self, start: usize, dst: &mut [BinExt]) {
        let lo_len = 1usize << self.lo_vars;
        let lo_mask = lo_len - 1;
        let mut off = 0usize;
        while off < dst.len() {
            let idx = start + off;
            let lo_i = idx & lo_mask;
            let hi_i = idx >> self.lo_vars;
            let take = (lo_len - lo_i).min(dst.len() - off);
            scale_slice(self.hi[hi_i], &self.lo[lo_i..lo_i + take], &mut dst[off..off + take]);
            off += take;
        }
    }
}

impl Wiring {
    /// Evaluate `W~(rho) = sum_i e_i (eq(rho, p_i) ^ eq(rho, q_i)) ^ sum_k e_{eq+k} eq(rho, p_k)`
    /// in parallel using 4-wide SIMD `scale_slice` + `mul_slice` + `dot`.
    fn eval_weight_at_rho(&self, e: &EqWeights, rho: &[BinExt]) -> BinExt {
        const BATCH: usize = 64;
        let h = rho.len() / 2;
        let lo_mask = (1usize << h) - 1;
        let (lo, hi) = (eq_table(&rho[..h]), eq_table(&rho[h..]));

        let eq_blocks = self.equal.len().div_ceil(BATCH);
        let w_eq = par::fold_range(
            eq_blocks,
            8,
            || BinExt::ZERO,
            |acc, blk| {
                let start = blk * BATCH;
                let end = (start + BATCH).min(self.equal.len());
                let n = end - start;
                let mut e_buf = [BinExt::ZERO; BATCH];
                let mut p_lo = [BinExt::ZERO; BATCH];
                let mut p_hi = [BinExt::ZERO; BATCH];
                let mut q_lo = [BinExt::ZERO; BATCH];
                let mut q_hi = [BinExt::ZERO; BATCH];
                let mut at_p = [BinExt::ZERO; BATCH];
                let mut at_q = [BinExt::ZERO; BATCH];
                e.fill_range(start, &mut e_buf[..n]);
                for (k, &(p, q)) in self.equal[start..end].iter().enumerate() {
                    p_lo[k] = lo[p & lo_mask];
                    p_hi[k] = hi[p >> h];
                    q_lo[k] = lo[q & lo_mask];
                    q_hi[k] = hi[q >> h];
                }
                mul_slice(&p_lo[..n], &p_hi[..n], &mut at_p[..n]);
                mul_slice(&q_lo[..n], &q_hi[..n], &mut at_q[..n]);
                for k in 0..n {
                    at_p[k] ^= at_q[k];
                }
                acc ^ dot(&e_buf[..n], &at_p[..n])
            },
            |a, b| a ^ b,
        );

        let eq_len = self.equal.len();
        let fx_blocks = self.fixed.len().div_ceil(BATCH);
        let w_fx = par::fold_range(
            fx_blocks,
            8,
            || BinExt::ZERO,
            |acc, blk| {
                let start = blk * BATCH;
                let end = (start + BATCH).min(self.fixed.len());
                let n = end - start;
                let mut e_buf = [BinExt::ZERO; BATCH];
                let mut p_lo = [BinExt::ZERO; BATCH];
                let mut p_hi = [BinExt::ZERO; BATCH];
                let mut at_p = [BinExt::ZERO; BATCH];
                e.fill_range(eq_len + start, &mut e_buf[..n]);
                for (k, &(p, _)) in self.fixed[start..end].iter().enumerate() {
                    p_lo[k] = lo[p & lo_mask];
                    p_hi[k] = hi[p >> h];
                }
                mul_slice(&p_lo[..n], &p_hi[..n], &mut at_p[..n]);
                acc ^ dot(&e_buf[..n], &at_p[..n])
            },
            |a, b| a ^ b,
        );
        w_eq ^ w_fx
    }
    pub fn equal(&mut self, p: usize, q: usize) {
        self.equal.push((p, q));
    }

    pub fn fix(&mut self, p: usize, bit: bool) {
        self.fixed.push((p, bit));
    }

    /// `p + i` equals `q + i` for `i < len`.
    pub fn equal_run(&mut self, p: usize, q: usize, len: usize) {
        self.equal.extend((0..len).map(|i| (p + i, q + i)));
    }

    /// Bits `p + i` hold the low `len` bits of `value`, least significant first.
    pub fn fix_word(&mut self, p: usize, value: u64, len: usize) {
        self.fixed.extend((0..len).map(|i| (p + i, (value >> i) & 1 == 1)));
    }

    /// Whether `table` satisfies every constraint.
    pub fn holds(&self, table: &Bits<'_>) -> bool {
        self.equal.iter().all(|&(p, q)| table.bit(p) == table.bit(q)) && self.fixed.iter().all(|&(p, c)| table.bit(p) == c)
    }

    fn count(&self) -> usize {
        self.equal.len() + self.fixed.len()
    }

    /// Absorb the constraints and draw the weights `e_i`.
    fn weights(&self, layout: &Layout, t: &mut BinTranscript) -> Result<EqWeights, WiringError> {
        let size = 1usize << layout.bit_vars();
        if self.equal.iter().any(|&(p, q)| p >= size || q >= size) || self.fixed.iter().any(|&(p, _)| p >= size) {
            return Err(WiringError::Position);
        }
        let mut bytes = Vec::with_capacity(16 + 16 * self.equal.len() + 9 * self.fixed.len());
        bytes.extend_from_slice(&(self.equal.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&(self.fixed.len() as u64).to_le_bytes());
        for &(p, q) in &self.equal {
            bytes.extend_from_slice(&(p as u64).to_le_bytes());
            bytes.extend_from_slice(&(q as u64).to_le_bytes());
        }
        for &(p, c) in &self.fixed {
            bytes.extend_from_slice(&(p as u64).to_le_bytes());
            bytes.push(c as u8);
        }
        t.absorb(LABEL, &bytes);
        drop(bytes);
        let mu = self.count().max(1).next_power_of_two().trailing_zeros() as usize;
        Ok(EqWeights::new(&t.challenge_exts(mu)))
    }

    /// `sum_{constants with c_i = 1} e_i`.
    fn target(&self, e: &EqWeights) -> BinExt {
        let base = self.equal.len();
        self.fixed.iter().enumerate().filter(|(_, (_, c))| *c).fold(BinExt::ZERO, |acc, (k, _)| acc ^ e.at(base + k))
    }
}

impl CoProver for Wiring {
    type Proof = WiringProof;
    type Error = WiringError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(WiringProof, Vec<Claim>), WiringError> {
        let n = table.layout.bit_vars();
        let e = self.weights(table.layout, t)?;
        let mut claim = self.target(&e);
        let mut w = vec![BinExt::ZERO; 1 << n];
        for (i, &(p, q)) in self.equal.iter().enumerate() {
            w[p] ^= e.at(i);
            w[q] ^= e.at(i);
        }
        for (k, &(p, _)) in self.fixed.iter().enumerate() {
            w[p] ^= e.at(self.equal.len() + k);
        }

        // Round 0 reads the table as bits.
        let (mut c0, mut c2) = (BinExt::ZERO, BinExt::ZERO);
        for (j, pair) in w.chunks_exact(2).enumerate() {
            let bits = (table.words[j / 32] >> (2 * (j % 32))) & 3;
            if bits & 1 == 1 {
                c0 ^= pair[0];
            }
            if bits == 1 || bits == 2 {
                c2 ^= pair[0] ^ pair[1];
            }
        }
        let mut rounds = Vec::with_capacity(n);
        let mut point = Vec::with_capacity(n);
        let mut step = |c0: BinExt, c2: BinExt, claim: &mut BinExt, t: &mut BinTranscript| {
            t.absorb_ext(LABEL_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            *claim = c0 ^ (r * ((*claim ^ c2) ^ (r * c2)));
            rounds.push([c0, c2]);
            point.push(r);
            r
        };
        let r = step(c0, c2, &mut claim, t);
        // `lo + r (lo + hi)` for the bit pair `lo | hi << 1`.
        let folded = [BinExt::ZERO, BinExt::ONE ^ r, r, BinExt::ONE];
        let mut m: Vec<BinExt> =
            (0..1usize << (n - 1)).map(|j| folded[((table.words[j / 32] >> (2 * (j % 32))) & 3) as usize]).collect();
        w = fold(&w, r);
        for _ in 1..n {
            let [c0, c2] = if w.len() >= 1 << 12 {
                dsig_field::sumcheck::quadratic_message(&w, &m)
            } else {
                pair_products_c02(&w, &m)
            };
            let r = step(c0, c2, &mut claim, t);
            w = fold(&w, r);
            m = fold(&m, r);
        }
        let value = m[0];
        t.absorb_ext(LABEL_VALUE, &[value]);
        Ok((WiringProof { rounds, value }, vec![(point, value)]))
    }
}

impl CoVerifier for Wiring {
    type Proof = WiringProof;
    type Error = WiringError;

    fn verify(&self, layout: &Layout, proof: &WiringProof, t: &mut BinTranscript) -> Result<Vec<Claim>, WiringError> {
        let n = layout.bit_vars();
        if proof.rounds.len() != n {
            return Err(WiringError::Shape);
        }
        let e = self.weights(layout, t)?;
        let mut claim = self.target(&e);
        let mut point = Vec::with_capacity(n);
        for &[c0, c2] in &proof.rounds {
            t.absorb_ext(LABEL_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            claim = c0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            point.push(r);
        }
        t.absorb_ext(LABEL_VALUE, &[proof.value]);
        let w = self.eval_weight_at_rho(&e, &point);
        if claim != w * proof.value {
            return Err(WiringError::Final);
        }
        Ok(vec![(point, proof.value)])
    }
}

// ------------------------------------------------------------------------------------------------
// 64-bit word wiring (`WordWiring`)
// ------------------------------------------------------------------------------------------------

pub const LABEL_WORD_WIRING: &[u8] = b"dsig-spine/word-wiring";
pub const LABEL_WORD_WIRING_ROUND: &[u8] = b"dsig-spine/word-wiring/round";
pub const LABEL_WORD_WIRING_VALUE: &[u8] = b"dsig-spine/word-wiring/value";

/// Copy and constant constraints on aligned 64-bit table words (`0 .. layout.words()`).
///
/// Enforces `table.words[wp] == table.words[wq]` across all 64 bits and
/// `table.words[wp] == const_u64` across all 64 bits in `O(M + n)` verifier work (`64x` fewer
/// constraints than bit-level [`Wiring`]).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WordWiring {
    pub equal_words: Vec<(usize, usize)>,
    pub fixed_words: Vec<(usize, u64)>,
}

/// Proof produced by [`WordWiring`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WordWiringProof {
    pub rounds: Vec<[BinExt; 2]>,
    /// `m~(rho)`.
    pub value: BinExt,
}

impl WordWiringProof {
    pub fn byte_len(&self) -> usize {
        dsig_binfield::BIN_EXT_BYTES * (2 * self.rounds.len() + 1)
    }

    /// Length of [`Self::to_bytes`]: `u32` round count followed by [`Self::byte_len`].
    pub fn wire_len(&self) -> usize {
        4 + self.byte_len()
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_len());
        let rounds = u32::try_from(self.rounds.len()).expect("fewer than 2^32 rounds");
        out.extend_from_slice(&rounds.to_le_bytes());
        for [c0, c2] in &self.rounds {
            out.extend_from_slice(&c0.to_bytes());
            out.extend_from_slice(&c2.to_bytes());
        }
        out.extend_from_slice(&self.value.to_bytes());
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        const E: usize = dsig_binfield::BIN_EXT_BYTES;
        let (count, rest) = bytes.split_first_chunk::<4>()?;
        let rounds = u32::from_le_bytes(*count) as usize;
        if rest.len() != rounds.checked_mul(2 * E)?.checked_add(E)? {
            return None;
        }
        let ext = |i: usize| BinExt::from_bytes(rest[i * E..(i + 1) * E].try_into().expect("40 bytes"));
        Some(Self { rounds: (0..rounds).map(|r| [ext(2 * r), ext(2 * r + 1)]).collect(), value: ext(2 * rounds) })
    }
}

impl WordWiring {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn equal(&mut self, wp: usize, wq: usize) {
        self.equal_words.push((wp, wq));
    }

    pub fn equal_word(&mut self, wp: usize, wq: usize) {
        self.equal_words.push((wp, wq));
    }

    pub fn equal_run(&mut self, wp: usize, wq: usize, len_words: usize) {
        self.equal_words.extend((0..len_words).map(|i| (wp + i, wq + i)));
    }

    pub fn equal_word_run(&mut self, wp: usize, wq: usize, len_words: usize) {
        self.equal_run(wp, wq, len_words);
    }

    pub fn fix(&mut self, wp: usize, value: u64) {
        self.fixed_words.push((wp, value));
    }

    pub fn fix_word(&mut self, wp: usize, value: u64) {
        self.fixed_words.push((wp, value));
    }

    pub fn fix_words(&mut self, wp: usize, values: &[u64]) {
        self.fixed_words.extend(values.iter().copied().enumerate().map(|(i, v)| (wp + i, v)));
    }

    /// Whether `table` satisfies every 64-bit word copy and constant constraint.
    pub fn holds(&self, table: &Bits<'_>) -> bool {
        let num_words = table.layout.words();
        self.equal_words.iter().all(|&(wp, wq)| wp < num_words && wq < num_words && table.words[wp] == table.words[wq])
            && self.fixed_words.iter().all(|&(wp, c)| wp < num_words && table.words[wp] == c)
    }

    fn count(&self) -> usize {
        self.equal_words.len() + self.fixed_words.len()
    }

    /// Canonical 32-byte `TurboSHAKE256` (`DOMAIN_GATE_TABLE`) digest of the public word wiring
    /// constraints (`u64_le(equal_len) || u64_le(fixed_len) || equal_pairs || fixed_pairs`),
    /// keeping Fiat-Shamir absorption `O(1)` (`32` bytes) for recursive in-circuit verification.
    pub fn digest(&self) -> [u8; 32] {
        let mut bytes = Vec::with_capacity(16 + 16 * (self.equal_words.len() + self.fixed_words.len()));
        bytes.extend_from_slice(&(self.equal_words.len() as u64).to_le_bytes());
        bytes.extend_from_slice(&(self.fixed_words.len() as u64).to_le_bytes());
        for &(wp, wq) in &self.equal_words {
            bytes.extend_from_slice(&(wp as u64).to_le_bytes());
            bytes.extend_from_slice(&(wq as u64).to_le_bytes());
        }
        for &(wp, c) in &self.fixed_words {
            bytes.extend_from_slice(&(wp as u64).to_le_bytes());
            bytes.extend_from_slice(&c.to_le_bytes());
        }
        let mut out = [0u8; 32];
        dsig_field::keccak::turboshake256(&bytes, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut out);
        out
    }

    /// Absorb the 32-byte constraint digest and draw `(e_i, tau_b)` where `e_i = eq(tau_i, i)` and `tau_b in E^6`.
    fn weights(&self, layout: &Layout, t: &mut BinTranscript) -> Result<(Vec<BinExt>, Vec<BinExt>), WiringError> {
        let num_words = layout.words();
        if self.equal_words.iter().any(|&(wp, wq)| wp >= num_words || wq >= num_words)
            || self.fixed_words.iter().any(|&(wp, _)| wp >= num_words)
        {
            return Err(WiringError::Position);
        }
        t.absorb(LABEL_WORD_WIRING, &self.digest());
        let mu = self.count().max(1).next_power_of_two().trailing_zeros() as usize;
        let tau_i = t.challenge_exts(mu);
        let tau_b = t.challenge_exts(6);
        Ok((eq_table(&tau_i), tau_b))
    }

    /// `sum_{k} e_{E + k} * mle_u64(c_k, tau_b)` computed in 64 field multiplications.
    fn target(&self, e: &[BinExt], eq_tau_b: &[BinExt]) -> BinExt {
        let base = self.equal_words.len();
        let mut bit_acc = [BinExt::ZERO; 64];
        for (k, &(_, mut c)) in self.fixed_words.iter().enumerate() {
            let ek = e[base + k];
            while c != 0 {
                let b = c.trailing_zeros() as usize;
                bit_acc[b] ^= ek;
                c &= c - 1;
            }
        }
        (0..64).fold(BinExt::ZERO, |acc, b| acc ^ (eq_tau_b[b] * bit_acc[b]))
    }
}

impl CoProver for WordWiring {
    type Proof = WordWiringProof;
    type Error = WiringError;

    fn prove(&self, table: &Bits<'_>, _rng: &mut XofRng, t: &mut BinTranscript) -> Result<(WordWiringProof, Vec<Claim>), WiringError> {
        let n = table.layout.bit_vars();
        let num_words = table.layout.words();
        let (e, tau_b) = self.weights(table.layout, t)?;
        let eq_tau_b = eq_table(&tau_b);
        let mut claim = self.target(&e, &eq_tau_b);

        // Accumulate word-level weights `W_word[w]` (`1/64` of bit-table size) and 64-element bit sum
        // `S[b] = sum_w W_word[w] * bit(words[w], b)` for the first 6 rounds.
        let mut w_word = vec![BinExt::ZERO; num_words];
        for (i, &(wp, wq)) in self.equal_words.iter().enumerate() {
            w_word[wp] ^= e[i];
            w_word[wq] ^= e[i];
        }
        let base = self.equal_words.len();
        for (k, &(wp, _)) in self.fixed_words.iter().enumerate() {
            w_word[wp] ^= e[base + k];
        }

        let mut s_bits = vec![BinExt::ZERO; 64];
        for (w_idx, &ww) in w_word.iter().enumerate() {
            if ww == BinExt::ZERO {
                continue;
            }
            let mut bits = table.words[w_idx];
            while bits != 0 {
                let b = bits.trailing_zeros() as usize;
                s_bits[b] ^= ww;
                bits &= bits - 1;
            }
        }

        let mut rounds = Vec::with_capacity(n);
        let mut point = Vec::with_capacity(n);

        // Rounds 0..6: exact rank-1 bit-within-word sumcheck over `eq_tau_b[0..64]` and `s_bits[0..64]`.
        let mut cur_eq_b = eq_tau_b;
        for _ in 0..6 {
            let [c0, c2] = pair_products_c02(&cur_eq_b, &s_bits);
            t.absorb_ext(LABEL_WORD_WIRING_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            claim = c0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            rounds.push([c0, c2]);
            point.push(r);
            cur_eq_b = fold(&cur_eq_b, r);
            s_bits = fold(&s_bits, r);
        }
        let eq_lo_scale = cur_eq_b[0];

        // Materialize `m_word[w] = mle_u64(table.words[w], point[..6])` via 8-byte LUT and scale `w_word`.
        let eq6 = eq_table(&point[..6]);
        let mut lut = [[BinExt::ZERO; 256]; 8];
        for b in 0..8 {
            for m in 1usize..256 {
                let lsb = m.trailing_zeros() as usize;
                lut[b][m] = lut[b][m & (m - 1)] ^ eq6[8 * b + lsb];
            }
        }
        let mut m_word = vec![BinExt::ZERO; num_words];
        dsig_field::par::for_each_chunk_mut(&mut m_word, 1 << 11, |off, chunk| {
            for (i, slot) in chunk.iter_mut().enumerate() {
                let w = table.words[off + i];
                if w != 0 {
                    let bytes = w.to_le_bytes();
                    let mut acc = lut[0][bytes[0] as usize];
                    for b in 1..8 {
                        acc ^= lut[b][bytes[b] as usize];
                    }
                    *slot = acc;
                }
            }
        });
        for ww in &mut w_word {
            if *ww != BinExt::ZERO {
                *ww *= eq_lo_scale;
            }
        }

        // Rounds 6..n: word-index sumcheck at 1/64 table size.
        for _ in 6..n {
            let [c0, c2] = if w_word.len() >= 1 << 12 {
                dsig_field::sumcheck::quadratic_message(&w_word, &m_word)
            } else {
                pair_products_c02(&w_word, &m_word)
            };
            t.absorb_ext(LABEL_WORD_WIRING_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            claim = c0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            rounds.push([c0, c2]);
            point.push(r);
            w_word = fold(&w_word, r);
            m_word = fold(&m_word, r);
        }
        let value = m_word[0];
        t.absorb_ext(LABEL_WORD_WIRING_VALUE, &[value]);
        Ok((WordWiringProof { rounds, value }, vec![(point, value)]))
    }
}

impl CoVerifier for WordWiring {
    type Proof = WordWiringProof;
    type Error = WiringError;

    fn verify(&self, layout: &Layout, proof: &WordWiringProof, t: &mut BinTranscript) -> Result<Vec<Claim>, WiringError> {
        let n = layout.bit_vars();
        if proof.rounds.len() != n {
            return Err(WiringError::Shape);
        }
        let (e, tau_b) = self.weights(layout, t)?;
        let eq_tau_b = eq_table(&tau_b);
        let mut claim = self.target(&e, &eq_tau_b);
        let mut point = Vec::with_capacity(n);
        for &[c0, c2] in &proof.rounds {
            t.absorb_ext(LABEL_WORD_WIRING_ROUND, &[c0, c2]);
            let r = t.challenge_ext();
            claim = c0 ^ (r * ((claim ^ c2) ^ (r * c2)));
            point.push(r);
        }
        t.absorb_ext(LABEL_WORD_WIRING_VALUE, &[proof.value]);

        let rho_lo = &point[..6];
        let rho_hi = &point[6..];
        let eq_lo_factor = eq_eval(&tau_b, rho_lo);
        let h = rho_hi.len() / 2;
        let (lo, hi) = (eq_table(&rho_hi[..h]), eq_table(&rho_hi[h..]));
        let at_word = |w: usize| lo[w & ((1 << h) - 1)] * hi[w >> h];
        let mut w_sum = BinExt::ZERO;
        for (i, &(wp, wq)) in self.equal_words.iter().enumerate() {
            w_sum ^= e[i] * (at_word(wp) ^ at_word(wq));
        }
        let base = self.equal_words.len();
        for (k, &(wp, _)) in self.fixed_words.iter().enumerate() {
            w_sum ^= e[base + k] * at_word(wp);
        }
        let w_eval = eq_lo_factor * w_sum;
        if claim != w_eval * proof.value {
            return Err(WiringError::Final);
        }
        Ok(vec![(point, proof.value)])
    }
}

/// The byte encoding shared by coprocessor proofs: `u32` little-endian counts and
/// [`BinExt::to_bytes`] elements, read back with an exact length.
///
/// A sumcheck transcript `rounds: &[Vec<BinExt>]` is `u32_le(rounds) u32_le(width)` followed by
/// `rounds * width` elements, round by round; `width` is `0` exactly when there are no rounds.
pub mod codec {
    use dsig_binfield::{BIN_EXT_BYTES, BinExt};

    #[derive(Default)]
    pub struct Writer(pub Vec<u8>);

    impl Writer {
        pub fn u32(&mut self, n: usize) {
            self.0.extend_from_slice(&u32::try_from(n).expect("count below 2^32").to_le_bytes());
        }

        pub fn ext(&mut self, e: BinExt) {
            self.0.extend_from_slice(&e.to_bytes());
        }

        pub fn exts(&mut self, es: &[BinExt]) {
            es.iter().for_each(|&e| self.ext(e));
        }

        /// Panics on rounds of unequal width, which no prover in this crate emits.
        pub fn rounds(&mut self, rounds: &[Vec<BinExt>]) {
            let width = rounds.first().map_or(0, Vec::len);
            assert!(rounds.iter().all(|r| r.len() == width), "sumcheck rounds of one width");
            self.u32(rounds.len());
            self.u32(width);
            rounds.iter().for_each(|r| self.exts(r));
        }
    }

    pub struct Reader<'a>(pub &'a [u8]);

    impl Reader<'_> {
        pub fn u32(&mut self) -> Option<usize> {
            let (head, rest) = self.0.split_first_chunk::<4>()?;
            self.0 = rest;
            Some(u32::from_le_bytes(*head) as usize)
        }

        pub fn ext(&mut self) -> Option<BinExt> {
            let (head, rest) = self.0.split_first_chunk::<BIN_EXT_BYTES>()?;
            self.0 = rest;
            Some(BinExt::from_bytes(head))
        }

        pub fn exts(&mut self, n: usize) -> Option<Vec<BinExt>> {
            if self.0.len() < n.checked_mul(BIN_EXT_BYTES)? {
                return None;
            }
            (0..n).map(|_| self.ext()).collect()
        }

        pub fn rounds(&mut self) -> Option<Vec<Vec<BinExt>>> {
            let (count, width) = (self.u32()?, self.u32()?);
            if (count == 0) != (width == 0) || self.0.len() < count.checked_mul(width)?.checked_mul(BIN_EXT_BYTES)? {
                return None;
            }
            (0..count).map(|_| self.exts(width)).collect()
        }

        /// `Some(())` iff every byte was read.
        pub fn finish(self) -> Option<()> {
            self.0.is_empty().then_some(())
        }
    }
}

// ------------------------------------------------------------------------------------------------
// Zero-knowledge mode
// ------------------------------------------------------------------------------------------------

/// The wiring of a zero-knowledge spine: the same identity, summed with a masked sumcheck over
/// the whole table (the blinding half too, where `W` is zero), so its point has a uniform top
/// coordinate and its claim is hidden by the table's blinding half
/// ([`crate::zk::Blinding::Table`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiringZk<'a>(pub &'a Wiring);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WiringZkProof {
    pub sumcheck: dsig_binfield::zk_sumcheck::ZkSumcheckProof,
    pub value: BinExt,
}

impl WiringZkProof {
    pub fn byte_len(&self) -> usize {
        self.sumcheck.byte_len() + dsig_binfield::BIN_EXT_BYTES
    }
}

/// Constraints per piece of [`WiringWeights`].
const WIRING_PIECE: usize = 1 << 14;

/// `W(x) = sum_i e_i ([x = p_i] + [x = q_i])` as word entries ([`crate::bit_stream`]) over the
/// 64 unit profiles: constraint `i` places `e_i` on bit `p mod 64` of word `p / 64` (and `q`'s).
/// The prover streams the constraint lists every round and never builds `W` per position.
struct WiringWeights<'w> {
    wiring: &'w Wiring,
    e: &'w EqWeights,
    units: Vec<[BinExt; 64]>,
}

impl<'w> WiringWeights<'w> {
    fn new(wiring: &'w Wiring, e: &'w EqWeights) -> Self {
        let units = (0..64).map(|b| core::array::from_fn(|j| BinExt::from_bit(j == b))).collect();
        Self { wiring, e, units }
    }
}

impl crate::bit_stream::WordWeights for WiringWeights<'_> {
    fn profiles(&self) -> &[[BinExt; 64]] {
        &self.units
    }

    fn pieces(&self) -> usize {
        self.wiring.count().div_ceil(WIRING_PIECE)
    }

    fn visit(&self, piece: usize, mut f: impl FnMut(usize, usize, BinExt)) {
        const CHUNK: usize = 64;
        let eq = self.wiring.equal.len();
        let range = crate::bit_stream::piece_range(piece, WIRING_PIECE, self.wiring.count());
        let mut e_buf = [BinExt::ZERO; CHUNK];
        let mut cur = range.start;
        while cur < range.end {
            let take = CHUNK.min(range.end - cur);
            self.e.fill_range(cur, &mut e_buf[..take]);
            for k in 0..take {
                let i = cur + k;
                let e = e_buf[k];
                if i < eq {
                    let (p, q) = self.wiring.equal[i];
                    f(p >> 6, p & 63, e);
                    f(q >> 6, q & 63, e);
                } else {
                    let p = self.wiring.fixed[i - eq].0;
                    f(p >> 6, p & 63, e);
                }
            }
            cur += take;
        }
    }
}

impl WiringZk<'_> {
    fn vars(layout: &Layout) -> usize {
        layout.bit_vars() + 1
    }
}

impl crate::zk::ZkCoProver for WiringZk<'_> {
    type Proof = WiringZkProof;
    type Error = WiringError;

    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>> {
        vec![vec![2; Self::vars(layout)]]
    }

    fn prove_zk(
        &self,
        table: &crate::zk::ZkBits<'_>,
        masks: &[dsig_binfield::zk_sumcheck::Char2Mask],
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<crate::zk::ZkProved<WiringZkProof>, WiringError> {
        let n = Self::vars(table.layout);
        let [mask] = masks else { return Err(WiringError::Shape) };
        t.absorb(LABEL, b"zk");
        let e = self.0.weights(table.layout, t)?;
        let target = self.0.target(&e);
        let data = table.data_words;
        let bits = crate::bit_stream::PackedBits::with_tail(data, data.len(), table.blind_prefix, 2 * data.len());
        let mut oracle = crate::bit_stream::WordStreamOracle::new(bits, WiringWeights::new(self.0, &e));
        let (sumcheck, rho) = dsig_binfield::zk_sumcheck::prove(target, &mut oracle, &vec![2; n], mask, LABEL_ROUND, t);
        let value = oracle.final_m();
        t.absorb_ext(LABEL_VALUE, &[value]);
        let queries = vec![dsig_binfield::zk_sumcheck::MaskQueries { point: rho.clone(), evals: sumcheck.mask_evals.clone() }];
        let claim = crate::zk::ZkClaim { point: rho, value, blind: crate::zk::Blinding::Table };
        Ok((WiringZkProof { sumcheck, value }, vec![claim], queries))
    }
}

impl crate::zk::ZkCoVerifier for WiringZk<'_> {
    type Proof = WiringZkProof;
    type Error = WiringError;

    fn mask_degrees(&self, layout: &Layout) -> Vec<Vec<usize>> {
        vec![vec![2; Self::vars(layout)]]
    }

    fn verify_zk(
        &self,
        layout: &Layout,
        proof: &WiringZkProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<crate::zk::ZkClaim>, Vec<dsig_binfield::zk_sumcheck::MaskQueries>), WiringError> {
        let n = Self::vars(layout);
        t.absorb(LABEL, b"zk");
        let e = self.0.weights(layout, t)?;
        let target = self.0.target(&e);
        let (rho, f_final, q) =
            dsig_binfield::zk_sumcheck::verify(target, &proof.sumcheck, &vec![2; n], LABEL_ROUND, t).ok_or(WiringError::Shape)?;
        t.absorb_ext(LABEL_VALUE, &[proof.value]);
        let w = self.0.eval_weight_at_rho(&e, &rho);
        if f_final != w * proof.value {
            return Err(WiringError::Final);
        }
        let claim = crate::zk::ZkClaim { point: rho, value: proof.value, blind: crate::zk::Blinding::Table };
        Ok((vec![claim], vec![q]))
    }
}

#[cfg(test)]
mod codec_tests {
    use super::codec::{Reader, Writer};
    use dsig_binfield::BinExt;

    #[test]
    fn rounds_are_read_back_exactly() {
        let rounds = vec![vec![BinExt::ONE, BinExt::basis(7)], vec![BinExt::basis(300), BinExt::ZERO]];
        let mut w = Writer::default();
        w.rounds(&rounds);
        w.rounds(&[]);
        let bytes = w.0;
        assert_eq!(bytes.len(), 8 + 4 * 40 + 8);
        let mut r = Reader(&bytes);
        assert_eq!(r.rounds(), Some(rounds));
        assert_eq!(r.rounds(), Some(Vec::new()));
        assert_eq!(r.finish(), Some(()));
        // Zero rounds of nonzero width, rounds of zero width, and a count past the end are refused.
        for bad in [[0u32, 2], [3, 0], [u32::MAX, u32::MAX]] {
            let b: Vec<u8> = bad.iter().flat_map(|x| x.to_le_bytes()).collect();
            assert_eq!(Reader(&b).rounds(), None, "{bad:?}");
        }
        assert_eq!(Reader(&[1, 2]).finish(), None);
    }
}

#[cfg(test)]
mod word_wiring_tests {
    use super::*;
    use crate::slab::{SlabError, SlabProver, SlabVerifier};
    use dsig_binfield::BinTarget;

    #[test]
    fn word_wiring_multi_segment_copy_constants_codec_and_tamper_rejection() {
        let layout = Layout::new(&[("seg_a", 10), ("seg_b", 11), ("seg_c", 9)]).unwrap();
        let mut rng = XofRng::from_seed([0x71; 32]);
        let mut words: Vec<u64> = (0..layout.words()).map(|_| rng.next_u64()).collect();

        let ra = layout.word_range(layout.id("seg_a").unwrap());
        let rb = layout.word_range(layout.id("seg_b").unwrap());
        let rc = layout.word_range(layout.id("seg_c").unwrap());

        let mut ww = WordWiring::new();
        // Copy a 5-word run (`BinExt` limbs) from `seg_a` to `seg_b`, plus individual word copies.
        for i in 0..5 {
            words[rb.start + 8 + i] = words[ra.start + 3 + i];
        }
        ww.equal_word_run(ra.start + 3, rb.start + 8, 5);

        words[rc.start + 7] = words[rb.start + 19];
        ww.equal_word(rb.start + 19, rc.start + 7);

        // Fix several public constant 64-bit words (including 0, u64::MAX, and arbitrary patterns).
        let fixed_vals = [0u64, u64::MAX, 0xDEAD_BEEF_CAFE_BABEu64, 0x0123_4567_89AB_CDEFu64];
        for (idx, &val) in fixed_vals.iter().enumerate() {
            words[rc.start + idx] = val;
        }
        ww.fix_words(rc.start, &fixed_vals);

        let bits_view = Bits { layout: &layout, words: &words };
        assert!(ww.holds(&bits_view));

        let mut tp = BinTranscript::new(b"test-word-wiring");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Classical128, b"ww", &mut tp).unwrap();
        let proof = sp.run(&ww, &mut rng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        // Codec roundtrip and exact byte-length enforcement.
        let encoded = proof.to_bytes();
        assert_eq!(encoded.len(), proof.wire_len());
        let decoded = WordWiringProof::from_bytes(&encoded).expect("valid WordWiringProof");
        assert_eq!(decoded, proof);
        assert!(WordWiringProof::from_bytes(&encoded[..encoded.len() - 1]).is_none());
        assert!(WordWiringProof::from_bytes(&[encoded.as_slice(), &[0]].concat()).is_none());

        let mut tv = BinTranscript::new(b"test-word-wiring");
        let mut sv =
            SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Classical128, b"ww", &mut tv).unwrap();
        sv.run(&ww, &decoded, &mut tv).unwrap();
        sv.finish(&opening.pcs, &mut tv).unwrap();

        // 1-bit tamper in a copied word must fail with `WiringError::Final`.
        let mut bad_copy = words.clone();
        bad_copy[rb.start + 10] ^= 1u64 << 43;
        assert!(!ww.holds(&Bits { layout: &layout, words: &bad_copy }));
        let mut tp_bad = BinTranscript::new(b"test-word-wiring-bad-copy");
        let mut sp_bad =
            SlabProver::commit(layout.clone(), bad_copy, BinTarget::Classical128, b"ww", &mut tp_bad).unwrap();
        let bad_proof = sp_bad.run(&ww, &mut rng, &mut tp_bad).unwrap();
        let bad_open = sp_bad.open(&mut tp_bad).unwrap();
        let mut tv_bad = BinTranscript::new(b"test-word-wiring-bad-copy");
        let mut sv_bad =
            SlabVerifier::new(layout.clone(), &bad_open.commitment, BinTarget::Classical128, b"ww", &mut tv_bad)
                .unwrap();
        assert_eq!(sv_bad.run(&ww, &bad_proof, &mut tv_bad), Err(SlabError::Coprocessor(WiringError::Final)));

        // 1-bit tamper in a fixed constant word must also fail with `WiringError::Final`.
        let mut bad_const = words.clone();
        bad_const[rc.start + 2] ^= 1u64 << 0;
        let mut tp_bad2 = BinTranscript::new(b"test-word-wiring-bad-const");
        let mut sp_bad2 =
            SlabProver::commit(layout.clone(), bad_const, BinTarget::Classical128, b"ww", &mut tp_bad2).unwrap();
        let bad_proof2 = sp_bad2.run(&ww, &mut rng, &mut tp_bad2).unwrap();
        let bad_open2 = sp_bad2.open(&mut tp_bad2).unwrap();
        let mut tv_bad2 = BinTranscript::new(b"test-word-wiring-bad-const");
        let mut sv_bad2 =
            SlabVerifier::new(layout.clone(), &bad_open2.commitment, BinTarget::Classical128, b"ww", &mut tv_bad2)
                .unwrap();
        assert_eq!(sv_bad2.run(&ww, &bad_proof2, &mut tv_bad2), Err(SlabError::Coprocessor(WiringError::Final)));

        // Out-of-bounds word index rejected with `WiringError::Position`.
        let mut oob = WordWiring::new();
        oob.equal_word(0, layout.words());
        let mut tp_oob = BinTranscript::new(b"test-word-wiring-oob");
        let mut sp_oob = SlabProver::commit(layout, words, BinTarget::Classical128, b"ww", &mut tp_oob).unwrap();
        assert_eq!(sp_oob.run(&oob, &mut rng, &mut tp_oob), Err(SlabError::Coprocessor(WiringError::Position)));
    }
}
