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

use dsig_binfield::poly::{eq_table, fold};
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;

use crate::layout::Layout;
use crate::spine::{Claim, CoProver, CoVerifier, Bits};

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

impl Wiring {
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
    fn weights(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Vec<BinExt>, WiringError> {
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
        let mu = self.count().max(1).next_power_of_two().trailing_zeros() as usize;
        Ok(eq_table(&t.challenge_exts(mu)))
    }

    /// `sum_{constants with c_i = 1} e_i`.
    fn target(&self, e: &[BinExt]) -> BinExt {
        let base = self.equal.len();
        self.fixed.iter().enumerate().filter(|(_, (_, c))| *c).fold(BinExt::ZERO, |acc, (k, _)| acc ^ e[base + k])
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
            w[p] ^= e[i];
            w[q] ^= e[i];
        }
        for (k, &(p, _)) in self.fixed.iter().enumerate() {
            w[p] ^= e[self.equal.len() + k];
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
            let (mut c0, mut c2) = (BinExt::ZERO, BinExt::ZERO);
            for (wp, mp) in w.chunks_exact(2).zip(m.chunks_exact(2)) {
                c0 ^= wp[0] * mp[0];
                c2 ^= (wp[0] ^ wp[1]) * (mp[0] ^ mp[1]);
            }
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
        // `eq(rho, p)` as a product of two half-table entries.
        let h = n / 2;
        let (lo, hi) = (eq_table(&point[..h]), eq_table(&point[h..]));
        let at = |p: usize| lo[p & ((1 << h) - 1)] * hi[p >> h];
        let mut w = BinExt::ZERO;
        for (i, &(p, q)) in self.equal.iter().enumerate() {
            w ^= e[i] * (at(p) ^ at(q));
        }
        for (k, &(p, _)) in self.fixed.iter().enumerate() {
            w ^= e[self.equal.len() + k] * at(p);
        }
        if claim != w * proof.value {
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
        let mut w = vec![BinExt::ZERO; 1 << n];
        for (i, &(p, q)) in self.0.equal.iter().enumerate() {
            w[p] ^= e[i];
            w[q] ^= e[i];
        }
        for (k, &(p, _)) in self.0.fixed.iter().enumerate() {
            w[p] ^= e[self.0.equal.len() + k];
        }
        let m: Vec<BinExt> = (0..1usize << n).map(|x| BinExt::from_bit(table.bit(x))).collect();
        let f = |v: &[BinExt]| v[0] * v[1];
        let mut oracle = crate::circuit::TableOracle::new(vec![w, m], target, &f);
        let (sumcheck, rho) = dsig_binfield::zk_sumcheck::prove(target, &mut oracle, &vec![2; n], mask, LABEL_ROUND, t);
        let value = oracle.tables[1][0];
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
        let h = n / 2;
        let (lo, hi) = (eq_table(&rho[..h]), eq_table(&rho[h..]));
        let at = |p: usize| lo[p & ((1 << h) - 1)] * hi[p >> h];
        let mut w = BinExt::ZERO;
        for (i, &(p, q)) in self.0.equal.iter().enumerate() {
            w ^= e[i] * (at(p) ^ at(q));
        }
        for (k, &(p, _)) in self.0.fixed.iter().enumerate() {
            w ^= e[self.0.equal.len() + k] * at(p);
        }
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
