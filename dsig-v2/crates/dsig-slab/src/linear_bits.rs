//! Public `GF(2)` linear equations on the bits of a committed table, checked in one degree-2 sumcheck.
//!
//! [`LinearBitsCo`] is the coprocessor that ties a slab table to another proof of the same hidden
//! bits: the forms of a `GF(2^128)` MAC under challenges drawn after both commitments, and any bits
//! a statement fixes. It commits nothing and has no products, so a hiding run
//! ([`crate::zk::ZkSlabProver::run_hidden`]) costs two padded elements a round and one value. The
//! zero-knowledge passkey and the credential presentations of `panzk-passkey` use it.

use std::collections::BTreeMap;

use dsig_binfield::poly::eq_table;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::rng::XofRng;

use crate::hidden::{Algebra, Coprocessor, FieldPayload, HiddenShape, PublicHeader, Tx, verify_quad_rounds};
use crate::layout::Layout;
use crate::{Bits, Claim};

/// The degree-2 sumcheck witness of `sum_x W(x) m(x)` for a public `W` with few nonzero entries
/// (the fixed bits, claims and `MacLink` forms) and the committed logical table bits `m`.
///
/// Every round's terms vanish off the support of `W`, so while that support is small the prover
/// keeps `W` sparse and evaluates the bound `m_k(j) = sum_x eq(r_<k, x) m(j 2^k + x)` only at the
/// support's pairs, straight from the packed bits. Once that would cost more than one pass over
/// the bits it folds all of `m` to the current round in one pass and finishes densely.
struct LinearProdOracle<'a> {
    /// Logical table bits, packed (`2^n` bits, zero `b = 1` blinding half).
    bits: &'a [u64],
    /// Variables of the logical table (`layout.bit_vars()`).
    n: usize,
    /// `eq(r_0..r_{k-1}, x)` for the `k` rounds bound so far, `x` the low `k` bits.
    eq: Vec<BinExt>,
    claim: BinExt,
    last_c0: BinExt,
    last_c2: BinExt,
    phase: LinearPhase,
}

enum LinearPhase {
    /// Nonzero `(j, W_k(j))`, sorted by `j`.
    Sparse(Vec<(usize, BinExt)>),
    /// `W_k` and `m_k` in full.
    Dense { w: Vec<BinExt>, m: Vec<BinExt> },
}

impl<'a> LinearProdOracle<'a> {
    fn new(bits: &'a [u64], n: usize, w: Vec<(usize, BinExt)>, claim: BinExt) -> Self {
        debug_assert!(bits.len() << 6 >= 1 << n && w.windows(2).all(|p| p[0].0 < p[1].0));
        Self {
            bits,
            n,
            eq: vec![BinExt::ONE],
            claim,
            last_c0: BinExt::ZERO,
            last_c2: BinExt::ZERO,
            phase: LinearPhase::Sparse(w),
        }
    }

    fn bound_vars(&self) -> usize {
        self.eq.len().trailing_zeros() as usize
    }

    /// `m_k(j)` for the `k` rounds bound so far.
    fn folded_bit(&self, j: usize) -> BinExt {
        let k = self.bound_vars();
        let base = j << k;
        let mut acc = BinExt::ZERO;
        if k < 6 {
            let mut word = (self.bits[base >> 6] >> (base & 63)) & ((1u64 << (1 << k)) - 1);
            while word != 0 {
                acc ^= self.eq[word.trailing_zeros() as usize];
                word &= word - 1;
            }
        } else {
            for (wi, &word) in self.bits[base >> 6..(base >> 6) + (1 << (k - 6))].iter().enumerate() {
                let mut word = word;
                while word != 0 {
                    acc ^= self.eq[(wi << 6) | word.trailing_zeros() as usize];
                    word &= word - 1;
                }
            }
        }
        acc
    }

    /// The final value `m~(r)` after every round.
    fn value(&self) -> BinExt {
        match &self.phase {
            LinearPhase::Dense { m, .. } => m[0],
            LinearPhase::Sparse(_) => self.folded_bit(0),
        }
    }

    /// Switch to the dense phase when the sparse round would read more bits than the table has.
    fn densify_if_cheaper(&mut self) {
        let LinearPhase::Sparse(w) = &self.phase else { return };
        let k = self.bound_vars();
        let mut pairs = 0usize;
        let mut last = usize::MAX;
        for &(j, _) in w {
            if j >> 1 != last {
                pairs += 1;
                last = j >> 1;
            }
        }
        if (pairs << (k + 1)) < (1usize << self.n) {
            return;
        }
        let len = 1usize << (self.n - k);
        let mut dense_w = vec![BinExt::ZERO; len];
        for &(j, wt) in w {
            dense_w[j] = wt;
        }
        let m = dsig_field::par::map_range(len, 256, |j| self.folded_bit(j));
        self.phase = LinearPhase::Dense { w: dense_w, m };
    }

    /// Compute `[c0, c2]` of the current quadratic round polynomial `g(X) = c0 + c1 X + c2 X^2`.
    fn round_c02(&mut self) -> [BinExt; 2] {
        self.densify_if_cheaper();
        let [c0, c2] = match &self.phase {
            LinearPhase::Dense { w, m } => dsig_field::sumcheck::quadratic_message(w, m),
            LinearPhase::Sparse(w) => {
                let (mut s0, mut s2) = (BinExt::ZERO, BinExt::ZERO);
                let mut i = 0;
                while i < w.len() {
                    let pair = w[i].0 >> 1;
                    let (mut w0, mut w1) = (BinExt::ZERO, BinExt::ZERO);
                    while i < w.len() && w[i].0 >> 1 == pair {
                        if w[i].0 & 1 == 0 { w0 = w[i].1 } else { w1 = w[i].1 }
                        i += 1;
                    }
                    let (m0, m1) = (self.folded_bit(2 * pair), self.folded_bit(2 * pair + 1));
                    if w0 != BinExt::ZERO && m0 != BinExt::ZERO {
                        s0 ^= w0 * m0;
                    }
                    let dw = w0 ^ w1;
                    let dm = m0 ^ m1;
                    if dw != BinExt::ZERO && dm != BinExt::ZERO {
                        s2 ^= dw * dm;
                    }
                }
                [s0, s2]
            }
        };
        self.last_c0 = c0;
        self.last_c2 = c2;
        [c0, c2]
    }

    fn bind(&mut self, r: BinExt) {
        self.claim = self.last_c0 ^ (r * ((self.claim ^ self.last_c2) ^ (r * self.last_c2)));
        match &mut self.phase {
            LinearPhase::Dense { w, m } => {
                *w = dsig_field::poly::fold(w, r);
                *m = dsig_field::poly::fold(m, r);
            }
            LinearPhase::Sparse(w) => {
                let mut out: Vec<(usize, BinExt)> = Vec::with_capacity(w.len());
                let mut i = 0;
                while i < w.len() {
                    let pair = w[i].0 >> 1;
                    let (mut w0, mut w1) = (BinExt::ZERO, BinExt::ZERO);
                    while i < w.len() && w[i].0 >> 1 == pair {
                        if w[i].0 & 1 == 0 { w0 = w[i].1 } else { w1 = w[i].1 }
                        i += 1;
                    }
                    let folded = w0 ^ (r * (w0 ^ w1));
                    if folded != BinExt::ZERO {
                        out.push((pair, folded));
                    }
                }
                *w = out;
                let not_r = BinExt::ONE ^ r;
                let mut eq = Vec::with_capacity(2 * self.eq.len());
                eq.extend(self.eq.iter().map(|&e| e * not_r));
                eq.extend(self.eq.iter().map(|&e| e * r));
                self.eq = eq;
            }
        }
    }
}

/// Checks arbitrary public `GF(2)` linear equations `L_i(w) = target_i` (combining fixed statement
/// bits, output claims, and `GF(2^128)` MAC forms) in one degree-2 sumcheck.
pub struct LinearBitsCo {
    /// Transcript labels of the header, the round messages and the final value.
    pub labels: [&'static [u8]; 3],
    /// Table bit positions of `(wire_pos, bit_value)` constants.
    pub fixed: Vec<(usize, bool)>,
    /// General `GF(2)` linear forms `(table_positions, const_rhs)` where `XOR_{p in pos} m[p] == rhs`.
    pub forms: Vec<(Vec<usize>, bool)>,
    /// Words absorbed before the batch weights are drawn: what the forms depend on (a link's
    /// challenge and its revealed MACs), one `absorb_words` per entry.
    pub header: Vec<Vec<u64>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LinearCoError {
    Shape,
    Final,
}

impl LinearBitsCo {
    /// The bank slots a hiding run on `layout` uses, whatever the equations are.
    #[inline]
    pub fn hidden_shape_for(layout: &Layout) -> HiddenShape {
        HiddenShape { sends: 2 * layout.bit_vars() + 1, products: 0 }
    }

    /// Accumulate sparse per-position weights `pos -> BinExt` and target scalar from the public header.
    fn sparse_weights(&self, h: &mut PublicHeader<'_>) -> (BTreeMap<usize, BinExt>, BinExt) {
        for words in &self.header {
            h.absorb_words(self.labels[0], words);
        }
        let total_eqs = self.fixed.len() + self.forms.len();
        let e = h.draw_challenges(total_eqs);
        let mut pos_w: BTreeMap<usize, BinExt> = BTreeMap::new();
        let mut target = BinExt::ZERO;
        for (i, &(pos, rhs)) in self.fixed.iter().enumerate() {
            let ei = e[i];
            *pos_w.entry(pos).or_insert(BinExt::ZERO) ^= ei;
            if rhs {
                target ^= ei;
            }
        }
        let off = self.fixed.len();
        for (j, (positions, rhs)) in self.forms.iter().enumerate() {
            let ej = e[off + j];
            for &pos in positions {
                *pos_w.entry(pos).or_insert(BinExt::ZERO) ^= ej;
            }
            if *rhs {
                target ^= ej;
            }
        }
        (pos_w, target)
    }
}

impl Coprocessor for LinearBitsCo {
    type Proof = FieldPayload;
    type Error = LinearCoError;

    fn hidden_shape(&self, layout: &Layout) -> HiddenShape {
        Self::hidden_shape_for(layout)
    }

    fn prove_in(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        tx: &mut Tx<'_>,
    ) -> Result<(FieldPayload, Vec<Claim>), LinearCoError> {
        let n = table.layout.bit_vars();
        let (pos_w, target) = tx.bind_public_header(|h| self.sparse_weights(h));
        let limit = 1usize << n;
        if pos_w.keys().next_back().is_some_and(|&pos| pos >= limit) {
            return Err(LinearCoError::Shape);
        }
        let w: Vec<(usize, BinExt)> = pos_w.into_iter().filter(|&(_, wt)| wt != BinExt::ZERO).collect();
        let mut oracle = LinearProdOracle::new(table.words, n, w, target);
        let mut elems = Vec::with_capacity(2 * n + 1);
        let mut rho = Vec::with_capacity(n);
        for _ in 0..n {
            let msg = oracle.round_c02();
            let sent = tx.send_pair(self.labels[1], msg);
            elems.extend_from_slice(&sent);
            let r = tx.draw_challenge();
            oracle.bind(r);
            rho.push(r);
        }
        let value = oracle.value();
        let sent_val = tx.send(self.labels[2], &[value])[0];
        elems.push(sent_val);
        Ok((FieldPayload::new(elems), vec![(rho, value)]))
    }

    fn verify_in<A: Algebra>(
        &self,
        layout: &Layout,
        proof: &FieldPayload,
        a: &mut A,
        t: &mut BinTranscript,
    ) -> Result<Vec<(Vec<BinExt>, A::V)>, LinearCoError> {
        let n = layout.bit_vars();
        let elems = proof.as_slice();
        if elems.len() != 2 * n + 1 {
            return Err(LinearCoError::Shape);
        }
        let (pos_w, target) = self.sparse_weights(&mut PublicHeader::new(t));
        let rounds: Vec<[BinExt; 2]> = elems[..2 * n].chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        let (rho, f_final) =
            verify_quad_rounds(a, t, self.labels[1], A::V::from(target), &rounds, n)
                .ok_or(LinearCoError::Shape)?;
        let value = a.recv(t, self.labels[2], &elems[2 * n..2 * n + 1])[0].clone();

        // Evaluate `W~(rho)` in `O(|pos_w|)` using factored `eq_table` (`<= 1,600` distinct positions).
        let h = n / 2;
        let (lo, hi) = (eq_table(&rho[..h]), eq_table(&rho[h..]));
        let lo_mask = (1usize << h) - 1;
        let limit = 1usize << n;
        let mut w_eval = BinExt::ZERO;
        for (&pos, &wt) in &pos_w {
            if pos >= limit {
                return Err(LinearCoError::Shape);
            }
            w_eval ^= wt * (lo[pos & lo_mask] * hi[pos >> h]);
        }
        if !a.zero(f_final + value.clone() * w_eval) {
            return Err(LinearCoError::Final);
        }
        Ok(vec![(rho, value)])
    }
}
