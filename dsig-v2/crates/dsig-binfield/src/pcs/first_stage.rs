//! The first stage of the opening's sum-check, read off per-block tensors instead of a weight table
//! the size of the commitment (the ring switch of Flock, arXiv 2607.27491, and of its reference code
//! `p3_sumcheck::ring_switch::bits::deferred`, carried over to the affine combiner).
//!
//! # What the dense prover computes
//!
//! The sum-check proves `<p, W> = sigma` over the `n = word_vars` coefficient variables, `p` the
//! committed `GF(2^64)` novel-basis coefficients and `W(c) = phi(sum_i eta^i z_i^c)`, `phi` the
//! `F_2`-linear ring-switching map ([`super::PhiLut`]). Writing `W` costs a 320-bit product and a
//! `320 x 320` bit map per coefficient, and each of the first stage's `k` rounds then reads and folds
//! both tables at full size.
//!
//! # What is computed here instead
//!
//! Split a coefficient index `c = (h, b)`, `b` its low `k` bits (the stage's variables, bound first)
//! and `h` the rest. The level-`j` tables (after `j` rounds) are local linear images of each block
//! `h`: `p_j(h, .) = F_j p(h, .) + [entry 0] delta_j(h)` and `W_j(h, .) = G_j W(h, .)`, with `F_j`,
//! `G_j` small matrices of challenges. Every message term is then
//!
//! ```text
//!     sum_h (a . p(h, .)) (c . W(h, .)) = a^T Gamma c,      Gamma[b][b'] = sum_h p(h, b) W(h, b')
//! ```
//!
//! and `Gamma` needs no table of `W`: with `s_{b,u} = sum_h bit_u(p(h, b)) z_hi^h` (the lane
//! values of block position `b`, one pass over the words, which also gives the lanes the transcript
//! absorbs), `Gamma[b][b'] = sum_i sum_u X^u phi(eta^i z_lo^b' s_{b,u})`: `p(h, b) phi(y)` is the
//! ring-switching contraction of `p(h, b) (x) y` and is additive in it.
//!
//! The affine combiner's `low(Y p_o)` reads across blocks only at a block's first pair (the
//! global pair `x = h 2^(k-j-1)`), where it is `tau_j(h) = A (L_j(h - 1) + L_j(h | (2^tz(h) - 1)))`,
//! `L_j(g)` block `g`'s last level-`j` entry (local: only entry 0 of a block ever takes a term from
//! another block, and `low(Y p_o)` reads odd entries only). Its message terms are
//! `sum_h tau_j(h) (c . W(h, .))`, read the same way from the lanes of `tau_j` over `z_hi`
//! (`2^(n-k)` rows); its term in the folded table accumulates in `delta_j = sum_{j'<j} beta_j' tau_j'`.
//!
//! After the stage the folded tables are written once at `2^(n-k)`: `p_k(h) = F_k p(h, .) +
//! delta_k(h)` and `W_k(h) = sum_i psi_i(z_hi^h)`, `psi_i = sum_b G_k[b] phi(eta^i z_lo^b .)` one more
//! `F_2`-linear map. A word claim's weight, a sum of point weights taken down the cube, joins
//! `Gamma`, the first-pair terms and `W_k` from its terms and the blocks they reach
//! ([`WordStage`]). The transcript, every message and the proof are those of the dense prover
//! (`super::first_round` and `super::fold_round`), which a test checks byte for byte.
//!
//! Only three kinds of pass read the committed words: the block lanes, a row of the stage's fold
//! matrix dotted with each block, and the folded table's dots. They are the [`StageCoeffs`] of
//! the prover state, so a state whose words live on a device runs them there and this module's
//! algebra, on tables of `2^(n-k)` entries, as it is.

use super::{
    BinExt, ChallengeField, BinTranscript, GF2_64, OpeningCoins, PhiLut, RoundMessage, StreamingEq, WordClaim, block_message, dot, dot_gf64,
    extract_bits, fold_challenge, lane_evals_by, lane_evals_multi, mul_add_slice, par, scale_slice, times_y_odd_ext, xor_messages,
};

/// The passes of the first stage over the committed coefficients `p` (`2^n` `GF(2^64)` words),
/// an index split `c = (h, b)` with `b` its low `k` bits. A prover state runs them where its
/// words are: the CPU on the slice, a GPU state in device memory.
pub trait StageCoeffs<E: ChallengeField = BinExt> {
    /// `2^n`, the number of words.
    fn words(&self) -> usize;
    /// The block lanes `lanes[b][u] = sum_h bit_u(p(h, b)) hi(h)` for each `b < 2^k`, `hi` the
    /// weights of the `2^(n-k)` blocks.
    fn banks(&self, hi: &StreamingEq<E>, k: usize) -> Vec<[E; 64]>;
    /// [`Self::banks`] for several weights (`out[i]` under `his[i]`), in one pass where the
    /// state can share it.
    fn banks_many(&self, his: &[&StreamingEq<E>], k: usize) -> Vec<Vec<[E; 64]>> {
        his.iter().map(|hi| self.banks(hi, k)).collect()
    }
    /// `out[h] = sum_(from <= b < 2^k) row[b] p(h, b)` for each block `h` (`row.len() = 2^k`).
    fn block_dots(&self, row: &[E], from: usize, k: usize) -> Vec<E>;
    /// The words of the blocks `h <= mask_hi` (every set bit of `h` set in `mask_hi`), in
    /// increasing order of `h`: what [`WordStage::new`] reads for a word claim.
    fn gather_blocks(&self, mask_hi: usize, k: usize) -> Vec<GF2_64>;
}

impl<E: ChallengeField> StageCoeffs<E> for [GF2_64] {
    fn words(&self) -> usize {
        self.len()
    }

    fn banks(&self, hi: &StreamingEq<E>, k: usize) -> Vec<[E; 64]> {
        lane_evals_by(self.len() >> k, 1 << k, |c| self[c].0, hi)
    }

    fn banks_many(&self, his: &[&StreamingEq<E>], k: usize) -> Vec<Vec<[E; 64]>> {
        lane_evals_multi(self.len() >> k, 1 << k, |c| self[c].0, his)
    }

    fn block_dots(&self, row: &[E], from: usize, k: usize) -> Vec<E> {
        let kk = 1usize << k;
        let h_len = self.len() >> k;
        dsig_field::traffic::stream(h_len * (kk - from) * core::mem::size_of::<GF2_64>(), h_len * core::mem::size_of::<E>());
        par::fill_vec(h_len, E::ZERO, 1 << 10, |off, part| {
            for (i, o) in part.iter_mut().enumerate() {
                let at = (off + i) * kk;
                *o = dot_gf64(&row[from..], &self[at + from..at + kk]);
            }
        })
    }

    fn gather_blocks(&self, mask_hi: usize, k: usize) -> Vec<GF2_64> {
        let kk = 1usize << k;
        let mut rows = Vec::with_capacity(kk << mask_hi.count_ones());
        dsig_field::traffic::stream(rows.capacity() * core::mem::size_of::<GF2_64>(), rows.capacity() * core::mem::size_of::<GF2_64>());
        for h in submasks(mask_hi) {
            rows.extend_from_slice(&self[h * kk..(h + 1) * kk]);
        }
        rows
    }
}

/// One claim's per-block lanes: `lanes[b][u] = sum_h bit_u(p(h, b)) z_hi^h`, the monomials
/// `lo[b] = z_lo^b` of the stage's variables and the streaming monomials of the rest.
pub struct ClaimBanks<E = BinExt> {
    lanes: Vec<[E; 64]>,
    lo: Vec<E>,
    hi: StreamingEq<E>,
}

impl<E: ChallengeField> ClaimBanks<E> {
    /// The banks of the claim at `z` (`z[..6]` the bit variables) on the coefficients `coeffs`, the
    /// stage binding `k` variables; one pass over the words.
    pub fn new<C: StageCoeffs<E> + ?Sized>(coeffs: &C, z: &[E], k: usize) -> Self {
        let hi = StreamingEq::new_monomial(&z[6 + k..]);
        let lanes = coeffs.banks(&hi, k);
        Self { lanes, lo: crate::poly::monomial_table(&z[6..6 + k]), hi }
    }

    /// [`Self::new`] for several claims at once: one pass over the words for all of them
    /// ([`StageCoeffs::banks_many`]).
    pub fn many<C: StageCoeffs<E> + ?Sized>(coeffs: &C, zs: &[&[E]], k: usize) -> Vec<Self> {
        let his: Vec<StreamingEq<E>> = zs.iter().map(|z| StreamingEq::new_monomial(&z[6 + k..])).collect();
        let refs: Vec<&StreamingEq<E>> = his.iter().collect();
        let lanes = if zs.is_empty() { Vec::new() } else { coeffs.banks_many(&refs, k) };
        zs.iter()
            .zip(his)
            .zip(lanes)
            .map(|((z, hi), lanes)| Self { lanes, lo: crate::poly::monomial_table(&z[6..6 + k]), hi })
            .collect()
    }

    /// The lanes the transcript absorbs: `s_u = sum_b z_lo^b lanes[b][u]`.
    pub fn lanes(&self) -> [E; 64] {
        let mut s = [E::ZERO; 64];
        for (l, &z) in self.lanes.iter().zip(&self.lo) {
            mul_add_slice(z, l, &mut s);
        }
        s
    }
}

/// `sum_u X^u phi(e lanes[u])`: the ring-switching contraction of `sum_u X^u (x) e lanes[u]`; for
/// the lanes of a table at a point `z`, the table's inner product with the weight `phi(e z^.)`.
pub(crate) fn contract<E: ChallengeField>(lanes: &[E; 64], e: E, phi: &PhiLut<E>) -> E {
    // The 64 products in one slice kernel and their images in the map's 8-wide batches.
    let mut prods = [E::ZERO; 64];
    scale_slice(e, lanes, &mut prods);
    let mut images = [E::ZERO; 64];
    phi.apply_xor_slice(&prods, &mut images);
    let mut acc = E::ZERO;
    for u in (0..64).rev() {
        acc = acc.mul_x() ^ images[u];
    }
    acc
}

/// The submasks of `mask` in increasing order.
fn submasks(mask: usize) -> impl Iterator<Item = usize> {
    let mut next = Some(0usize);
    core::iter::from_fn(move || {
        let sub = next?;
        next = (sub != mask).then(|| sub.wrapping_sub(mask) & mask);
        Some(sub)
    })
}

/// The sums over a cube of `bits` variables of rows of `width` entries, in place: with `down`,
/// row `y` becomes the sum of the rows `x <= y` (every set bit of `x` set in `y`); without, of the
/// rows `x >= y`.
fn cube_sums<T: Copy + Send + Sync + core::ops::BitXorAssign>(v: &mut [T], width: usize, bits: usize, down: bool) {
    debug_assert_eq!(v.len(), width << bits);
    for t in 0..bits {
        let half = width << t;
        for pair in v.chunks_exact_mut(2 * half) {
            let (lo, hi) = pair.split_at_mut(half);
            let (src, dst): (&[T], &mut [T]) = if down { (lo, hi) } else { (hi, lo) };
            par::for_each_chunk_mut(dst, 1 << 14, |off, part| {
                for (x, &y) in part.iter_mut().zip(&src[off..]) {
                    *x ^= y;
                }
            });
        }
    }
}

/// A word claim's part of the stage. Its weight on the coefficients is
/// `V(c) = sum_{j : word_j >= c} weight_j` ([`WordClaim`]; `scale` is in the weights), zero off
/// the blocks `h <= mask_hi`, `mask_hi` the union of the terms' block indices. It is never a
/// table: with `Z[y][b] = sum_{h <= y} p(h, b)` (the blocks' words summed down the cube of
/// `mask_hi`),
///
/// ```text
///     sum_h p(h, b) V(h, b') = sum_j weight_j [b' <= lo_j] Z[hi_j][b]
/// ```
///
/// and likewise with a column `tau` in place of `p` ([`Self::column`]) and for the folded weight
/// ([`Self::add_weight`]): sums down a cube, one product a term, sums up a cube.
pub struct WordStage<E = BinExt> {
    k: usize,
    mask_hi: usize,
    /// Per term: its block's rank among the blocks `h <= mask_hi`, its position in the block,
    /// its scaled weight.
    terms: Vec<(usize, usize, E)>,
    /// `gamma[b][b'] = sum_h p(h, b) V(h, b')`, row-major.
    gamma: Vec<E>,
}

impl<E: ChallengeField> WordStage<E> {
    /// The union of the block indices of `claim`'s terms, the stage binding `k` variables.
    pub fn block_mask(claim: &WordClaim<E>, k: usize) -> usize {
        claim.terms.iter().fold(0, |m, &(i, _)| m | (i >> k))
    }

    /// The claim's part, its weights times `scale`, from `rows`, the words of the blocks
    /// `h <= Self::block_mask(claim, k)` in increasing order ([`StageCoeffs::gather_blocks`]).
    pub fn new(claim: &WordClaim<E>, scale: E, k: usize, mut rows: Vec<GF2_64>) -> Self {
        let kk = 1usize << k;
        let mask_hi = Self::block_mask(claim, k);
        let ph = mask_hi.count_ones() as usize;
        assert_eq!(rows.len(), kk << ph, "the words of every block under the mask");
        let terms: Vec<(usize, usize, E)> =
            claim.terms.iter().map(|&(i, w)| (extract_bits(i >> k, mask_hi), i & (kk - 1), scale * w)).collect();
        cube_sums(&mut rows, kk, ph, true);
        // Row b of gamma, the rows in parallel: one product a term.
        let gamma = par::map_range(kk, 1, |b| {
            let mut row = vec![E::ZERO; kk];
            for &(rank, lo, w) in &terms {
                let z = rows[rank * kk + b];
                if z != GF2_64::ZERO {
                    row[lo] ^= w.mul_gf64(z);
                }
            }
            cube_sums(&mut row, 1, k, false);
            row
        })
        .concat();
        Self { k, mask_hi, terms, gamma }
    }

    /// The blocks a column is read at ([`Self::column`]): `h <= mask_hi`, in increasing order.
    fn blocks(&self) -> Vec<usize> {
        submasks(self.mask_hi).collect()
    }

    /// `out[b'] = sum_h tau[h] V(h, b')`, from `z`, `tau` at [`Self::blocks`].
    fn column(&self, mut z: Vec<E>) -> Vec<E> {
        cube_sums(&mut z, 1, self.mask_hi.count_ones() as usize, true);
        let mut out = vec![E::ZERO; 1 << self.k];
        for &(rank, lo, w) in &self.terms {
            out[lo] ^= w * z[rank];
        }
        cube_sums(&mut out, 1, self.k, false);
        out
    }

    /// `(h, sum_b' g[b'] V(h, b'))` for the blocks `h` the weight reaches.
    fn weight(&self, g: &[E]) -> Vec<(usize, E)> {
        let mut down = g.to_vec();
        cube_sums(&mut down, 1, self.k, true);
        let mut m = vec![E::ZERO; 1 << self.mask_hi.count_ones()];
        for &(rank, lo, wt) in &self.terms {
            m[rank] ^= wt * down[lo];
        }
        cube_sums(&mut m, 1, self.mask_hi.count_ones() as usize, false);
        submasks(self.mask_hi).zip(m).collect()
    }
}

/// `a^T m c` for a `K x K` row-major `m`.
fn bilinear<E: ChallengeField>(a: &[E], m: &[E], c: &[E]) -> E {
    let kk = a.len();
    let mut acc = E::ZERO;
    for (b, &ab) in a.iter().enumerate() {
        if ab != E::ZERO {
            acc ^= ab * dot(&m[b * kk..(b + 1) * kk], c);
        }
    }
    acc
}

fn add<E: ChallengeField>(a: &[E], b: &[E]) -> Vec<E> {
    a.iter().zip(b).map(|(&x, &y)| x ^ y).collect()
}

/// `a + s b`.
fn add_scaled<E: ChallengeField>(a: &[E], s: E, b: &[E]) -> Vec<E> {
    a.iter().zip(b).map(|(&x, &y)| x ^ s * y).collect()
}

/// The round after the stage, whose message is read off the folded tables.
pub enum After<'a> {
    Fold(&'a [GF2_64]),
    Tail,
    End,
}

/// What the stage leaves: the folded tables (where the [`StageColumns`] keep them), the next
/// round's message, the stage's coins and the fold's running high coefficient.
pub struct Stage<T, E = BinExt> {
    pub tables: T,
    pub msg: RoundMessage<E>,
    pub coins: Vec<(E, E)>,
    pub high: E,
}

/// A claim's weight in the stage: its block lanes on each table (in the order of
/// [`StageColumns::factors`], all at the claim's point), the power of `eta` inside the
/// ring-switching map and a factor outside it (`gamma^i` in a forest of tables; one for the
/// opening of one table).
pub struct StageClaim<'a, E = BinExt> {
    pub banks: &'a [ClaimBanks<E>],
    pub ep: E,
    pub outside: E,
}

/// One round's column `tau` ([`StageColumns::column`]): the last block value `l[2^(n-k) - 1]`,
/// per claim the contractions of the lanes of `tau`'s five limbs over its block weights by its
/// scalars (`limbs[c][l K + b'] = contract(lanes_l, es[c][b'])`), and `tau` at the blocks asked
/// for.
pub struct Column<E = BinExt> {
    pub last: E,
    pub limbs: Vec<Vec<E>>,
    pub at: Vec<E>,
}

/// The stage's work on tables of `2^(n-k)` entries, one per block, over the combination
/// `p = sum_i factors[i] p_i` of one or more committed tables: the column each round reads, the
/// correction it folds in, and the folded tables. A prover state runs it where its words are
/// ([`HostColumns`] on the host); [`run`] keeps the `2^k`-sized algebra.
pub trait StageColumns<E: ChallengeField = BinExt> {
    /// Where the folded coefficients and weight end up.
    type Tables;
    /// The tables' factors.
    fn factors(&self) -> &[E];
    /// Round `j`'s column: `l[h] = sum_(from <= b) last[b] p(h, b)` and from it
    /// `tau[h] = A (l[h - 1] + l[h | (2^r - 1)])`, `r` the trailing zeros of `h` and `A` the
    /// scale `sc[lg_pairs + r]` (none at `lg_pairs + r = 0`; `tau[0] = 0`), kept for
    /// [`Self::fold`]; the lanes of `tau`'s limbs over each of `his`, contracted by the scalars
    /// `es` of the same claim ([`Self::contracts`]), and `tau` at `at`.
    #[allow(clippy::too_many_arguments)]
    fn column(
        &mut self,
        last: &[E],
        from: usize,
        sc: &[GF2_64],
        lg_pairs: usize,
        his: &[&StreamingEq<E>],
        es: &[&[E]],
        phi: &PhiLut<E>,
        pows: &E::Bits<E>,
        at: &[usize],
    ) -> Column<E>;
    /// `delta += beta tau` for the last column's `tau`.
    fn fold(&mut self, beta: E);
    /// The folded coefficients `sum_b fk[b] p(h, b) + delta[h]`, the folded weight
    /// `sum_c psi_c(hi_c(h))` (`psis[c]` the images of the basis, `hi_c` its block weights) plus
    /// `adds`, and the message of the round `after`.
    fn finish(self, fk: &[E], psis: &[(E::Bits<E>, &StreamingEq<E>)], adds: &[(usize, E)], after: After<'_>) -> (RoundMessage<E>, Self::Tables);
    /// `out[a |es| + b] = contract(lanes[a], es[b])` ([`contract`]), `phi` the ring-switching map
    /// with the images `pows`: Gamma and each round's `Y` are these.
    fn contracts(&self, lanes: &[[E; 64]], es: &[E], phi: &PhiLut<E>, _pows: &E::Bits<E>) -> Vec<E> {
        let nb = es.len();
        par::map_range(lanes.len() * nb, 1, |ab| contract(&lanes[ab / nb], es[ab % nb], phi))
    }
    /// [`Self::contracts`] of each `(lanes, es)`, in one pass where the state can share it.
    fn contracts_many(&self, items: &[(&[[E; 64]], &[E])], phi: &PhiLut<E>, pows: &E::Bits<E>) -> Vec<Vec<E>> {
        items.iter().map(|(lanes, es)| self.contracts(lanes, es, phi, pows)).collect()
    }
}

/// [`StageColumns`] on the host, the tables' passes through their [`StageCoeffs`].
pub struct HostColumns<'a, C: StageCoeffs<E> + ?Sized, E: ChallengeField = BinExt> {
    tables: Vec<&'a C>,
    factors: Vec<E>,
    k: usize,
    tau: Vec<E>,
    delta: Vec<E>,
}

impl<'a, C: StageCoeffs<E> + ?Sized, E: ChallengeField> HostColumns<'a, C, E> {
    /// The combination `sum_i factors[i] tables[i]`, the stage binding `k` variables.
    pub fn new(tables: Vec<&'a C>, factors: Vec<E>, k: usize) -> Self {
        assert!(!tables.is_empty() && tables.len() == factors.len(), "one factor a table");
        let h_len = tables[0].words() >> k;
        assert!(tables.iter().all(|c| c.words() >> k == h_len), "tables of one size");
        Self { tables, factors, k, tau: vec![E::ZERO; h_len], delta: vec![E::ZERO; h_len] }
    }

    /// `sum_i factors[i] block_dots_i(row, from)`.
    fn dots(&self, row: &[E], from: usize) -> Vec<E> {
        let mut acc: Option<Vec<E>> = None;
        for (c, &e) in self.tables.iter().zip(&self.factors) {
            let d = c.block_dots(row, from, self.k);
            match &mut acc {
                None if e == E::ONE => acc = Some(d),
                None => acc = Some(d.iter().map(|&x| e * x).collect()),
                Some(a) => mul_add_slice(e, &d, a),
            }
        }
        acc.expect("one table at least")
    }
}

impl<C: StageCoeffs<E> + ?Sized, E: ChallengeField> StageColumns<E> for HostColumns<'_, C, E> {
    type Tables = (Vec<E>, Vec<E>);

    fn factors(&self) -> &[E] {
        &self.factors
    }

    fn column(
        &mut self,
        last: &[E],
        from: usize,
        sc: &[GF2_64],
        lg_pairs: usize,
        his: &[&StreamingEq<E>],
        es: &[&[E]],
        phi: &PhiLut<E>,
        pows: &E::Bits<E>,
        at: &[usize],
    ) -> Column<E> {
        let l_tab = self.dots(last, from);
        let h_len = l_tab.len();
        self.tau = par::fill_vec(h_len, E::ZERO, 1 << 10, |off, part| {
            for (i, o) in part.iter_mut().enumerate() {
                let h = off + i;
                if h == 0 {
                    continue;
                }
                let r = h.trailing_zeros() as usize;
                let s = l_tab[h - 1] ^ l_tab[h | ((1 << r) - 1)];
                let rr = lg_pairs + r;
                *o = if rr == 0 { s } else { s.mul_gf64(sc[rr]) };
            }
        });
        let tau = &self.tau;
        let lanes = if his.is_empty() { Vec::new() } else { lane_evals_multi(h_len, E::WORDS, |w| tau[w / E::WORDS].words()[w % E::WORDS].0, his) };
        let limbs = lanes.iter().zip(es).map(|(tl, e)| self.contracts(tl, e, phi, pows)).collect();
        Column { last: l_tab[h_len - 1], limbs, at: at.iter().map(|&h| tau[h]).collect() }
    }

    fn fold(&mut self, beta: E) {
        let tau = &self.tau;
        par::for_each_chunk_mut(&mut self.delta, 1 << 12, |off, part| mul_add_slice(beta, &tau[off..off + part.len()], part));
    }

    fn finish(self, fk: &[E], psis: &[(E::Bits<E>, &StreamingEq<E>)], adds: &[(usize, E)], after: After<'_>) -> (RoundMessage<E>, Self::Tables) {
        let mut p = self.dots(fk, 0);
        let delta = &self.delta;
        par::for_each_chunk_mut(&mut p, 1 << 14, |off, part| {
            part.iter_mut().zip(&delta[off..]).for_each(|(x, &d)| *x ^= d);
        });
        let h_len = p.len();
        dsig_field::traffic::stream(0, h_len * core::mem::size_of::<E>());
        let luts: Vec<(PhiLut<E>, &StreamingEq<E>)> = psis.iter().map(|(images, hi)| (PhiLut::new(images), *hi)).collect();
        // The block weights of a claim are its low table times one scale per run of that length. A
        // claim on one segment of the table has coordinates that are zero, and with them most of
        // its scales: those runs take nothing from it.
        let run = psis.first().map_or(1, |(_, hi)| hi.lo_len());
        let mut w = par::fill_vec_aligned(h_len, E::ZERO, run, (1usize << 10).div_ceil(run), |off, part| {
            let mut u = vec![E::ZERO; run];
            for (r, out) in part.chunks_mut(run).enumerate() {
                for (psi, hi) in &luts {
                    let scale = hi.block_scale(off / run + r);
                    if scale != E::ZERO {
                        scale_slice(scale, hi.lo_table(), &mut u);
                        psi.apply_xor_slice(&u, out);
                    }
                }
            }
        });
        for &(h, v) in adds {
            w[h] ^= v;
        }
        let msg = match after {
            After::Fold(next) => table_message(&p, &w, Some(next)),
            After::Tail => table_message(&p, &w, None),
            After::End => ([E::ZERO; 2], [E::ZERO; 2]),
        };
        (msg, (p, w))
    }
}

/// `x` times `s`, without a product when `s` is one.
fn scaled<E: ChallengeField>(s: E, x: E) -> E {
    if s == E::ONE { x } else { s * x }
}

/// Run the stage's `k = scales.len()` fold rounds (`scales[j]` the `times_y` scales of round `j`)
/// on the transcript, as the dense prover does on `p = sum_i factors[i] p_i` and the claims'
/// weight `W = sum_c outside_c phi(ep_c z_c^.)` (plus a word claim's, on one table), and fold the
/// tables to `2^(n-k)` entries.
#[allow(clippy::too_many_arguments)]
pub fn run<E: ChallengeField, S: StageColumns<E>>(
    mut cols: S,
    claims: &[StageClaim<'_, E>],
    pows: &E::Bits<E>,
    words: Option<&WordStage<E>>,
    scales: &[Vec<GF2_64>],
    after: After<'_>,
    t: &mut BinTranscript,
    claim: &mut E,
    sumcheck: &mut Vec<[E; 2]>,
    fold_terms: &mut Vec<[E; 2]>,
    coins: &mut OpeningCoins<E>,
) -> Stage<S::Tables, E> {
    let k = scales.len();
    let kk = 1usize << k;
    let factors = cols.factors().to_vec();
    assert!(claims.iter().all(|c| c.banks.len() == factors.len()), "a claim's lanes on every table");
    assert!(words.is_none() || factors == [E::ONE], "a word claim is on one table");
    let his: Vec<&StreamingEq<E>> = claims.iter().map(|c| &c.banks[0].hi).collect();
    let n = k + his.first().map_or_else(|| 0, |hi| hi.total_len().trailing_zeros() as usize);

    let mut trace = super::PhaseTrace::start();
    let phi = &PhiLut::new(pows);
    // A claim's `e[b'] = ep z_lo^b'`, the scalars its weight puts on the block positions.
    let es: Vec<Vec<E>> = claims.iter().map(|c| c.banks[0].lo.iter().map(|&l| c.ep * l).collect()).collect();
    let es_refs: Vec<&[E]> = es.iter().map(Vec::as_slice).collect();
    // Gamma[b][b'] = sum_h p(h, b) W(h, b').
    let mut gamma = vec![E::ZERO; kk * kk];
    let items: Vec<(&[[E; 64]], &[E])> =
        claims.iter().zip(&es).flat_map(|(c, e)| c.banks.iter().map(move |cb| (cb.lanes.as_slice(), e.as_slice()))).collect();
    let parts = cols.contracts_many(&items, phi, pows);
    let outer = claims.iter().flat_map(|c| factors.iter().map(move |&f| (c.outside, f)));
    for (part, (outside, f)) in parts.iter().zip(outer) {
        for (g, &x) in gamma.iter_mut().zip(part) {
            *g ^= scaled(outside, scaled(f, x));
        }
    }
    if let Some(ws) = words {
        gamma.iter_mut().zip(&ws.gamma).for_each(|(x, &y)| *x ^= y);
    }
    let word_blocks = words.map(WordStage::blocks).unwrap_or_default();

    let unit = |b: usize| -> Vec<E> { (0..kk).map(|i| if i == b { E::ONE } else { E::ZERO }).collect() };
    let mut f: Vec<Vec<E>> = (0..kk).map(unit).collect();
    let mut g: Vec<Vec<E>> = (0..kk).map(unit).collect();
    // sum_{j' < j} beta_j' Y_j', Y_j[b'] = sum_h tau_j(h) W(h, b').
    let mut y_cum = vec![E::ZERO; kk];
    let mut high = E::ZERO;
    let mut stage_coins = Vec::with_capacity(k);
    trace.lap(format_args!("first stage: Gamma of {} claims on {kk} positions", claims.len()));

    for (j, sc) in scales.iter().enumerate() {
        let m = kk >> j;
        let pairs = m / 2;
        // L_j(g): block g's last level-j entry, from the words its row reaches; tau_j(h): the
        // block's first pair's low(Y p_o), from two other blocks' last entries.
        let last = &f[m - 1];
        let from = last.iter().position(|&x| x != E::ZERO).unwrap_or(kk);
        let lg_pairs = pairs.trailing_zeros() as usize;
        let column = cols.column(last, from, sc, lg_pairs, &his, &es_refs, phi, pows, &word_blocks);
        // Y_j[b'] from the contracted lanes of tau's five limbs over z_hi.
        let mut y_j = vec![E::ZERO; kk];
        for (c, limbs) in claims.iter().zip(&column.limbs) {
            for (b2, y) in y_j.iter_mut().enumerate() {
                let mut part = E::ZERO;
                for l in (0..E::WORDS).rev() {
                    part = part.mul_y() ^ limbs[l * kk + b2];
                }
                *y ^= scaled(c.outside, part);
            }
        }
        if let Some(ws) = words {
            y_j.iter_mut().zip(ws.column(column.at)).for_each(|(x, y)| *x ^= y);
        }

        // The message: local pairs through Gamma, each block's first pair through Y.
        let fe: Vec<&[E]> = (0..pairs).map(|y| &f[2 * y][..]).collect();
        let fo: Vec<&[E]> = (0..pairs).map(|y| &f[2 * y + 1][..]).collect();
        let ge: Vec<&[E]> = (0..pairs).map(|y| &g[2 * y][..]).collect();
        let ws: Vec<Vec<E>> = (0..pairs).map(|y| add(&g[2 * y], &g[2 * y + 1])).collect();
        let tloc: Vec<Vec<E>> = (0..pairs)
            .map(|y| {
                if y == 0 {
                    return vec![E::ZERO; kk];
                }
                let r = y.trailing_zeros() as usize;
                let s = add(&f[2 * (y - 1) + 1], &f[2 * (y | ((1 << r) - 1)) + 1]);
                if r == 0 { s } else { s.iter().map(|x| x.mul_gf64(sc[r])).collect() }
            })
            .collect();
        let parts: Vec<[E; 4]> = par::map_range(pairs, 1, |y| {
            [
                bilinear(fe[y], &gamma, &ws[y]),
                bilinear(fo[y], &gamma, ge[y]),
                if y == 0 { E::ZERO } else { bilinear(&tloc[y], &gamma, &ws[y]) },
                if y == 0 { E::ZERO } else { bilinear(&tloc[y], &gamma, ge[y]) },
            ]
        });
        let mut terms = parts.iter().fold([E::ZERO; 4], |a, p| [a[0] ^ p[0], a[1] ^ p[1], a[2] ^ p[2], a[3] ^ p[3]]);
        terms[0] ^= dot(&ws[0], &y_cum);
        terms[2] ^= dot(&ws[0], &y_j);
        terms[3] ^= dot(ge[0], &y_j);
        let (c, e) = ([terms[0], terms[1]], [terms[2], terms[3]]);

        sumcheck.push(c);
        fold_terms.push(e);
        let (alpha, beta) = fold_challenge(t, claim, c, e);
        stage_coins.push((alpha, beta));
        coins.folds.push((alpha, beta));
        high ^= beta * column.last.mul_gf64(sc[n - j - 1]);

        cols.fold(beta);
        y_cum = add_scaled(&y_cum, beta, &y_j);
        f = (0..pairs).map(|y| add_scaled(&add_scaled(fe[y], alpha, fo[y]), beta, &tloc[y])).collect();
        g = (0..pairs).map(|y| add_scaled(&ws[y], alpha, ge[y])).collect();
        trace.lap(format_args!("first stage: round {j}"));
    }

    // The folded tables at 2^(n-k): the weight's map psi_c = outside_c sum_b gk[b] phi(ep_c z_lo^b .)
    // of each claim, by its images of the basis.
    let (fk, gk) = (&f[0], &g[0]);
    // The image of basis element v: the claim's scalars times it, phi over all of them in one
    // batch, dotted with gk; the 320 images in parallel.
    let psis: Vec<(E::Bits<E>, &StreamingEq<E>)> = claims
        .iter()
        .zip(&his)
        .zip(&es)
        .map(|((c, &hi), e)| {
            let images = par::map_range(E::BITS, 4, |v| {
                let basis = E::basis(v);
                let prods: Vec<E> = e.iter().map(|&x| x * basis).collect();
                let mut ph = vec![E::ZERO; prods.len()];
                phi.apply_xor_slice(&prods, &mut ph);
                scaled(c.outside, dot(gk, &ph))
            });
            let mut arr = E::bits_array(E::ZERO);
            arr.as_mut().copy_from_slice(&images);
            (arr, hi)
        })
        .collect();
    let adds = words.map(|ws| ws.weight(gk)).unwrap_or_default();
    let (msg, tables) = cols.finish(fk, &psis, &adds, after);
    trace.lap(format_args!("first stage: folded tables and the next message"));
    Stage { tables, msg, coins: stage_coins, high }
}

/// The message of a round on the tables `p`, `w`, with fold terms at `scales` when it folds.
fn table_message<E: ChallengeField>(p: &[E], w: &[E], scales: Option<&[GF2_64]>) -> RoundMessage<E> {
    let len = (2 * super::FOLD_BLOCK).min(p.len());
    let zero: RoundMessage<E> = ([E::ZERO; 2], [E::ZERO; 2]);
    par::fold_range(
        p.len() / len,
        1,
        || (zero, super::PairScratch::new(len / 2)),
        |(acc, mut s), blk| {
            let at = blk * len;
            let first_t = match scales {
                Some(sc) if at > 0 => times_y_odd_ext(p, at / 2, sc),
                _ => E::ZERO,
            };
            let part = block_message(&p[at..at + len], &w[at..at + len], scales, first_t, &mut s);
            (xor_messages(acc, part), s)
        },
        |(a, s), (b, _)| (xor_messages(a, b), s),
    )
    .0
}

#[cfg(test)]
mod tests {
    use super::super::{NextRound, Subspaces, first_round, fold_round, powers_alpha, ring_sigma};
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    /// The stage run on block lanes against the dense prover's first round and fold rounds on the
    /// same transcript: every message, coin, folded table and the high coefficient agree, for
    /// stages over all, some and one of the variables, one to three claims, and words that are
    /// dense, sparse or zero.
    #[test]
    fn the_block_stage_is_the_dense_stage() {
        let mut rng = SplitMix64::new(0xF10C);
        // (word_vars, k, claims, after: 0 fold / 1 tail / 2 end, words: 0 dense / 1 sparse / 2 zero,
        //  terms of a word claim: 0 for none)
        let cases = [
            (5, 5, 1, 2, 0, 0),
            (5, 5, 2, 1, 1, 0),
            (8, 3, 2, 0, 0, 0),
            (9, 4, 3, 0, 1, 0),
            (10, 5, 2, 0, 0, 0),
            (10, 5, 1, 1, 2, 0),
            (11, 5, 2, 0, 1, 0),
            (7, 1, 2, 0, 0, 0),
            (12, 2, 1, 1, 0, 0),
            (5, 5, 1, 2, 0, 3),
            (8, 3, 2, 0, 0, 1),
            (10, 5, 1, 0, 0, 40),
            (11, 7, 2, 0, 1, 200),
            (9, 4, 1, 1, 0, 9),
            (7, 1, 2, 0, 0, 17),
        ];
        for (case, &(n, k, n_claims, after, words, n_terms)) in cases.iter().enumerate() {
            let coeffs: Vec<GF2_64> = (0..1usize << n)
                .map(|_| match words {
                    0 => GF2_64(rng.next_u64()),
                    1 if rng.next_u64() % 5 == 0 => GF2_64(rng.next_u64()),
                    _ => GF2_64::ZERO,
                })
                .collect();
            let zs: Vec<Vec<BinExt>> = (0..n_claims).map(|_| (0..6 + n).map(|_| rand_ext(&mut rng)).collect()).collect();
            let (eta, alpha) = (rand_ext(&mut rng), rand_ext(&mut rng));
            let pows = powers_alpha(alpha);
            let phi = PhiLut::new(&pows);
            let eta_pows: Vec<BinExt> = (0..n_claims).scan(BinExt::ONE, |e, _| {
                let out = *e;
                *e = *e * eta;
                Some(out)
            }).collect();
            let subs = Subspaces::on_coset(n + 1, n + 1, GF2_64(0x5A5A_0000_1234 + case as u64));
            let scales_at = |step: usize| subs.times_y_scales(step + 1, n - step - 1);

            let banks: Vec<ClaimBanks> = zs.iter().map(|z| ClaimBanks::new(&coeffs[..], z, k)).collect();
            let mut combined = [BinExt::ZERO; 64];
            for ((cb, z), &ep) in banks.iter().zip(&zs).zip(&eta_pows) {
                let dense = lane_evals_by(1 << n, 1, |c| coeffs[c].0, &StreamingEq::new_monomial(&z[6..]))[0];
                assert_eq!(cb.lanes(), dense, "case {case}: the block lanes sum to the lanes");
                for u in 0..64 {
                    combined[u] ^= ep * dense[u];
                }
            }
            let sigma = ring_sigma(&combined, &pows);
            // A word claim: random words (one index twice, the last word once), any value; it enters at eta^K.
            let word_scale = eta_pows[n_claims - 1] * eta;
            let word_claim = (n_terms > 0).then(|| {
                let mut terms: Vec<(usize, BinExt)> =
                    (0..n_terms).map(|_| ((rng.next_u64() as usize) & ((1 << n) - 1), rand_ext(&mut rng))).collect();
                terms.push((terms[0].0, rand_ext(&mut rng)));
                terms.push(((1 << n) - 1, rand_ext(&mut rng)));
                WordClaim { terms, value: rand_ext(&mut rng) }
            });
            let t0 = BinTranscript::new(b"first-stage-parity");
            let next_scales = if k < n { scales_at(k) } else { Vec::new() };

            // Dense.
            let (mut t1, mut claim1) = (t0.clone(), sigma);
            let monos: Vec<(StreamingEq, BinExt)> =
                zs.iter().zip(&eta_pows).map(|(z, &ep)| (StreamingEq::new_monomial(&z[6..]), ep)).collect();
            let dual = word_claim.as_ref().map(|wc| wc.dual(word_scale));
            let (mut w1, mut msg1) = first_round(&coeffs, &monos, &phi, &scales_at(0), dual.as_ref());
            let (mut p1, mut high1): (Vec<BinExt>, BinExt) = (Vec::new(), BinExt::ZERO);
            let (mut sc1, mut ft1, mut coins1) = (Vec::new(), Vec::new(), Vec::new());
            for step in 0..k {
                let scales = scales_at(step);
                let (c, e) = msg1;
                sc1.push(c);
                ft1.push(e);
                let (a, b) = fold_challenge(&mut t1, &mut claim1, c, e);
                coins1.push((a, b));
                let top = if step == 0 { BinExt::from_gf64(coeffs[coeffs.len() - 1]) } else { p1[p1.len() - 1] };
                high1 ^= b * top.mul_gf64(scales[n - step - 1]);
                let ns = if step + 1 < k { scales_at(step + 1) } else { Vec::new() };
                let next = if step + 1 < k {
                    NextRound::Fold(&ns)
                } else {
                    match after {
                        0 => NextRound::Fold(&next_scales),
                        1 => NextRound::Tail,
                        _ => NextRound::End,
                    }
                };
                (p1, w1, msg1) = if step == 0 {
                    fold_round(&coeffs, &w1, a, Some((b, &scales)), next)
                } else {
                    fold_round(&p1, &w1, a, Some((b, &scales)), next)
                };
            }

            // Blocks.
            let (mut t2, mut claim2) = (t0.clone(), sigma);
            let stage_scales: Vec<Vec<GF2_64>> = (0..k).map(scales_at).collect();
            let after2 = match after {
                0 => After::Fold(&next_scales),
                1 => After::Tail,
                _ => After::End,
            };
            let (mut sc2, mut ft2) = (Vec::new(), Vec::new());
            let mut coins = OpeningCoins { eta, ring_alpha: alpha, folds: Vec::new(), queries: Vec::new() };
            let word_stage = word_claim.as_ref().map(|wc| {
                WordStage::new(wc, word_scale, k, StageCoeffs::<BinExt>::gather_blocks(&coeffs[..], WordStage::block_mask(wc, k), k))
            });
            let claims: Vec<StageClaim<'_>> = banks
                .iter()
                .zip(&eta_pows)
                .map(|(cb, &ep)| StageClaim { banks: core::slice::from_ref(cb), ep, outside: BinExt::ONE })
                .collect();
            let cols = HostColumns::new(vec![&coeffs[..]], vec![BinExt::ONE], k);
            let out = run(
                cols, &claims, &pows, word_stage.as_ref(), &stage_scales, after2, &mut t2, &mut claim2, &mut sc2, &mut ft2, &mut coins,
            );
            let (p2, w2) = out.tables;

            assert_eq!(sc1, sc2, "case {case}: sum-check messages");
            assert_eq!(ft1, ft2, "case {case}: fold terms");
            assert_eq!(coins1, coins.folds, "case {case}: coins");
            assert_eq!(coins1, out.coins, "case {case}: stage coins");
            assert_eq!(claim1, claim2, "case {case}: claim");
            assert_eq!(high1, out.high, "case {case}: high coefficient");
            assert_eq!(p1, p2, "case {case}: folded coefficients");
            assert_eq!(w1, w2, "case {case}: folded weight");
            assert_eq!(msg1, out.msg, "case {case}: next message");
        }
    }
}
