//! The transparent opening on a table that also holds uniform words: the single hiding opening of
//! `dsig-v2/notes/hiding.md`, section 5, as a layout and a prover-side check around [`commit`],
//! [`open_with_coins`] and [`verify_with_words`]. No second opening and no transcript of its own.
//!
//! # Layout
//!
//! A table of `2^k` words is `2^f0` rows of the first fold stage, `f0 = fold_schedule[0]`. This
//! module speaks the *table index* `(u << (k - f0)) | y`, in which row `u` is one aligned block of
//! `2^(k - f0)` words; the code is committed at the index `(y << f0) | u` ([`UniformPlan::code_index`]),
//! a rotation of the word variables that an evaluation claim follows ([`UniformPlan::code_point`]).
//! The last `uniform_rows` rows are uniform throughout, and the first `2^pad_bits` words of every
//! other row are a pad block ([`UniformPlan::reserved_blocks`]). The rest is the caller's (the
//! witness and the mask bank). The code is evaluated on the coset `X^d0 + U^(0)`
//! ([`BinPcsParams::on_coset`]).
//!
//! # What the uniform words hide, and what the prover checks
//!
//! At fixed coins the opening shows four things that are `GF(2^64)`-linear in the table: the
//! opened stage-0 fibers `F`, the polynomial after the first stage `S` (every later message is a
//! function of it), and the lane evaluations and first-stage rounds `LR`, sent before a row is
//! folded. Rows are polynomials in `w`, the coordinate of the stage-1 domain, and
//! `S = sum_u (c_u0 + c_u1 w) f_u`. A change of the data is undone in three steps:
//!
//! 1. *Pads* fix `F` row by row. A pad block is the row's values at `y < 2^s`: as a polynomial it
//!    is `g(w) prod_(t >= s) (1 + W_t(w))` with `g` any polynomial of degree below `2^s`. On the
//!    coset the product is nonzero at every point, so `g` interpolates any values at up to `2^s`
//!    opened fibers. No condition on the coins.
//! 2. *Uniform rows* fix `S` by multiples of `V(w) = prod_o (w - w_o)`, which the fibers do not
//!    see. That needs every polynomial of degree `<= N` over the challenge field to be
//!    `sum_v (c_v0 + c_v1 w) e_v(w)` with `deg e_v < N`; it holds for all `N >= N0` once it holds
//!    at `N0` (shift and add), and at `N0` it is the rank of a `5 (N0 + 1) x J N0` matrix.
//! 3. *Syzygies* fix `LR`: for `sigma` with `sum_v (c_v0 + c_v1 w) sigma_v(w) = 0`, the rows
//!    `sigma_v V w^j` change neither `F` nor `S`. The sum-check ties `LR` to `S` by one relation
//!    (five words: its claim after the stage is a function of `S`), so a table that leaves `S`
//!    and the word claim alone has its `LR` in a space of `320 K + 20 f0 - 5` words, and the `LR`
//!    of those rows have to span it; it is a rank. The word claim reads no uniform word
//!    ([`UniformPlan::open`] refuses one that does), so two tables under one claim differ by
//!    such a table.
//!
//! [`UniformPlan::general_position`] computes the two ranks; when they hold, two tables with any
//! data have the same `F`, `S` and `LR` under a translation of the uniform words.
//! [`UniformPlan::open`] refuses to return a proof when they do not
//! ([`UniformError::GeneralPosition`]): the caller draws new uniform words or stops. Not covered
//! by this: the stage-0 Merkle siblings (hashes of unopened fibers, each with at least
//! `64 (2^s - q)` uniform bits a data row behind it) and Fiat-Shamir.
//!
//! # What the check reads, and what it costs
//!
//! Nothing of the table. The first rank is a function of the first stage's coins
//! `(alpha_t, beta_t)`, `t < f0`, alone: the rows' weights `(c_v0, c_v1)` are the fold of a unit
//! row, which no claim enters. The second is a function of those, of the opened fiber indices
//! (through `V`), of `eta` and the ring-switching `alpha`, of the word coordinates
//! `z[6 .. 6 + f0 + c]` of each claim's point (`2^c` the columns the check works on, a few
//! hundred) and of the word claim's indices and weights. A claim's six bit coordinates, its
//! higher word coordinates and every claimed value do not enter, nor do the later stages' coins.
//!
//! `LR` on the rows `sigma_v V w^e` is not computed by running the first stage on each of them.
//! `LR` is linear, so it is computed once on the unit rows `V w^i` in each uniform row
//! ([`Family`]): the lanes by their formula (`c_k = sum_c bit_k(z^c) p_c`, so a row's lanes are
//! its columns' lanes times the row's monomial), and the rounds by the transpose of the stage
//! ([`stage_rounds_transpose`]): each round message is a functional of the coefficients, pulled
//! back through the folds before it, `24` vectors at `f0 = 6`. The rank is then an elimination
//! of `320 K + 20 f0 - 5` vectors of that length.

use super::*;

/// The layout of a table with uniform words and the opening's parameters on the coset.
#[derive(Clone, Debug, PartialEq)]
pub struct UniformPlan {
    pub params: BinPcsParams,
    /// The last `uniform_rows` of the `2^f0` rows are uniform throughout.
    pub uniform_rows: usize,
    /// The first `2^pad_bits` words of every other row are uniform.
    pub pad_bits: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UniformError {
    Pcs(BinPcsError),
    /// The coins drawn are not in general position for this layout: the uniform words do not
    /// provably explain the view. Depends on public values only.
    GeneralPosition,
}

impl From<BinPcsError> for UniformError {
    fn from(e: BinPcsError) -> Self {
        UniformError::Pcs(e)
    }
}

/// Forward elimination of `rows` on their first `n` columns to reduced echelon form; the pivot
/// column of each leading row.
pub(super) fn eliminate(rows: &mut [Vec<GF2_64>], n: usize) -> Vec<usize> {
    let mut pivots = Vec::new();
    for c in 0..n {
        let r = pivots.len();
        if r == rows.len() {
            break;
        }
        let Some(p) = (r..rows.len()).find(|&i| rows[i][c] != GF2_64::ZERO) else { continue };
        rows.swap(r, p);
        let inv = rows[r][c].inverse();
        rows[r][c..].iter_mut().for_each(|v| *v = *v * inv);
        let lead = rows[r].clone();
        for (i, row) in rows.iter_mut().enumerate() {
            let f = row[c];
            if i != r && f != GF2_64::ZERO {
                row[c..].iter_mut().zip(&lead[c..]).for_each(|(a, &b)| *a ^= f * b);
            }
        }
        pivots.push(c);
    }
    pivots
}

/// A basis of `{x : rows x = 0}` for `rows` with `n` columns.
fn null_space(mut rows: Vec<Vec<GF2_64>>, n: usize) -> Vec<Vec<GF2_64>> {
    let pivots = eliminate(&mut rows, n);
    let mut is_pivot = vec![false; n];
    pivots.iter().for_each(|&c| is_pivot[c] = true);
    (0..n)
        .filter(|&c| !is_pivot[c])
        .map(|free| {
            let mut x = vec![GF2_64::ZERO; n];
            x[free] = GF2_64::ONE;
            for (i, &c) in pivots.iter().enumerate() {
                x[c] = rows[i][free];
            }
            x
        })
        .collect()
}

/// What the opening sends up to the end of its first stage on the coefficients `coeffs`
/// (`2^k'` of them, any `k' > f0 = folds.len()`), at the coins `folds` and the weight of
/// `monos`, `phi` and `extra`: `(c0, c2, e0, e1)` of each fold round, and the polynomial after
/// the stage (its low coefficients, then the high one). This is the first stage of
/// [`open_pre_and_post`] on its own functions with the coins given; `the_model_is_the_opening`
/// holds it to a real proof.
pub(super) fn first_stage(
    coeffs: &[GF2_64],
    monos: &[(StreamingEq, BinExt)],
    phi: &PhiLut,
    extra: Option<&WordDual>,
    folds: &[(BinExt, BinExt)],
    subs: &Subspaces,
) -> (Vec<[BinExt; 4]>, Vec<BinExt>) {
    let k = coeffs.len().trailing_zeros() as usize;
    let scales_at = |step: usize| subs.times_y_scales(step + 1, k - step - 1);
    let mut scales = scales_at(0);
    let (mut w_table, mut msg) = first_round(coeffs, monos, phi, &scales, extra);
    let mut p_cur: Vec<BinExt> = Vec::new();
    let mut high = BinExt::ZERO;
    let mut rounds = Vec::with_capacity(folds.len());
    for (step, &(alpha, beta)) in folds.iter().enumerate() {
        let m = k - step - 1;
        let (c, e) = msg;
        rounds.push([c[0], c[1], e[0], e[1]]);
        let top = if step == 0 { BinExt::from_gf64(coeffs[coeffs.len() - 1]) } else { p_cur[p_cur.len() - 1] };
        high ^= beta * top.mul_gf64(scales[m]);
        let next_scales = (step + 1 < folds.len()).then(|| scales_at(step + 1));
        let next = match &next_scales {
            Some(next_scales) => NextRound::Fold(next_scales),
            None => NextRound::Tail,
        };
        (p_cur, w_table, msg) = if step == 0 {
            fold_round(coeffs, &w_table, alpha, Some((beta, &scales[..])), next)
        } else {
            fold_round(&p_cur[..], &w_table, alpha, Some((beta, &scales[..])), next)
        };
        if let Some(next_scales) = next_scales {
            scales = next_scales;
        }
    }
    p_cur.push(high);
    (rounds, p_cur)
}

/// The `320` words `c_k = sum_u bit_k(s_u) X^u` the verifier packs 64 lane values into.
pub(super) fn pack_lanes(lanes: &[BinExt; 64]) -> [GF2_64; 320] {
    let mut out = [GF2_64::ZERO; 320];
    for (u, s) in lanes.iter().enumerate() {
        for (l, limb) in s.0.iter().enumerate() {
            let mut bits = limb.0;
            while bits != 0 {
                out[64 * l + bits.trailing_zeros() as usize].0 |= 1 << u;
                bits &= bits - 1;
            }
        }
    }
    out
}

/// Entry `2 j + 1` of the transpose of `p -> low(Y p_o)` ([`times_y_odd_ext`]) applied to `a`:
/// `low(Y p_o)[x] = A_r (p_o[x - 1] + p_o[x + 2^r - 1])` for `x = 2^r y`, `y` odd, so `p_o[j]`
/// is read by `x = j + 1` and by `x = j + 1 - 2^r` for each `r` below the trailing zeros of
/// `j + 1`.
fn times_y_odd_transpose(a: &[BinExt], j: usize, scales: &[GF2_64]) -> BinExt {
    let tz = (j + 1).trailing_zeros() as usize;
    let scaled = |v: BinExt, r: usize| if r == 0 { v } else { v.mul_gf64(scales[r]) };
    let mut out = if j + 1 < a.len() { scaled(a[j + 1], tz) } else { BinExt::ZERO };
    for r in 0..tz {
        out ^= scaled(a[j + 1 - (1 << r)], r);
    }
    out
}

/// The first stage's round messages as functionals of the coefficients, the transpose of
/// [`first_stage`]'s rounds: `out[4 t + m][i]` is the weight of coefficient `index(i)`, `i < len`,
/// in message `m` of `(c0, c2, e0, e1)` of fold round `t`, for `2^k'` coefficients with the
/// first round's weight `w` ([`first_round`]) and the coins `folds`.
///
/// At round `t` the messages are `c0 = <p_e, w_e + w_o>`, `c2 = <p_o, w_e>`, `e0 = <low(Y p_o),
/// w_e + w_o>`, `e1 = <low(Y p_o), w_e>` on the folded coefficients `p` and weight `w`
/// ([`block_message`]), and the fold is `p <- p_e + alpha p_o + beta low(Y p_o)`,
/// `w <- (w_e + w_o) + alpha w_e` ([`fold_round`]). A functional `a` of the folded coefficients
/// is the functional `a` on `p_e`, `alpha a + beta (low(Y .))^T a` on `p_o` of the coefficients
/// before the fold. Every vector is whole until the last pull-back, which is taken at `index`
/// only.
pub(super) fn stage_rounds_transpose(
    w: Vec<BinExt>,
    folds: &[(BinExt, BinExt)],
    subs: &Subspaces,
    len: usize,
    index: impl Fn(usize) -> usize + Sync,
) -> Vec<Vec<BinExt>> {
    let k = w.len().trailing_zeros() as usize;
    let mut weights = vec![w];
    for &(alpha, _) in &folds[..folds.len() - 1] {
        let folded = weights.last().unwrap().chunks_exact(2).map(|p| p[0] ^ p[1] ^ (alpha * p[0])).collect();
        weights.push(folded);
    }
    let mut held: Vec<Vec<BinExt>> = Vec::new();
    for (t, &(alpha, beta)) in folds.iter().enumerate().rev() {
        let w = &weights[t];
        let h = w.len() / 2;
        let scales = subs.times_y_scales(t + 1, k - t - 1);
        let we: Vec<BinExt> = (0..h).map(|x| w[2 * x]).collect();
        let ws: Vec<BinExt> = (0..h).map(|x| w[2 * x] ^ w[2 * x + 1]).collect();
        let entries = if t == 0 { len } else { 2 * h };
        let next = par::map_range(4 + held.len(), 1, |f| {
            (0..entries)
                .map(|i| {
                    let idx = if t == 0 { index(i) } else { i };
                    let (j, odd) = (idx >> 1, idx & 1 == 1);
                    match (f, odd) {
                        (0, false) => ws[j],
                        (1, true) => we[j],
                        (2, true) => times_y_odd_transpose(&ws, j, &scales),
                        (3, true) => times_y_odd_transpose(&we, j, &scales),
                        (0..=3, _) => BinExt::ZERO,
                        (_, false) => held[f - 4][j],
                        (_, true) => (alpha * held[f - 4][j]) ^ (beta * times_y_odd_transpose(&held[f - 4], j, &scales)),
                    }
                })
                .collect()
        });
        held = next;
    }
    held
}

/// Vectors over `GF(2^64)` in echelon form, in the order they were added: `rows[i]` is zero
/// before its pivot `pivots[i]`, one there, and zero at the pivots of the rows before it.
#[derive(Default)]
struct Echelon {
    rows: Vec<Vec<GF2_64>>,
    pivots: Vec<usize>,
}

impl Echelon {
    fn rank(&self) -> usize {
        self.rows.len()
    }

    /// `v` less its components on `rows[from..]`.
    fn reduce(&self, from: usize, v: &mut [GF2_64]) {
        for (row, &c) in self.rows[from..].iter().zip(&self.pivots[from..]) {
            let f = v[c];
            if f != GF2_64::ZERO {
                v[c..].iter_mut().zip(&row[c..]).for_each(|(a, &b)| *a ^= f * b);
            }
        }
    }

    /// Add the vectors of `batch` to the span; how many were outside it. Each is reduced by the
    /// rows there are on its own, then by the rows the batch adds, in turn.
    fn extend(&mut self, mut batch: Vec<Vec<GF2_64>>) -> usize {
        let before = self.rank();
        let this = &*self;
        par::for_each_chunk_mut(&mut batch, 1, |_, part| part.iter_mut().for_each(|v| this.reduce(0, v)));
        for mut v in batch {
            self.reduce(before, &mut v);
            if let Some(c) = v.iter().position(|&x| x != GF2_64::ZERO) {
                let inv = v[c].inverse();
                v[c..].iter_mut().for_each(|x| *x = *x * inv);
                self.rows.push(v);
                self.pivots.push(c);
            }
        }
        self.rank() - before
    }
}

/// The tables [`UniformPlan::general_position`] works with at the coins of one opening: uniform
/// rows `sigma_v V w^e` on a power of two of columns, `sigma` a syzygy of the rows' pencil. They have
/// zero opened fibers and leave the polynomial after the first stage at zero
/// (`the_family_is_in_the_kernel_and_its_views_are_the_first_stage`).
pub(super) struct Family {
    /// The uniform rows' weights `(c_v0, c_v1)` in the polynomial after the stage.
    pub(super) weights: Vec<(BinExt, BinExt)>,
    /// Generators of the syzygies of the pencil `(c_v0 + c_v1 w)_v` up to the degree bound:
    /// `(sigma, d)`, `sigma[e J + v]` the coefficient of `w^e` in `sigma_v`, `e < d`; every
    /// syzygy of degree below the bound is a combination of the `sigma w^a`.
    pub(super) generators: Vec<(Vec<GF2_64>, usize)>,
    /// `vw[i] = V w^i` as coefficients (one a column), `V = prod_o (w - w_o)` over the opened fibers.
    pub(super) vw: Vec<Vec<GF2_64>>,
    /// The members `sigma V w^e`, `(generator, e)`, in the order the check takes them.
    pub(super) members: Vec<(usize, usize)>,
    /// `unit[v vw.len() + i]`: the lanes and first-stage rounds, as words, of the table with
    /// `vw[i]` in uniform row `v`.
    unit: Vec<Vec<GF2_64>>,
}

impl Family {
    /// The lanes (`320` words a claim) and first-stage rounds (`20` words a round) of member
    /// `m`: the combination of the unit rows' that its rows are.
    pub(super) fn view(&self, m: usize) -> Vec<GF2_64> {
        let (g, e) = self.members[m];
        let (sigma, d) = &self.generators[g];
        let j = self.weights.len();
        let mut out = vec![GF2_64::ZERO; self.unit[0].len()];
        for (at, &s) in sigma[..d * j].iter().enumerate() {
            if s != GF2_64::ZERO {
                let unit = &self.unit[(at % j) * self.vw.len() + e + at / j];
                out.iter_mut().zip(unit).for_each(|(a, &b)| *a ^= s * b);
            }
        }
        out
    }
}

impl UniformPlan {
    /// The plan for a `2^bit_vars`-bit table at `target` with `uniform_rows` uniform rows: the
    /// transparent opening's parameters for that size on the coset `X^d0 + U^(0)`, and a pad block
    /// of `2^s` words a row, `s = ceil(log2(queries + 2))`. [`BinPcsError::Size`] when the rows
    /// are too short to hold a pad block and the columns [`Self::general_position`] works on, or
    /// `uniform_rows` is below `8` (the first stage's polynomial needs `6`, and the check `8`).
    pub fn new(bit_vars: usize, target: BinTarget, uniform_rows: usize) -> Result<Self, BinPcsError> {
        let base = BinPcsParams::for_target(bit_vars, target)?;
        let d0 = base.word_vars + base.log_inv_rate;
        let params = base.on_coset(1u64 << d0)?;
        let pad_bits = (params.queries + 2).next_power_of_two().trailing_zeros() as usize;
        let plan = Self { params, uniform_rows, pad_bits };
        if uniform_rows < 8 || uniform_rows >= plan.rows() || plan.check_shape(1, plan.params.queries).is_none() {
            return Err(BinPcsError::Size);
        }
        Ok(plan)
    }

    pub fn f0(&self) -> usize {
        self.params.fold_schedule[0]
    }

    pub fn rows(&self) -> usize {
        1 << self.f0()
    }

    /// `log2` of a row's words.
    pub fn row_bits(&self) -> usize {
        self.params.word_vars - self.f0()
    }

    /// Whether the word at a table index is the plan's (uniform) and not the caller's.
    pub fn is_uniform(&self, table_index: usize) -> bool {
        let (u, y) = (table_index >> self.row_bits(), table_index & ((1 << self.row_bits()) - 1));
        u >= self.rows() - self.uniform_rows || y < 1 << self.pad_bits
    }

    /// The plan's blocks of the table, `(first word, words)` in table indices: the pad block of
    /// each data row, then the uniform rows as one block. Each is aligned to its length when
    /// `uniform_rows` is a power of two.
    pub fn reserved_blocks(&self) -> Vec<(usize, usize)> {
        let data_rows = self.rows() - self.uniform_rows;
        let mut out: Vec<(usize, usize)> = (0..data_rows).map(|u| (u << self.row_bits(), 1 << self.pad_bits)).collect();
        out.push((data_rows << self.row_bits(), self.uniform_rows << self.row_bits()));
        out
    }

    /// The words left to the caller.
    pub fn data_words(&self) -> usize {
        (self.rows() - self.uniform_rows) * ((1 << self.row_bits()) - (1 << self.pad_bits))
    }

    /// The committed index of the word at a table index: the row moves to the low `f0` bits.
    pub fn code_index(&self, table_index: usize) -> usize {
        debug_assert!(table_index >> self.params.word_vars == 0, "table_index out of range");
        ((table_index & ((1 << self.row_bits()) - 1)) << self.f0()) | (table_index >> self.row_bits())
    }

    /// A point of the table (six bit variables, then the word variables in table order) as a point
    /// of the committed table.
    pub fn code_point(&self, z: &[BinExt]) -> Vec<BinExt> {
        let (bits, words) = z.split_at(6);
        let (y, u) = words.split_at(self.row_bits());
        [bits, u, y].concat()
    }

    fn code_words(&self, words: &WordClaim) -> WordClaim {
        WordClaim { terms: words.terms.iter().map(|&(i, w)| (self.code_index(i), w)).collect(), value: words.value }
    }

    fn code_claims(&self, claims: &[(Vec<BinExt>, BinExt)]) -> Vec<(Vec<BinExt>, BinExt)> {
        claims.iter().map(|(z, v)| (self.code_point(z), *v)).collect()
    }

    /// Commit `table` (table indices; the caller's words, anything at the plan's): the plan's
    /// words are drawn from `uniform`, one call a word.
    pub fn commit(&self, table: &[u64], mut uniform: impl FnMut() -> u64) -> (BinCommitment, BinProverState) {
        assert_eq!(table.len(), 1 << self.params.word_vars, "packed bit word count");
        let mut code_order = vec![0u64; table.len()];
        for (i, &w) in table.iter().enumerate() {
            code_order[self.code_index(i)] = if self.is_uniform(i) { uniform() } else { w };
        }
        commit(&self.params, &code_order)
    }

    /// Open evaluation claims (points of the table, in table order) and a claim on the table's
    /// words (table indices), after checking that the coins drawn are in general position
    /// ([`Self::general_position`]).
    pub fn open(
        &self,
        state: &BinProverState,
        claims: &[(Vec<BinExt>, BinExt)],
        words: Option<&WordClaim>,
        t: &mut BinTranscript,
    ) -> Result<BinPcsProof, UniformError> {
        if claims.iter().any(|(z, _)| z.len() != self.params.bit_vars) {
            return Err(BinPcsError::Claims.into());
        }
        if words.is_some_and(|w| w.terms.iter().any(|&(i, _)| i >> self.params.word_vars != 0 || self.is_uniform(i))) {
            return Err(BinPcsError::Claims.into());
        }
        let claims = self.code_claims(claims);
        let words = words.map(|w| self.code_words(w));
        let (proof, coins) = open_with_coins(&self.params, state, &claims, words.as_ref(), t)?;
        if !self.general_position(&claims, words.as_ref(), &coins) {
            return Err(UniformError::GeneralPosition);
        }
        Ok(proof)
    }

    pub fn verify(
        &self,
        commitment: &BinCommitment,
        claims: &[(Vec<BinExt>, BinExt)],
        words: Option<&WordClaim>,
        proof: &BinPcsProof,
        t: &mut BinTranscript,
    ) -> Result<(), BinPcsError> {
        if claims.iter().any(|(z, _)| z.len() != self.params.bit_vars) {
            return Err(BinPcsError::Claims);
        }
        if words.is_some_and(|w| w.terms.iter().any(|&(i, _)| i >> self.params.word_vars != 0 || self.is_uniform(i))) {
            return Err(BinPcsError::Claims);
        }
        let claims = self.code_claims(claims);
        match words {
            Some(w) => verify_with_words(&self.params, commitment, &claims, &self.code_words(w), proof, t),
            None => verify(&self.params, commitment, &claims, proof, t),
        }
    }

    /// The numbers of [`Self::general_position`] for `claims` evaluation claims and `opened`
    /// opened fibers: the degree bound `D` of the syzygies it uses, how many multiples `w^j` of
    /// each, and `log2` of the columns of the rows it works on; `None` when the pad block or the
    /// row is too short.
    fn check_shape(&self, claims: usize, opened: usize) -> Option<(usize, usize, usize)> {
        if opened > 1 << self.pad_bits {
            return None;
        }
        let need = 320 * claims + 20 * self.f0();
        let j = self.uniform_rows;
        // The syzygies of a `5 x J` pencil in general position are generated in degrees up to
        // `ceil(5 / (J - 5))` by `J - 5` of them; the check takes generators of every syzygy of
        // degree below `deg`. (The constant ones alone, which exist from eleven rows on, do not
        // span the rounds: measured, `80` of `100` words at `J = 16`.)
        let per_column = j.checked_sub(5).filter(|&p| p > 0)?;
        let deg = 5usize.div_ceil(per_column) + 1;
        let multiples = (need + 24).div_ceil(per_column);
        let col_bits = (opened + multiples + deg).next_power_of_two().trailing_zeros() as usize;
        (col_bits <= self.row_bits()).then_some((deg, multiples, col_bits))
    }

    /// The matrix of `sum_v (c_v0 + c_v1 w) e_v(w)` on `e` of degree below `n`, as `5 (n + 1)` rows
    /// over `GF(2^64)` on the `J n` coefficients `e_(d, v)` (column `d J + v`).
    fn pencil(weights: &[(BinExt, BinExt)], n: usize) -> Vec<Vec<GF2_64>> {
        let j = weights.len();
        let mut rows = vec![vec![GF2_64::ZERO; j * n]; 5 * (n + 1)];
        for d in 0..n {
            for (v, (c0, c1)) in weights.iter().enumerate() {
                for l in 0..5 {
                    rows[5 * d + l][d * j + v] = c0.0[l];
                    rows[5 * (d + 1) + l][d * j + v] = c1.0[l];
                }
            }
        }
        rows
    }

    /// Generators of the syzygies of the pencil of degree below `deg`: at each bound, the
    /// syzygies ([`null_space`] of [`Self::pencil`]) that the generators of lower bounds, times
    /// powers of `w`, do not give.
    fn syzygy_generators(weights: &[(BinExt, BinExt)], deg: usize) -> Vec<(Vec<GF2_64>, usize)> {
        let j = weights.len();
        let mut generators: Vec<(Vec<GF2_64>, usize)> = Vec::new();
        for bound in 1..=deg {
            let mut known = Echelon::default();
            let shifted = generators
                .iter()
                .flat_map(|(sigma, d)| {
                    (0..=bound - d).map(move |a| {
                        let mut v = vec![GF2_64::ZERO; j * bound];
                        v[a * j..(a + d) * j].copy_from_slice(&sigma[..d * j]);
                        v
                    })
                })
                .collect();
            known.extend(shifted);
            for sigma in null_space(Self::pencil(weights, bound), j * bound) {
                if known.extend(vec![sigma.clone()]) == 1 {
                    generators.push((sigma, bound));
                }
            }
        }
        generators
    }

    /// The check's tables at the coins of an opening ([`Family`]); `None` when the layout has no
    /// room for them, or the rows' pencil does not reach every polynomial at the least degree
    /// bound (step 2 of the module's header), or it has no syzygy. `claims` and `words` are the
    /// opening's (committed indices).
    pub(super) fn family(&self, claims: &[(Vec<BinExt>, BinExt)], words: Option<&WordClaim>, coins: &OpeningCoins) -> Option<Family> {
        let (f0, j, rows) = (self.f0(), self.uniform_rows, self.rows());
        let (deg, multiples, col_bits) = self.check_shape(claims.len(), coins.queries.len())?;
        let folds = &coins.folds[..f0];
        let subs = self.params.subspaces(self.params.word_vars + 1);
        let phi = PhiLut::new(&powers_alpha(coins.ring_alpha));
        let mut eta_pow = BinExt::ONE;
        // The weight of a table of `2^cols` columns: the claims' monomials on its variables.
        let monos_of = |cols: usize| -> Vec<(StreamingEq, BinExt)> {
            let mut power = BinExt::ONE;
            claims
                .iter()
                .map(|(z, _)| {
                    let m = (StreamingEq::new_monomial(&z[6..6 + f0 + cols]), power);
                    power *= coins.eta;
                    m
                })
                .collect()
        };
        claims.iter().for_each(|_| eta_pow *= coins.eta);
        let dual = words.map(|w| w.dual(eta_pow));

        // The rows' weights `(c_v0, c_v1)`: the polynomial after the stage of the row that is `1`.
        let monos1 = monos_of(1);
        let weights: Vec<(BinExt, BinExt)> = (rows - j..rows)
            .map(|u| {
                let mut unit = vec![GF2_64::ZERO; 2 << f0];
                unit[u] = GF2_64::ONE;
                let (_, poly) = first_stage(&unit, &monos1, &phi, dual.as_ref(), folds, &subs);
                (poly[0], poly[1])
            })
            .collect();

        // Step 2 of the header: the pencil reaches every polynomial at the least degree it can.
        let n0 = 5usize.div_ceil(j - 5);
        let mut reach = Self::pencil(&weights, n0);
        if eliminate(&mut reach, j * n0).len() != 5 * (n0 + 1) {
            return None;
        }
        let generators = Self::syzygy_generators(&weights, deg);
        if generators.is_empty() {
            return None;
        }
        let members = (0..multiples).flat_map(|e| (0..generators.len()).map(move |g| (g, e))).collect();

        let cols = 1usize << col_bits;
        let scales = subs.times_y_scales(f0, col_bits);
        let times_w = |p: &[GF2_64]| -> Vec<GF2_64> {
            let lifted: Vec<BinExt> = p.iter().map(|&x| BinExt::from_gf64(x)).collect();
            debug_assert_eq!(times_y_high(&lifted, &scales), BinExt::ZERO, "the product stays below the last column");
            times_y(&lifted, &scales).iter().map(|e| e.0[0]).collect()
        };
        // `vw[i] = V(w) w^i`, `V = prod_o (w - w_o)` over the opened fibers.
        let mut v = vec![GF2_64::ZERO; cols];
        v[0] = GF2_64::ONE;
        for &o in &coins.queries {
            let w_o = subs.point(f0, o);
            let shifted = times_w(&v);
            v.iter_mut().zip(&shifted).for_each(|(a, &b)| *a = (*a * w_o) ^ b);
        }
        let mut vw = vec![v];
        for _ in 1..multiples + deg - 1 {
            let next = times_w(vw.last().unwrap());
            vw.push(next);
        }

        // The view of `vw[i]` in uniform row `v`. Its lanes at a claim's point are those of the
        // column vector at the point's column coordinates, times the row's monomial.
        let mut unit: Vec<Vec<GF2_64>> = vec![Vec::with_capacity(320 * claims.len() + 20 * f0); j * vw.len()];
        for (z, _) in claims {
            let columns = StreamingEq::new_monomial(&z[6 + f0..6 + f0 + col_bits]);
            let lanes: Vec<[BinExt; 64]> = vw.iter().map(|p| lane_evals_by(cols, 1, |c| p[c].0, &columns)[0]).collect();
            for (v, into) in unit.chunks_exact_mut(vw.len()).enumerate() {
                let u = rows - j + v;
                let row = (0..f0).filter(|t| (u >> t) & 1 == 1).fold(BinExt::ONE, |acc, t| acc * z[6 + t]);
                for (out, s) in into.iter_mut().zip(&lanes) {
                    out.extend(pack_lanes(&s.map(|x| x * row)));
                }
            }
        }
        // Its rounds: the stage's transpose on the uniform rows, against `vw[i]`, whose
        // coefficients end at its degree.
        let (weight, _) = first_round(&vec![GF2_64::ZERO; cols << f0], &monos_of(col_bits), &phi, &subs.times_y_scales(1, f0 + col_bits - 1), dual.as_ref());
        let on_rows = stage_rounds_transpose(weight, folds, &subs, j * cols, |i| ((i % cols) << f0) | (rows - j + i / cols));
        let rounds: Vec<Vec<GF2_64>> = par::map_range(unit.len(), 1, |at| {
            let (v, i) = (at / vw.len(), at % vw.len());
            let len = (coins.queries.len() + i + 1).min(cols);
            on_rows.iter().flat_map(|b| dot_gf64(&b[v * cols..v * cols + len], &vw[i][..len]).0).collect()
        });
        unit.iter_mut().zip(rounds).for_each(|(u, r)| u.extend(r));
        Some(Family { weights, generators, vw, members, unit })
    }

    /// Whether the coins of an opening are in general position for this layout: the two ranks of
    /// the module's header. `claims` and `words` are the opening's (committed indices); nothing of
    /// the table is read.
    pub fn general_position(&self, claims: &[(Vec<BinExt>, BinExt)], words: Option<&WordClaim>, coins: &OpeningCoins) -> bool {
        let Some(family) = self.family(claims, words, coins) else { return false };
        // The sum-check ties the lanes and rounds to the stage's polynomial by one relation: its
        // claim after the stage is a function of that polynomial, and it is a combination of the
        // lanes and rounds in which the last round's `c0` has coefficient one, so the relation is
        // five independent words. On tables that leave the polynomial and the word claim alone
        // the lanes and rounds span `need - 5` words at most, and the family has to span all of that.
        let need = 320 * claims.len() + 20 * self.f0();
        let mut span = Echelon::default();
        let members: Vec<usize> = (0..family.members.len()).collect();
        for batch in members.chunks(64) {
            span.extend(par::map_range(batch.len(), 1, |i| family.view(batch[i])));
            if span.rank() >= need - 5 {
                return span.rank() == need - 5;
            }
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    /// Regression for `UniformPlan::verify` and `UniformPlan::open` input validation:
    /// 1. Out-of-range `WordClaim` indices (`1 << word_vars`, which unmasked bitwise-OR maps to
    ///    `1 << f0 = code_index(1) < 1 << word_vars`, and `(1 << word_vars) | data_idx`, which
    ///    aliases directly to `code_index(data_idx)`) would pass `verify_with_words` without the
    ///    pre-mapping range check, and must return `Err(BinPcsError::Claims)`.
    /// 2. Uniform-row and pad-block `WordClaim` indices would likewise pass `verify_with_words`
    ///    on their committed indices, and must return `Err(BinPcsError::Claims)`.
    /// 3. Malformed evaluation-claim points (`z.len() == 3` < `6 + row_bits`, or wrong length)
    ///    must return `Err(BinPcsError::Claims)` in both `open` and `verify` instead of panicking
    ///    inside `code_point`'s `split_at`.
    #[test]
    fn uniform_plan_rejects_aliased_out_of_range_uniform_and_short_claims() {
        let plan = UniformPlan::new(21, BinTarget::Classical128, 8).unwrap();
        let k = plan.params.word_vars;
        assert!(plan.row_bits() > plan.f0(), "unmasked >> row_bits aliases into < 2^word_vars");

        let mut rng = SplitMix64::new(0xF4_1212);
        let data: Vec<u64> = (0..1usize << k).map(|i| if plan.is_uniform(i) { 0 } else { rng.next_u64() }).collect();
        let mut u_seed = SplitMix64::new(0x999);
        let (commitment, state) = plan.commit(&data, || u_seed.next_u64());
        let mut u_seed = SplitMix64::new(0x999);
        let full: Vec<u64> = (0..1usize << k).map(|i| if plan.is_uniform(i) { u_seed.next_u64() } else { data[i] }).collect();

        let z: Vec<BinExt> = (0..plan.params.bit_vars).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z.clone(), crate::poly::mle_eval_bits(&full, &z))];
        let code_claims = plan.code_claims(&claims);

        let unmasked_code_index = |i: usize| ((i & ((1 << plan.row_bits()) - 1)) << plan.f0()) | (i >> plan.row_bits());

        // (a1) Out-of-range `1 << word_vars`: unmasked bitwise-OR aliases to `1 << f0 == code_index(1)`.
        let out_pow2 = 1usize << k;
        assert_eq!(unmasked_code_index(out_pow2), 1usize << plan.f0());
        assert_eq!(unmasked_code_index(out_pow2), plan.code_index(1));
        let w = rand_ext(&mut rng);
        let raw_code_claim = WordClaim { terms: vec![(plan.code_index(1), w)], value: w.mul_gf64(GF2_64(full[1])) };
        let (raw_proof, _) = open_with_coins(&plan.params, &state, &code_claims, Some(&raw_code_claim), &mut BinTranscript::new(b"alias-pow2")).unwrap();
        // Without `UniformPlan::verify`'s check, `verify_with_words` accepts the aliased code claim!
        verify_with_words(&plan.params, &commitment, &code_claims, &raw_code_claim, &raw_proof, &mut BinTranscript::new(b"alias-pow2")).unwrap();
        let aliased_pow2 = WordClaim { terms: vec![(out_pow2, w)], value: raw_code_claim.value };
        assert_eq!(plan.open(&state, &claims, Some(&aliased_pow2), &mut BinTranscript::new(b"alias-pow2")), Err(BinPcsError::Claims.into()));
        assert_eq!(plan.verify(&commitment, &claims, Some(&aliased_pow2), &raw_proof, &mut BinTranscript::new(b"alias-pow2")), Err(BinPcsError::Claims));

        // (a2) Out-of-range `(1 << word_vars) | data_idx` aliasing directly to an honest non-uniform `data_idx` proof!
        let data_idx = (1usize << plan.pad_bits) | 1;
        assert!(!plan.is_uniform(data_idx));
        let out_data_alias = (1usize << k) | data_idx;
        assert_eq!(unmasked_code_index(out_data_alias), plan.code_index(data_idx));
        let honest_word = WordClaim { terms: vec![(data_idx, w)], value: w.mul_gf64(GF2_64(full[data_idx])) };
        let honest_proof = plan.open(&state, &claims, Some(&honest_word), &mut BinTranscript::new(b"alias-data")).expect("general position");
        plan.verify(&commitment, &claims, Some(&honest_word), &honest_proof, &mut BinTranscript::new(b"alias-data")).unwrap();
        let aliased_data = WordClaim { terms: vec![(out_data_alias, w)], value: honest_word.value };
        assert_eq!(plan.verify(&commitment, &claims, Some(&aliased_data), &honest_proof, &mut BinTranscript::new(b"alias-data")), Err(BinPcsError::Claims));

        // (b) Uniform-row `WordClaim` index `(rows - 1) << row_bits`: accepted by underlying `verify_with_words`,
        //     must be rejected by both `UniformPlan::open` and `UniformPlan::verify`.
        let uniform_row_idx = (plan.rows() - 1) << plan.row_bits();
        assert!(plan.is_uniform(uniform_row_idx));
        let raw_uniform_code = WordClaim {
            terms: vec![(plan.code_index(uniform_row_idx), w)],
            value: w.mul_gf64(GF2_64(full[uniform_row_idx])),
        };
        let (raw_u_proof, _) = open_with_coins(&plan.params, &state, &code_claims, Some(&raw_uniform_code), &mut BinTranscript::new(b"uniform-row")).unwrap();
        verify_with_words(&plan.params, &commitment, &code_claims, &raw_uniform_code, &raw_u_proof, &mut BinTranscript::new(b"uniform-row")).unwrap();
        let uniform_claim = WordClaim { terms: vec![(uniform_row_idx, w)], value: raw_uniform_code.value };
        assert_eq!(plan.open(&state, &claims, Some(&uniform_claim), &mut BinTranscript::new(b"uniform-row")), Err(BinPcsError::Claims.into()));
        assert_eq!(plan.verify(&commitment, &claims, Some(&uniform_claim), &raw_u_proof, &mut BinTranscript::new(b"uniform-row")), Err(BinPcsError::Claims));

        // (c) Short evaluation claim point `z.len() == 3` (would panic in `code_point`'s `z.split_at(6)` without pre-check).
        let short_claims = vec![(vec![BinExt::ZERO; 3], BinExt::ZERO)];
        assert!(std::panic::catch_unwind(|| plan.code_point(&short_claims[0].0)).is_err(), "code_point itself panics on len 3");
        assert_eq!(plan.open(&state, &short_claims, None, &mut BinTranscript::new(b"short")), Err(BinPcsError::Claims.into()));
        assert_eq!(plan.verify(&commitment, &short_claims, None, &honest_proof, &mut BinTranscript::new(b"short")), Err(BinPcsError::Claims));
    }
}
