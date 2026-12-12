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
//! [`UniformPlan::general_position`] computes the two ranks. They are functions of the public
//! claim points and word-claim weights, the verifier's coins and the opened positions, and of
//! nothing in the table; when they hold, two tables with any data have the same `F`, `S` and `LR`
//! under a translation of the uniform words. [`UniformPlan::open`] refuses to return a proof when
//! they do not ([`UniformError::GeneralPosition`]): the caller draws new uniform words or stops.
//! Not covered by this: the stage-0 Merkle siblings (hashes of unopened fibers, each with at
//! least `64 (2^s - q)` uniform bits a data row behind it) and Fiat-Shamir.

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

/// The lane evaluations of the coefficients `coeffs` at the monomials of `z_hi`, as the `320`
/// words `c_k = sum_u bit_k(s_u) X^u` the verifier packs them into.
pub(super) fn lane_words(coeffs: &[GF2_64], z_hi: &[BinExt]) -> Vec<GF2_64> {
    let lanes = lane_evals_by(coeffs.len(), 1, |c| coeffs[c].0, &StreamingEq::new_monomial(z_hi))[0];
    (0..320).map(|k| GF2_64((0..64).fold(0u64, |ck, u| ck | (lanes[u].bit(k) << u)))).collect()
}

/// The five `GF(2^64)` limbs of each element.
fn limbs(xs: &[BinExt]) -> impl Iterator<Item = GF2_64> + '_ {
    xs.iter().flat_map(|e| e.0)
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
        // `ceil(5 / (J - 5))`, `J - 5` of them independent; the check takes every syzygy of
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

    /// Whether the coins of an opening are in general position for this layout: the two ranks of
    /// the module's header. `claims` and `words` are the opening's (committed indices); nothing of
    /// the table is read.
    pub fn general_position(&self, claims: &[(Vec<BinExt>, BinExt)], words: Option<&WordClaim>, coins: &OpeningCoins) -> bool {
        let (f0, j, rows) = (self.f0(), self.uniform_rows, self.rows());
        let Some((deg, multiples, col_bits)) = self.check_shape(claims.len(), coins.queries.len()) else { return false };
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
            return false;
        }

        // Step 3: the syzygies of degree below `deg`, times `V w^e`.
        let syzygies = null_space(Self::pencil(&weights, deg), j * deg);
        if syzygies.is_empty() {
            return false;
        }
        let cols = 1usize << col_bits;
        let scales = subs.times_y_scales(f0, col_bits);
        let times_w = |p: &[GF2_64]| -> Vec<GF2_64> {
            let lifted: Vec<BinExt> = p.iter().map(|&x| BinExt::from_gf64(x)).collect();
            debug_assert_eq!(times_y_high(&lifted, &scales), BinExt::ZERO, "the product stays below the last column");
            times_y(&lifted, &scales).iter().map(|e| e.0[0]).collect()
        };
        // `vw[e] = V(w) w^e`, `V = prod_o (w - w_o)` over the opened fibers.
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
        let monos = monos_of(col_bits);
        let need = 320 * claims.len() + 20 * f0;
        let columns: Vec<Vec<GF2_64>> = par::map_range(syzygies.len() * multiples, 1, |i| {
            let (sigma, e) = (&syzygies[i / multiples], i % multiples);
            let mut table = vec![GF2_64::ZERO; cols << f0];
            for d in 0..deg {
                for v in 0..j {
                    let s = sigma[d * j + v];
                    if s != GF2_64::ZERO {
                        let u = rows - j + v;
                        vw[e + d].iter().enumerate().for_each(|(c, &x)| table[(c << f0) | u] ^= s * x);
                    }
                }
            }
            let (rounds, poly) = first_stage(&table, &monos, &phi, dual.as_ref(), folds, &subs);
            debug_assert!(poly.iter().all(|&x| x == BinExt::ZERO), "a syzygy times V leaves the stage's polynomial alone");
            let mut out = Vec::with_capacity(need);
            for (z, _) in claims {
                out.extend(lane_words(&table, &z[6..6 + f0 + col_bits]));
            }
            out.extend(limbs(rounds.as_flattened()));
            out
        });
        // The sum-check ties the lanes and rounds to the stage's polynomial by one relation (its
        // claim after the stage is a function of that polynomial), so on tables that leave the
        // polynomial and the word claim alone they span `need - 5` words at most, and these tables
        // have to span all of that.
        let mut by_view: Vec<Vec<GF2_64>> = (0..need).map(|r| columns.iter().map(|c| c[r]).collect()).collect();
        eliminate(&mut by_view, columns.len()).len() == need - 5
    }
}
