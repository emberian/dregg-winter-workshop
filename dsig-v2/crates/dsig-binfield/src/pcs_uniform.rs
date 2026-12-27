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
//! (`BinPcsParams::domain_offset`).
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

#[path = "pcs_uniform_checks.rs"]
mod coin_checks;
#[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
use crate::clmul::wasm_clmul;

/// Minimum wholly uniform rows (`J = 16`) required for 128-bit hiding plans ([`UniformPlan::new`],
/// [`UniformPlan::default_128`]). At `J = 8..10` the first-rank failure probability exceeds
/// `2^-128` (`> 2^-65` at `J = 10`); for `J >= 16` it is bounded by `< 10 * 2^-256 < 2^-252`.
pub const MIN_UNIFORM_ROWS_128: usize = 16;

/// Minimum wholly uniform rows (`J = 8`) for toy/small-shape unit tests (`f0 = 4`, `rows = 16`).
/// Never satisfies the 128-bit first-rank failure bound.
pub const MIN_UNIFORM_ROWS_TOY: usize = 8;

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
    /// The layout cannot accommodate the requested claim count and query budget
    /// (`check_shape(claims.len(), max_queries)` is `None`): no coin draw can pass
    /// [`UniformPlan::general_position`], so callers must fail immediately instead of retrying.
    InfeasibleShape,
    /// The coins drawn are not in general position for this layout: the uniform words do not
    /// provably explain the view. Depends on public values only; callers may redraw uniform words
    /// and retry.
    GeneralPosition,
}

impl From<BinPcsError> for UniformError {
    fn from(e: BinPcsError) -> Self {
        UniformError::Pcs(e)
    }
}

/// Flat contiguous row-major matrix over `GF(2^64)` (`rows * cols` elements, zero nested heap
/// allocations) with SIMD carryless row-XOR-FMA elimination.
pub(super) struct FlatMatrix {
    pub(super) data: Vec<GF2_64>,
    pub(super) rows: usize,
    pub(super) cols: usize,
}

impl FlatMatrix {
    pub(super) fn zeros(rows: usize, cols: usize) -> Self {
        Self { data: vec![GF2_64::ZERO; rows * cols], rows, cols }
    }

    #[inline]
    fn row(&self, r: usize) -> &[GF2_64] {
        let start = r * self.cols;
        &self.data[start..start + self.cols]
    }

    #[inline]
    fn row_mut(&mut self, r: usize) -> &mut [GF2_64] {
        let start = r * self.cols;
        &mut self.data[start..start + self.cols]
    }

    /// Swap rows `a` and `b` in-place from column `from_col` onward (zero allocations).
    #[inline]
    fn swap_rows_from(&mut self, a: usize, b: usize, from_col: usize) {
        if a == b {
            return;
        }
        let (lo, hi) = if a < b { (a, b) } else { (b, a) };
        let cols = self.cols;
        let (top, bot) = self.data.split_at_mut(hi * cols);
        top[lo * cols + from_col..(lo + 1) * cols].swap_with_slice(&mut bot[from_col..cols]);
    }

    /// Forward elimination on the first `n` columns to reduced echelon form using SIMD carryless
    /// row-XOR-FMA (`crate::clmul::gf64_mul_add_slice`) and zero row clones; returns the pivot
    /// column of each leading row.
    fn eliminate(&mut self, n: usize) -> Vec<usize> {
        let rows = self.rows;
        let cols = self.cols;
        let mut pivots = Vec::with_capacity(rows.min(n));
        for c in 0..n {
            let r = pivots.len();
            if r == rows {
                break;
            }
            let Some(p) = (r..rows).find(|&i| self.data[i * cols + c] != GF2_64::ZERO) else {
                continue;
            };
            self.swap_rows_from(r, p, c);
            let inv = self.data[r * cols + c].inverse();
            crate::clmul::gf64_scale_slice(&mut self.data[r * cols + c..(r + 1) * cols], inv);

            // Split around pivot row `r` so `lead` is borrowed without cloning while eliminating
            // all rows above and below `r`. Avoid per-column thread barriers on small matrices.
            let (before_and_lead, after) = self.data.split_at_mut((r + 1) * cols);
            let (before, lead_full) = before_and_lead.split_at_mut(r * cols);
            let lead = &lead_full[c..cols];
            for row in before.chunks_exact_mut(cols) {
                let f = row[c];
                if f != GF2_64::ZERO {
                    crate::clmul::gf64_mul_add_slice(&mut row[c..cols], lead, f);
                }
            }
            for row in after.chunks_exact_mut(cols) {
                let f = row[c];
                if f != GF2_64::ZERO {
                    crate::clmul::gf64_mul_add_slice(&mut row[c..cols], lead, f);
                }
            }
            pivots.push(c);
        }
        pivots
    }

    /// Forward row-echelon elimination (upper triangular, skipping back-elimination above pivots)
    /// on the first `n` columns; returns the pivot column of each leading row. Used by lazy
    /// null-space extraction in [`UniformPlan::pad_matrix_rank`] where only `<= E::WORDS` free columns
    /// need back-substitution.
    fn forward_echelon(&mut self, n: usize) -> Vec<usize> {
        let rows = self.rows;
        let cols = self.cols;
        let mut pivots = Vec::with_capacity(rows.min(n));
        for c in 0..n {
            let r = pivots.len();
            if r == rows {
                break;
            }
            let Some(p) = (r..rows).find(|&i| self.data[i * cols + c] != GF2_64::ZERO) else {
                continue;
            };
            self.swap_rows_from(r, p, c);
            let inv = self.data[r * cols + c].inverse();
            crate::clmul::gf64_scale_slice(&mut self.data[r * cols + c..(r + 1) * cols], inv);
            let (top, after) = self.data.split_at_mut((r + 1) * cols);
            let lead = &top[r * cols + c..(r + 1) * cols];
            for row in after.chunks_exact_mut(cols) {
                let f = row[c];
                if f != GF2_64::ZERO {
                    crate::clmul::gf64_mul_add_slice(&mut row[c..cols], lead, f);
                }
            }
            pivots.push(c);
        }
        pivots
    }

    /// Right-looking blocked (`B = 32`) forward Gaussian elimination over `GF(2^64)` returning
    /// the exact rank on the first `n` columns.
    ///
    /// Factors each 32-column panel in L1 cache while storing multipliers in-place in the
    /// eliminated pivot columns, then updates the trailing submatrix in a single cache-friendly
    /// parallel pass per panel (`<= ceil(n / 32)` dispatches instead of `n`).
    pub(super) fn forward_rank(&mut self, n: usize) -> usize {
        const BLOCK: usize = 32;
        let rows = self.rows;
        let cols = self.cols;
        if rows >= BLOCK
            && n >= BLOCK
            && rows.saturating_mul(cols).saturating_mul(n) >= (1 << 18)
            && let Some(rk) = try_accel_forward_rank_gf64(&self.data, rows, cols, n)
        {
            return rk;
        }
        if n == cols && let Some(device) = code_device::device_for_products(rows * cols * rows.min(cols) / 3) {
            return code_device::certified_rank(device.as_ref(), &self.data, rows, cols);
        }
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        if rows >= BLOCK && n >= BLOCK {
            return crate::gf256_rank::forward_rank_gf64(&self.data, rows, cols, n);
        }
        #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
        if rows >= BLOCK && n >= BLOCK && crate::clmul::clmul_tier() == "portable" {
            return crate::gf256_rank::forward_rank_gf64(&self.data, rows, cols, n);
        }
        let mut r = 0usize;
        let mut c0 = 0usize;
        let mut panel_cols = [0usize; BLOCK];
        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
        let mut panel_nibs = Vec::new();

        while c0 < n && r < rows {
            let c_end = (c0 + BLOCK).min(n);
            let r0 = r;
            let mut cnt = 0usize;

            for c in c0..c_end {
                if r == rows {
                    break;
                }
                let Some(p) = (r..rows).find(|&i| self.data[i * cols + c] != GF2_64::ZERO) else {
                    continue;
                };
                self.swap_rows_from(r, p, c0);

                // Bring pivot row `r`'s trailing columns `[c_end..cols]` up to date against the
                // `cnt` earlier pivots of this panel before scaling row `r`.
                if cnt > 0 && c_end < cols {
                    let (prev_pivs, cur_and_rest) = self.data.split_at_mut(r * cols);
                    let cur_row = &mut cur_and_rest[..cols];
                    let mut fs = [GF2_64::ZERO; BLOCK];
                    fs.iter_mut().zip(&panel_cols[..cnt]).for_each(|(f, &pc)| *f = cur_row[pc]);
                    crate::clmul::gf64_mul_add_rows(&mut cur_row[c_end..cols], &prev_pivs[r0 * cols + c_end..], cols, &fs[..cnt]);
                }

                let inv = self.data[r * cols + c].inverse();
                let (top, after) = self.data.split_at_mut((r + 1) * cols);
                let lead_full = &mut top[r * cols..(r + 1) * cols];
                crate::clmul::gf64_scale_slice(&mut lead_full[c..cols], inv);
                let lead_panel = &lead_full[c + 1..c_end];

                // Eliminate only the remaining panel columns `(c + 1)..c_end` below row `r`,
                // preserving the multiplier `f = row[c]` in-place for the blocked trailing update.
                if c + 1 < c_end {
                    for row in after.chunks_exact_mut(cols) {
                        let f = row[c];
                        if f != GF2_64::ZERO {
                            crate::clmul::gf64_mul_add_slice(&mut row[c + 1..c_end], lead_panel, f);
                        }
                    }
                }
                panel_cols[cnt] = c;
                cnt += 1;
                r += 1;
            }

            // Blocked trailing-matrix update on `[c_end..cols]` for all remaining rows `r..rows`.
            if cnt > 0 && r < rows && c_end < cols {
                let (piv_block_all, trailing) = self.data.split_at_mut(r * cols);
                let piv_block = &piv_block_all[r0 * cols..r * cols];
                let pcs = &panel_cols[..cnt];
                #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
                {
                    // Split each pivot word once. Adjacent entries in a column are consumed
                    // together for each trailing row, including panels with missing pivots.
                    panel_nibs.clear();
                    for j in c_end..cols {
                        panel_nibs.extend((0..cnt).map(|k| wasm_clmul::nibbles_v128(piv_block[k * cols + j].0)));
                    }
                }
                let update_band = |band: &mut [GF2_64]| {
                    let mut fs = [GF2_64::ZERO; BLOCK];
                    for row in band.chunks_exact_mut(cols) {
                        fs.iter_mut().zip(pcs).for_each(|(f, &pc)| *f = row[pc]);
                        #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
                        wasm_clmul::mul_add_rows(&mut row[c_end..], &fs[..cnt], |k, j| panel_nibs[j * cnt + k]);
                        #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
                        crate::clmul::gf64_mul_add_rows(&mut row[c_end..cols], &piv_block[c_end..], cols, &fs[..cnt]);
                    }
                };
                let work = (rows - r) * (cols - c_end) * cnt;
                if work >= (1 << 17) && (rows - r) >= 32 {
                    par::for_each_aligned_chunk_mut(trailing, cols, 16, |_, part| update_band(part));
                } else {
                    update_band(trailing);
                }
            }
            c0 = c_end;
        }
        r
    }
}

/// Forward elimination of `rows` on their first `n` columns to reduced echelon form; the pivot
/// column of each leading row. Uses zero-clone `split_at_mut` borrowing and SIMD carryless
/// row-XOR-FMA (`crate::clmul::gf64_mul_add_slice`).
#[cfg(any(test, feature = "row-lab"))]
pub(super) fn eliminate(rows: &mut [Vec<GF2_64>], n: usize) -> Vec<usize> {
    let mut pivots = Vec::with_capacity(rows.len().min(n));
    for c in 0..n {
        let r = pivots.len();
        if r == rows.len() {
            break;
        }
        let Some(p) = (r..rows.len()).find(|&i| rows[i][c] != GF2_64::ZERO) else { continue };
        rows.swap(r, p);
        let inv = rows[r][c].inverse();
        crate::clmul::gf64_scale_slice(&mut rows[r][c..], inv);
        let (before_and_lead, after) = rows.split_at_mut(r + 1);
        let (before, lead_slot) = before_and_lead.split_at_mut(r);
        let lead = &lead_slot[0][c..];
        for row in before.iter_mut() {
            let f = row[c];
            if f != GF2_64::ZERO {
                crate::clmul::gf64_mul_add_slice(&mut row[c..], lead, f);
            }
        }
        for row in after.iter_mut() {
            let f = row[c];
            if f != GF2_64::ZERO {
                crate::clmul::gf64_mul_add_slice(&mut row[c..], lead, f);
            }
        }
        pivots.push(c);
    }
    pivots
}

/// A basis of `{x : mat x = 0}` for a flat `m x n` matrix `mat`.
fn null_space_flat(mut mat: FlatMatrix, n: usize) -> Vec<Vec<GF2_64>> {
    let pivots = mat.eliminate(n);
    let mut is_pivot = vec![false; n];
    pivots.iter().for_each(|&c| is_pivot[c] = true);
    (0..n)
        .filter(|&c| !is_pivot[c])
        .map(|free| {
            let mut x = vec![GF2_64::ZERO; n];
            x[free] = GF2_64::ONE;
            for (i, &c) in pivots.iter().enumerate() {
                x[c] = mat.row(i)[free];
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
pub(super) fn first_stage<E: ChallengeField>(
    coeffs: &[GF2_64],
    monos: &[(StreamingEq<E>, E)],
    phi: &PhiLut<E>,
    extra: Option<&WordDual<E>>,
    folds: &[(E, E)],
    subs: &Subspaces,
) -> (Vec<[E; 4]>, Vec<E>) {
    let k = coeffs.len().trailing_zeros() as usize;
    let scales_at = |step: usize| subs.times_y_scales(step + 1, k - step - 1);
    let mut scales = scales_at(0);
    let (mut w_table, mut msg) = first_round(coeffs, monos, phi, &scales, extra);
    let mut p_cur: Vec<E> = Vec::new();
    let mut high = E::ZERO;
    let mut rounds = Vec::with_capacity(folds.len());
    for (step, &(alpha, beta)) in folds.iter().enumerate() {
        let m = k - step - 1;
        let (c, e) = msg;
        rounds.push([c[0], c[1], e[0], e[1]]);
        let top = if step == 0 { E::from_gf64(coeffs[coeffs.len() - 1]) } else { p_cur[p_cur.len() - 1] };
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

/// Write one 64-bit word per bit position of the challenge field.
pub(super) fn pack_lanes_into<E: ChallengeField>(lanes: &[E; 64], out: &mut [GF2_64]) {
    debug_assert_eq!(out.len(), E::BITS);
    // One 64-by-64 transpose per limb. Bit k of input word u becomes
    // bit u of output word k. Every output word is overwritten.
    for (l, block) in crate::gf64::as_words_mut(out).as_chunks_mut::<64>().0.iter_mut().enumerate() {
        for (word, lane) in block.iter_mut().zip(lanes) {
            *word = lane.words()[l].0;
        }
        transpose64(block);
    }
}

/// The `64 WORDS` words `c_k = sum_u bit_k(s_u) X^u` the verifier packs 64 lane values into.
pub(super) fn pack_lanes<E: ChallengeField>(lanes: &[E; 64]) -> Vec<GF2_64> {
    let mut out = vec![GF2_64::ZERO; E::BITS];
    pack_lanes_into(lanes, &mut out);
    out
}

/// Entry `2 j + 1` of the transpose of `p -> low(Y p_o)` ([`times_y_odd_ext`]) applied to `a`:
/// `low(Y p_o)[x] = A_r (p_o[x - 1] + p_o[x + 2^r - 1])` for `x = 2^r y`, `y` odd, so `p_o[j]`
/// is read by `x = j + 1` and by `x = j + 1 - 2^r` for each `r` below the trailing zeros of
/// `j + 1`.
fn times_y_odd_transpose<E: ChallengeField>(a: &[E], j: usize, scales: &[GF2_64]) -> E {
    let tz = (j + 1).trailing_zeros() as usize;
    let scaled = |v: E, r: usize| if r == 0 { v } else { v.mul_gf64(scales[r]) };
    let mut out = if j + 1 < a.len() { scaled(a[j + 1], tz) } else { E::ZERO };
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
#[cfg(test)]
pub(super) fn stage_rounds_transpose<E: ChallengeField>(
    w: Vec<E>,
    folds: &[(E, E)],
    subs: &Subspaces,
    len: usize,
    index: impl Fn(usize) -> usize + Sync,
) -> Vec<Vec<E>> {
    let k = w.len().trailing_zeros() as usize;
    let mut weights = vec![w];
    for &(alpha, _) in &folds[..folds.len() - 1] {
        let folded = weights.last().unwrap().chunks_exact(2).map(|p| p[0] ^ p[1] ^ (alpha * p[0])).collect();
        weights.push(folded);
    }
    let mut held: Vec<Vec<E>> = Vec::new();
    for (t, &(alpha, beta)) in folds.iter().enumerate().rev() {
        let w = &weights[t];
        let h = w.len() / 2;
        let scales = subs.times_y_scales(t + 1, k - t - 1);
        let we: Vec<E> = (0..h).map(|x| w[2 * x]).collect();
        let ws: Vec<E> = (0..h).map(|x| w[2 * x] ^ w[2 * x + 1]).collect();
        let entries = if t == 0 { len } else { 2 * h };
        let count = 4 + held.len();
        let build_row = |f: usize| -> Vec<E> {
            (0..entries)
                .map(|i| {
                    let idx = if t == 0 { index(i) } else { i };
                    let (j, odd) = (idx >> 1, idx & 1 == 1);
                    match (f, odd) {
                        (0, false) => ws[j],
                        (1, true) => we[j],
                        (2, true) => times_y_odd_transpose(&ws, j, &scales),
                        (3, true) => times_y_odd_transpose(&we, j, &scales),
                        (0..=3, _) => E::ZERO,
                        (_, false) => held[f - 4][j],
                        (_, true) => (alpha * held[f - 4][j]) ^ (beta * times_y_odd_transpose(&held[f - 4], j, &scales)),
                    }
                })
                .collect()
        };
        let next = if count * entries < (1 << 15) {
            (0..count).map(build_row).collect()
        } else {
            par::map_range(count, 1, build_row)
        };
        held = next;
    }
    held
}

/// Compute only the first `need_len` entries of [`first_round_blocks`] (`full_n` a power of two,
/// `need_len <= full_n`), using the exact same power-of-two block size so `WordDual::add_to_block`
/// and `StreamingEq::lo_table` see identical block alignment.
fn first_round_blocks_prefix<E: ChallengeField>(
    full_n: usize,
    need_len: usize,
    monos: &[(StreamingEq<E>, E)],
    phi: &PhiLut<E>,
    extra: Option<&WordDual<E>>,
) -> Vec<E> {
    assert!(full_n.is_power_of_two() && need_len <= full_n);
    let len = (2 * FOLD_BLOCK).min(full_n);
    let n_blocks = need_len.div_ceil(len);
    let total = n_blocks * len;
    let mut w: Vec<E> = Vec::with_capacity(total);
    let out = par::DisjointOut::new(&mut w, total);
    let fill_blk = |blk: usize, u: &mut [E], wb: &mut [E]| {
        let at = blk * len;
        u.fill(E::ZERO);
        for (mono, power) in monos {
            let lo = mono.lo_table();
            for b in (0..len).step_by(lo.len()) {
                let s = *power * mono.block_scale((at + b) / lo.len());
                if s != E::ZERO {
                    mul_add_slice(s, lo, &mut u[b..b + lo.len()]);
                }
            }
        }
        wb.fill(E::ZERO);
        phi.apply_xor_slice(u, wb);
        if let Some(extra) = extra {
            extra.add_to_block(at, wb);
        }
        // SAFETY: block `blk` alone writes entries `at .. at + len <= total` of `w`.
        unsafe { out.put(at, wb) };
    };
    if n_blocks <= 2 {
        let mut u = vec![E::ZERO; len];
        let mut wb = vec![E::ZERO; len];
        for blk in 0..n_blocks {
            fill_blk(blk, &mut u, &mut wb);
        }
    } else {
        par::fold_range(
            n_blocks,
            1,
            || (vec![E::ZERO; len], vec![E::ZERO; len]),
            |(mut u, mut wb), blk| {
                fill_blk(blk, &mut u, &mut wb);
                (u, wb)
            },
            |(u, wb), _| (u, wb),
        );
    }
    // SAFETY: every block `0..n_blocks` filled its disjoint `len`-slice.
    unsafe { w.set_len(total) };
    w.truncate(need_len);
    w
}

/// Exact prefix-truncated [`stage_rounds_transpose`] for [`UniformPlan::family`]:
/// returns `out[b][v * max_len + c]` for `b < 4 * f0`, `v < j`, `c < max_len` (bit-identical to
/// `stage_rounds_transpose` at `index = (c << f0) | (rows - j + v)`). Because
/// [`times_y_odd_transpose`] at `j` reads no index above `j + 1`, every intermediate fold layer
/// only needs its first `~ (max_len << (f0 - t))` entries instead of `cols << (f0 - t)`.
#[allow(clippy::too_many_arguments)]
fn stage_rounds_transpose_prefix<E: ChallengeField>(
    full_n: usize,
    folds: &[(E, E)],
    subs: &Subspaces,
    monos: &[(StreamingEq<E>, E)],
    phi: &PhiLut<E>,
    extra: Option<&WordDual<E>>,
    rows: usize,
    j_rows: usize,
    max_len: usize,
) -> Vec<Vec<E>> {
    let f0 = folds.len();
    assert!(f0 >= 1 && full_n.is_power_of_two() && max_len >= 1);
    let k = full_n.trailing_zeros() as usize;

    // Exact active prefix lengths at each layer `t = 0..f0`.
    let mut need_held = vec![0usize; f0];
    let mut need_sub = vec![0usize; f0];
    // At `t = 0`: max `idx = ((max_len - 1) << f0) | (rows - 1) = (max_len << f0) - 1`.
    let max_j0 = ((max_len << f0) - 1) >> 1;
    need_sub[0] = (max_j0 + 2).min(full_n >> 1);
    for t in 1..f0 {
        need_held[t] = need_sub[t - 1];
        let max_jt = (need_held[t] - 1) >> 1;
        need_sub[t] = (max_jt + 2).min(full_n >> (t + 1));
    }

    let mut need_w = vec![0usize; f0];
    need_w[f0 - 1] = (2 * need_sub[f0 - 1]).min(full_n >> (f0 - 1));
    for t in (0..f0 - 1).rev() {
        need_w[t] = (2 * need_sub[t]).max(2 * need_w[t + 1]).min(full_n >> t);
    }

    let w0 = first_round_blocks_prefix(full_n, need_w[0], monos, phi, extra);
    let mut weights = Vec::with_capacity(f0);
    weights.push(w0);
    for (t, &(alpha, _)) in folds[..f0 - 1].iter().enumerate() {
        let prev = &weights[t][..2 * need_w[t + 1]];
        let folded: Vec<E> = prev.chunks_exact(2).map(|p| p[0] ^ p[1] ^ (alpha * p[0])).collect();
        weights.push(folded);
    }

    let mut held: Vec<Vec<E>> = Vec::new();
    for (t, &(alpha, beta)) in folds.iter().enumerate().rev() {
        let w = &weights[t];
        let ns = need_sub[t];
        let scales = subs.times_y_scales(t + 1, k - t - 1);
        let we: Vec<E> = (0..ns).map(|x| w[2 * x]).collect();
        let ws: Vec<E> = (0..ns).map(|x| w[2 * x] ^ w[2 * x + 1]).collect();
        let entries = if t == 0 { j_rows * max_len } else { need_held[t] };
        let count = 4 + held.len();
        let build_row = |f: usize| -> Vec<E> {
            (0..entries)
                .map(|i| {
                    let idx = if t == 0 { ((i % max_len) << f0) | (rows - j_rows + i / max_len) } else { i };
                    let (jj, odd) = (idx >> 1, idx & 1 == 1);
                    match (f, odd) {
                        (0, false) => ws[jj],
                        (1, true) => we[jj],
                        (2, true) => times_y_odd_transpose(&ws, jj, &scales),
                        (3, true) => times_y_odd_transpose(&we, jj, &scales),
                        (0..=3, _) => E::ZERO,
                        (_, false) => held[f - 4][jj],
                        (_, true) => (alpha * held[f - 4][jj]) ^ (beta * times_y_odd_transpose(&held[f - 4], jj, &scales)),
                    }
                })
                .collect()
        };
        let next = if count * entries < (1 << 15) {
            (0..count).map(build_row).collect()
        } else {
            par::map_range(count, 1, build_row)
        };
        held = next;
    }
    held
}

/// Flat contiguous row-major vectors over `GF(2^64)` in echelon form: row `i` sits at
/// `data[i * cols..(i + 1) * cols]`, is zero before its pivot `pivots[i]`, one there, and zero at
/// every earlier row's pivot. Eliminates all per-row heap allocations and uses SIMD carryless
/// row-XOR-FMA (`crate::clmul::gf64_mul_add_slice`).
struct Echelon {
    data: Vec<GF2_64>,
    cols: usize,
    pivots: Vec<usize>,
}

impl Echelon {
    fn with_capacity(cols: usize, cap_rows: usize) -> Self {
        Self {
            data: Vec::with_capacity(cols * cap_rows),
            cols,
            pivots: Vec::with_capacity(cap_rows),
        }
    }

    #[inline]
    fn rank(&self) -> usize {
        self.pivots.len()
    }

    /// `v` less its components on rows `from..self.rank()`.
    #[inline]
    fn reduce(&self, from: usize, v: &mut [GF2_64]) {
        let cols = self.cols;
        for (idx, &c) in self.pivots[from..].iter().enumerate() {
            let f = v[c];
            if f != GF2_64::ZERO {
                let r = from + idx;
                let row = &self.data[r * cols..(r + 1) * cols];
                crate::clmul::gf64_mul_add_slice(&mut v[c..cols], &row[c..cols], f);
            }
        }
    }

    /// Add one row `v` (length `self.cols`) to the span, returning `true` if independent.
    #[inline]
    fn push_row(&mut self, v: &mut [GF2_64]) -> bool {
        self.reduce(0, v);
        self.insert_reduced(v)
    }

    #[inline]
    fn insert_reduced(&mut self, v: &mut [GF2_64]) -> bool {
        if let Some(c) = v.iter().position(|&x| x != GF2_64::ZERO) {
            let inv = v[c].inverse();
            crate::clmul::gf64_scale_slice(&mut v[c..], inv);
            self.data.extend_from_slice(v);
            self.pivots.push(c);
            true
        } else {
            false
        }
    }

    /// Add a flat contiguous batch of `batch_rows` rows (`batch.len() == batch_rows * self.cols`)
    /// to the span; returns how many were independent. Bypasses worker-pool wakeup for small
    /// batches (`< 2^17` word-ops).
    fn extend_flat(&mut self, batch: &mut [GF2_64], batch_rows: usize) -> usize {
        let cols = self.cols;
        debug_assert_eq!(batch.len(), batch_rows * cols);
        let before = self.rank();
        if before > 0 {
            let work = before.saturating_mul(batch_rows).saturating_mul(cols);
            if work < (1 << 18) || batch_rows < 8 {
                for row in batch.chunks_exact_mut(cols) {
                    self.reduce(0, row);
                }
            } else {
                let this = &*self;
                par::for_each_aligned_chunk_mut(batch, cols, 4, |_, part| {
                    for row in part.chunks_exact_mut(cols) {
                        this.reduce(0, row);
                    }
                });
            }
        }
        for row in batch.chunks_exact_mut(cols) {
            self.reduce(before, row);
            self.insert_reduced(row);
        }
        self.rank() - before
    }
}

/// The tables [`UniformPlan::general_position`] works with at the coins of one opening: uniform
/// rows `sigma_v V w^e` on a power of two of columns, `sigma` a syzygy of the rows' pencil. They have
/// zero opened fibers and leave the polynomial after the first stage at zero
/// (`the_family_is_in_the_kernel_and_its_views_are_the_first_stage`).
pub(super) struct Family<E> {
    /// The uniform rows' weights `(c_v0, c_v1)` in the polynomial after the stage.
    pub(super) weights: Vec<(E, E)>,
    /// Generators of the syzygies of the pencil `(c_v0 + c_v1 w)_v` up to the degree bound:
    /// `(sigma, d)`, `sigma[e J + v]` the coefficient of `w^e` in `sigma_v`, `e < d`; every
    /// syzygy of degree below the bound is a combination of the `sigma w^a`.
    pub(super) generators: Vec<(Vec<GF2_64>, usize)>,
    /// `vw[i] = V w^i` as coefficients (one a column), `V = prod_o (w - w_o)` over the opened fibers.
    pub(super) vw: Vec<Vec<GF2_64>>,
    /// The members `sigma V w^e`, `(generator, e)`, in the order the check takes them.
    pub(super) members: Vec<(usize, usize)>,
    /// Flat row-major `(j * vw.len()) x unit_stride` matrix: row `v * vw.len() + i` holds the
    /// lanes and first-stage rounds, as words, of the table with `vw[i]` in uniform row `v`.
    unit: Vec<GF2_64>,
    unit_stride: usize,
}

impl<E: ChallengeField> Family<E> {
    /// Write the lanes (`320` words a claim) and first-stage rounds (`20` words a round) of
    /// member `m` into `out` (`out.len() == self.unit_stride`), zero-allocation SIMD FMA.
    pub(super) fn view_into(&self, m: usize, out: &mut [GF2_64]) {
        let stride = self.unit_stride;
        debug_assert_eq!(out.len(), stride);
        out.fill(GF2_64::ZERO);
        let (g, e) = self.members[m];
        let (sigma, d) = &self.generators[g];
        let j = self.weights.len();
        let vw_len = self.vw.len();
        for (at, &s) in sigma[..d * j].iter().enumerate() {
            if s != GF2_64::ZERO {
                let row_idx = (at % j) * vw_len + e + at / j;
                let unit = &self.unit[row_idx * stride..(row_idx + 1) * stride];
                crate::clmul::gf64_mul_add_slice(out, unit, s);
            }
        }
    }

    /// The lanes (`320` words a claim) and first-stage rounds (`20` words a round) of member
    /// `m`: the combination of the unit rows' that its rows are.
    pub(super) fn view(&self, m: usize) -> Vec<GF2_64> {
        let mut out = vec![GF2_64::ZERO; self.unit_stride];
        self.view_into(m, &mut out);
        out
    }
}

impl UniformPlan {
    /// Build a 128-bit hiding plan from explicit canonical [`BinPcsParams`] and `uniform_rows`.
    /// Requires `uniform_rows >= MIN_UNIFORM_ROWS_128` (`16`), at least one data row with room
    /// past its pad block (`pad_bits < row_bits`), and a feasible `general_position` shape for one
    /// claim at `params.queries`.
    pub fn from_params(params: BinPcsParams, uniform_rows: usize) -> Result<Self, BinPcsError> {
        let pad_bits = (params.queries + 2).next_power_of_two().trailing_zeros() as usize;
        let plan = Self { params, uniform_rows, pad_bits };
        plan.validate()?;
        Ok(plan)
    }

    /// The plan for a `2^bit_vars`-bit table at `target` with `uniform_rows` uniform rows: the
    /// transparent opening's parameters for that size on the coset `X^d0 + U^(0)`, and a pad block
    /// of `2^s` words a row, `s = ceil(log2(queries + 2))`. [`BinPcsError::Size`] when the rows
    /// are too short to hold a pad block and the columns [`Self::general_position`] works on, or
    /// `uniform_rows` is below [`MIN_UNIFORM_ROWS_128`] (`16`, required so first-rank failure is
    /// `< 10 * 2^-256 < 2^-252` on 128-bit hiding plans). `target` is a tier with one row a size
    /// ([`BinPcsParams::for_target`]); a tier whose rows depend on the destination takes its
    /// hiding rows from [`crate::pcs_plan::hiding_plans`] and [`Self::from_params`].
    pub fn new(bit_vars: usize, target: BinTarget, uniform_rows: usize) -> Result<Self, BinPcsError> {
        Self::from_params(BinPcsParams::for_target(bit_vars, target)?, uniform_rows)
    }

    /// Default 128-bit hiding plan for a `2^bit_vars`-bit table at `target`, pinning
    /// `uniform_rows = MIN_UNIFORM_ROWS_128` (`J = 16`).
    pub fn default_128(bit_vars: usize, target: BinTarget) -> Result<Self, BinPcsError> {
        Self::new(bit_vars, target, MIN_UNIFORM_ROWS_128)
    }

    /// 128-bit hiding plan (`J = 16`) for slab tables of `2^bit_vars` bits: uses the shipped
    /// [`BinPcsParams::for_target`] row for every size that fits its pad block (`bit_vars >= 20`),
    /// and certified lower-rate micro-shapes (`J = 16`, exact `[CWYZ26]` + `[CDHZ25]` accounting)
    /// below `2^20`:
    ///
    /// * `bit_vars == 19`, `Classical128`: rate `1/16`, `f0 = 5`, `final_vars = 8`, `pow_bits = 8`
    ///   (`pad_bits = 7`, `2,048` data words = `2^17` bits, `hiding.md` §5.2).
    /// * `bit_vars == 19`, `Qrom128`: rate `1/32` (`log_inv_rate = 5`), `f0 = 5`, `final_vars = 8`,
    ///   `pow_bits = 8` (`pad_bits = 7`, `2,048` data words, `qrom_bits >= 128.0`), lowering small
    ///   `Standard128` circuits from `2^20` to `2^19` bits.
    /// * `bit_vars == 18`, `Classical128`: rate `1/64` (`log_inv_rate = 6`), `f0 = 5`,
    ///   `final_vars = 7`, `pow_bits = 21` (`pad_bits = 6`, `queries <= 59`, `2^6 - queries >= 5`
    ///   for full 320-bit `E` per-row pad-kernel span, `1,024` data words = `2^16` bits,
    ///   `classical_bits >= 128.0`), halving table size and trimming ~30% proof bytes for tiny
    ///   circuits.
    ///
    /// Note on `bit_vars <= 17` (and `bit_vars == 18` under `Qrom128`): with `J = 16` uniform rows,
    /// `f0 >= 5` forces `row_bits = bit_vars - 6 - f0 <= 6` (`<= 64` words/row), where
    /// `check_shape(1, q)` requires `q + 43 <= 2^row_bits` (`bit_vars = 16` cannot satisfy even
    /// `q = 1`; `bit_vars = 17` forces `q <= 21`, at most `63` RBR bits at rate `1/64`), so no
    /// `log_inv_rate <= 6` hiding opening meets 128-bit security below `bit_vars = 18`
    /// (`Classical128`) or `bit_vars = 19` (`Qrom128`).
    pub fn for_slab_128(bit_vars: usize, target: BinTarget) -> Result<Self, BinPcsError> {
        if let Ok(plan) = Self::default_128(bit_vars, target) {
            return Ok(plan);
        }
        match (bit_vars, target) {
            (19, BinTarget::Classical128) => {
                let params = BinPcsParams::new_with_schedule(19, 4, vec![5], 8, target, 8)?;
                Self::from_params(params, MIN_UNIFORM_ROWS_128)
            }
            (19, BinTarget::Qrom128 | BinTarget::Qrom148) => {
                let params = BinPcsParams::new_with_schedule(19, 5, vec![5], 8, target, 8)?;
                Self::from_params(params, MIN_UNIFORM_ROWS_128)
            }
            (18, BinTarget::Classical128) => {
                // `pow_bits = 21` yields `queries = 59 <= 64 - 5`, leaving `>= 5` spare pad words
                // per data row so every single data row's `pad_null` spans full `E = GF(2^64)^5`
                // (`320` bits of hiding behind every unopened stage-0 Merkle sibling AND full
                // claim-batch residual coverage in whole-proof zero knowledge).
                let params = BinPcsParams::new_with_schedule(18, 6, vec![5], 7, target, 21)?;
                Self::from_params(params, MIN_UNIFORM_ROWS_128)
            }
            _ => Err(BinPcsError::Size),
        }
    }

    /// Toy/test constructor allowing `uniform_rows >= MIN_UNIFORM_ROWS_TOY` (`8`) for comparative
    /// small-row measurements and unit tests only. Does **not** meet the 128-bit first-rank bound
    /// when `uniform_rows < MIN_UNIFORM_ROWS_128`.
    #[cfg(test)]
    pub(super) fn new_toy_for_test(bit_vars: usize, target: BinTarget, uniform_rows: usize) -> Result<Self, BinPcsError> {
        let params = BinPcsParams::for_target(bit_vars, target)?;
        let pad_bits = (params.queries + 2).next_power_of_two().trailing_zeros() as usize;
        let plan = Self { params, uniform_rows, pad_bits };
        if uniform_rows < MIN_UNIFORM_ROWS_TOY || uniform_rows >= plan.rows() || plan.check_shape(1, plan.params.queries).is_none() {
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

    /// The inverse of [`Self::code_index`]: the table index of the word committed at `code_index`.
    pub fn table_index(&self, code_index: usize) -> usize {
        debug_assert!(code_index >> self.params.word_vars == 0, "code_index out of range");
        let f0 = self.f0();
        let u = code_index & ((1 << f0) - 1);
        let y = code_index >> f0;
        (u << self.row_bits()) | y
    }

    /// A point of the table (six bit variables, then the word variables in table order) as a point
    /// of the committed table.
    pub fn code_point<E: ChallengeField>(&self, z: &[E]) -> Vec<E> {
        let (bits, words) = z.split_at(6);
        let (y, u) = words.split_at(self.row_bits());
        [bits, u, y].concat()
    }

    fn code_words<E: ChallengeField>(&self, words: &WordClaim<E>) -> WordClaim<E> {
        WordClaim { terms: words.terms.iter().map(|&(i, w)| (self.code_index(i), w)).collect(), value: words.value }
    }

    fn code_claims<E: ChallengeField>(&self, claims: &[(Vec<E>, E)]) -> Vec<(Vec<E>, E)> {
        claims.iter().map(|(z, v)| (self.code_point(z), *v)).collect()
    }

    /// Commit `table` (table indices; the caller's words, anything at the plan's): the plan's
    /// words are drawn from `uniform`, one call a word, and the temporary secret `code_order`
    /// buffer is wiped before returning.
    pub fn commit(&self, table: &[u64], uniform: impl FnMut() -> u64) -> (BinCommitment, BinProverState) {
        self.try_commit(table, uniform).expect("invalid uniform plan or packed bit word count")
    }

    /// Validate an externally supplied plan and the table before drawing
    /// any uniform words. Only unit tests permit the smaller toy policy.
    pub fn try_commit(&self, table: &[u64], mut uniform: impl FnMut() -> u64) -> Result<(BinCommitment, BinProverState), BinPcsError> {
        #[cfg(test)]
        self.validate_with_min_rows(MIN_UNIFORM_ROWS_TOY)?;
        #[cfg(not(test))]
        self.validate()?;
        if table.len() != 1 << self.params.word_vars {
            return Err(BinPcsError::Size);
        }
        let mut code_order = vec![0u64; table.len()];
        let rows = self.rows();
        let data_rows = rows - self.uniform_rows;
        let row_words = 1 << self.row_bits();
        let pad = 1 << self.pad_bits;
        // Only the reserved words consume the stateful tape, in table order.
        for u in 0..rows {
            let count = if u < data_rows { pad } else { row_words };
            for y in 0..count {
                code_order[y * rows + u] = uniform();
            }
        }
        // Transpose the caller's rectangle into disjoint strips of columns.
        // Walk up to eight source rows at once, writing adjacent output words.
        let grain = (1usize << 14).div_ceil(rows);
        par::for_each_aligned_chunk_mut(&mut code_order[pad * rows..], rows, grain, |off, strip| {
            let first = pad + off / rows;
            for u in (0..data_rows).step_by(8) {
                let end = (u + 8).min(data_rows);
                for (j, column) in strip.chunks_exact_mut(rows).enumerate() {
                    for (k, dst) in column[u..end].iter_mut().enumerate() {
                        *dst = table[(u + k) * row_words + first + j];
                    }
                }
            }
        });
        let res = commit(&self.params, &code_order);
        wipe_words_ct(&mut code_order);
        Ok(res)
    }

    /// Open evaluation claims (points of the table, in table order) and a claim on the table's
    /// words (table indices), after checking that the `(claims.len(), max_queries)` shape is
    /// feasible ([`Self::check_shape`]) and that the coins drawn are in general position
    /// ([`Self::general_position`]).
    ///
    /// Returns [`UniformError::InfeasibleShape`] immediately (before opening or mutating `t`) when
    /// the layout cannot accommodate `claims.len()` at `self.params.queries`, so callers retrying
    /// on [`UniformError::GeneralPosition`] never spin on an infeasible shape.
    /// Validate all structural, hiding (`uniform_rows >= MIN_UNIFORM_ROWS_128`, `uniform_rows < rows()`,
    /// `pad_bits < 64`, `pad_bits < row_bits`), and deployable-target invariants (`H-08`).
    pub fn validate(&self) -> Result<(), BinPcsError> {
        self.validate_with_min_rows(MIN_UNIFORM_ROWS_128)
    }

    fn validate_with_min_rows(&self, min_rows: usize) -> Result<(), BinPcsError> {
        if !self.params.target.is_deployable() {
            return Err(BinPcsError::Shape);
        }
        let canonical = self.params.canonical()?;
        if self.params != canonical || self.params.fold_schedule.is_empty() {
            return Err(BinPcsError::Shape);
        }
        let f0 = self.f0();
        if f0 >= usize::BITS as usize || self.params.word_vars < f0 {
            return Err(BinPcsError::Size);
        }
        let rows = 1usize << f0;
        let row_bits = self.params.word_vars - f0;
        if self.uniform_rows < min_rows
            || self.uniform_rows >= rows
            || self.pad_bits >= 64
            || self.pad_bits >= row_bits
        {
            return Err(BinPcsError::Size);
        }
        let min_pad_null = self.params.target.field_bits() / 64;
        if (1u64 << self.pad_bits).saturating_sub(self.params.queries as u64) < min_pad_null {
            return Err(BinPcsError::Size);
        }
        if self.check_shape(1, self.params.queries).is_none() {
            return Err(BinPcsError::Size);
        }
        Ok(())
    }

    pub fn open<E: ChallengeField>(
        &self,
        state: &BinProverState,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        t: &mut BinTranscript,
    ) -> Result<BinPcsProof<E>, UniformError> {
        self.validate()?;
        self.open_inner(None, state, claims, words, t).map(|(p, _)| p)
    }

    #[cfg(test)]
    pub(super) fn open_toy_for_test<E: ChallengeField>(
        &self,
        state: &BinProverState,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        t: &mut BinTranscript,
    ) -> Result<BinPcsProof<E>, UniformError> {
        self.validate_with_min_rows(MIN_UNIFORM_ROWS_TOY)?;
        self.open_inner(None, state, claims, words, t).map(|(p, _)| p)
    }

    /// [`Self::open`] for an opening inside a proof that already bound `bound` (`Binding::InProof`,
    /// `wire.md` §2.3, `hiding.md` §8 item 5): absorbs no statement words and flushes the duplex
    /// to a block boundary before the lane evaluations.
    pub fn open_bound<E: ChallengeField>(
        &self,
        bound: &BoundStatement,
        state: &BinProverState,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        t: &mut BinTranscript,
    ) -> Result<BinPcsProof<E>, UniformError> {
        self.validate()?;
        self.open_inner(Some(bound), state, claims, words, t).map(|(p, _)| p)
    }

    /// Recode the final merged paths after the ordinary hiding checks.
    #[allow(clippy::too_many_arguments)]
    pub fn open_bound_encoded<E: ChallengeField>(
        &self,
        bound: &BoundStatement,
        state: &BinProverState,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        wire: FiberWire,
        t: &mut BinTranscript,
    ) -> Result<BinPcsProof<E>, UniformError> {
        let (mut proof, coins) = self.open_bound_with_coins(bound, state, claims, words, t)?;
        if wire == FiberWire::Reduced {
            reduced::reduce(&self.params, &mut proof, &coins)?;
        }
        Ok(proof)
    }

    /// An inside-proof opening after a hidden claim batch at its *table-order*
    /// point. The slab reserves whole rows for its bank and the last `J` rows
    /// are a single aligned block. For this layout it suffices to be able to
    /// set each bank row's folded bit value independently while fixing `F`
    /// (`UniformBankRow.bankRow_h4_of_pad_rank`). `S` and `LR` are then repaired
    /// in the last `J` rows, and the final evaluation fixes that block's
    /// aggregate when its top selector is nonzero (`bankRow_all_rounds_zero`).
    ///
    /// The five public checks run together via the Lean-emitted coin program
    /// (`Dsig.Crypto.UniformCoinChecks.emitted_iff_runtimeChecksOk`). The rank kernels
    /// supply counts and can short-circuit at full rank without deciding on retry.
    ///
    /// The raw `c0`/`c2` pairs are dependent. In particular, the first `c0`
    /// after the pad block still multiplies values from the same block.
    /// A rank test on every bit of every pair would always refuse.
    pub fn open_hidden_batch_encoded<E: ChallengeField>(
        &self,
        bound: &BoundStatement,
        state: &BinProverState,
        claim: &(Vec<E>, E),
        words: Option<&WordClaim<E>>,
        wire: FiberWire,
        t: &mut BinTranscript,
    ) -> Result<BinPcsProof<E>, UniformError> {
        self.validate()?;
        if !self.uniform_rows.is_power_of_two()
            || self.pad_bits != (self.params.queries + 2).next_power_of_two().trailing_zeros() as usize
            || (1u64 << self.pad_bits).saturating_sub(self.params.queries as u64) < E::WORDS as u64
        {
            return Err(UniformError::InfeasibleShape);
        }
        let mut trial = t.clone();
        let (mut proof, coins) = self.open_checked(
            Some(bound), state, core::slice::from_ref(claim), words, &mut trial,
            |claims, code_words, coins| self.hidden_checks(&claim.0, claims, code_words, coins),
        )?;
        if wire == FiberWire::Reduced {
            reduced::reduce(&self.params, &mut proof, &coins)?;
        }
        *t = trial;
        Ok(proof)
    }

    /// Pre-emission reference for the differential tests. The high factor used to be
    /// checked inside the rank computation. It is now a separate program instruction.
    #[cfg(test)]
    pub(super) fn pad_row_rank<E: ChallengeField>(&self, point: &[E], queries: &[usize]) -> usize {
        if point[6 + self.pad_bits..6 + self.row_bits()].contains(&E::ONE) {
            return 0;
        }
        self.pad_matrix_rank(point, queries)
    }

    /// Rank over `GF(2)` of the folded bit value on one row's pad kernel.
    /// Every bank row uses this same matrix. The fiber rows are the first
    /// `pad_len` entries of `UniformShiftSolver`'s `fiber_eqs` up to a nonzero
    /// row factor. Dropping that factor preserves the kernel. No witness word
    /// enters, and the space used is independent of the table height.
    fn pad_matrix_rank<E: ChallengeField>(&self, point: &[E], queries: &[usize]) -> usize {
        let s = self.pad_bits;
        let len = 1usize << s;
        let subs = self.params.subspaces(self.params.word_vars + 1);
        let mut mat = FlatMatrix::zeros(queries.len(), len);
        for (i, &o) in queries.iter().enumerate() {
            let row = mat.row_mut(i);
            row[0] = GF2_64::ONE;
            for t in 0..s {
                let y = subs.point(self.f0() + t, o >> t);
                for j in 0..1usize << t {
                    let hi = row[j] * y;
                    row[j + (1 << t)] = hi;
                    row[j] ^= hi;
                }
            }
        }
        // Forward-only echelon + lazy per-free-column back-substitution: stops as soon as `E::BITS`
        // binary pivots are found (typically after only `E::WORDS` = 3 or 5 free columns).
        let pivots = mat.forward_echelon(len);
        let mut is_pivot = vec![false; len];
        for &c in &pivots {
            is_pivot[c] = true;
        }
        // Precompute `eq(point[..6])` and `eq(point[6..6+s])` ONCE instead of per-bit inside `mle_eval_bits`.
        let eq_lo = crate::poly::eq_table(&point[..6]);
        let eq_hi = crate::poly::eq_table(&point[6..6 + s]);
        let mut basis = vec![E::ZERO; E::BITS];
        let mut rank = 0usize;
        let mut k = vec![GF2_64::ZERO; len];
        let mut lane_acc = [E::ZERO; 64];
        for free in (0..len).filter(|&c| !is_pivot[c]) {
            k.fill(GF2_64::ZERO);
            k[free] = GF2_64::ONE;
            for (r, &pc) in pivots.iter().enumerate().rev() {
                let row = mat.row(r);
                let mut acc = row[free];
                for &later_pc in &pivots[r + 1..] {
                    let entry = row[later_pc];
                    let kv = k[later_pc];
                    if entry != GF2_64::ZERO && kv != GF2_64::ZERO {
                        acc ^= entry * kv;
                    }
                }
                k[pc] = acc;
            }
            for bit in 0..64 {
                let scale = GF2_64(1u64 << bit);
                lane_acc.fill(E::ZERO);
                for (y, &x) in k.iter().enumerate() {
                    if x != GF2_64::ZERO {
                        let mut w = (x * scale).0;
                        let ey = eq_hi[y];
                        while w != 0 {
                            lane_acc[w.trailing_zeros() as usize] ^= ey;
                            w &= w - 1;
                        }
                    }
                }
                // Scale BEFORE the bit evaluation. The read is binary
                // linear and need not be homogeneous over `GF(2^64)`.
                let mut v = E::ZERO;
                for b in 0..64 {
                    if lane_acc[b] != E::ZERO {
                        v ^= lane_acc[b] * eq_lo[b];
                    }
                }
                while let Some(p) = v.words().iter().enumerate().find_map(|(i, w)| {
                    (w.0 != 0).then(|| i * 64 + w.0.trailing_zeros() as usize)
                }) {
                    if basis[p] == E::ZERO {
                        basis[p] = v;
                        rank += 1;
                        if rank == E::BITS {
                            return rank;
                        }
                        break;
                    }
                    v ^= basis[p];
                }
            }
        }
        rank
    }

    /// [`Self::open_bound`], also returning the drawn [`OpeningCoins<E>`].
    pub fn open_bound_with_coins<E: ChallengeField>(
        &self,
        bound: &BoundStatement,
        state: &BinProverState,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        t: &mut BinTranscript,
    ) -> Result<(BinPcsProof<E>, OpeningCoins<E>), UniformError> {
        self.validate()?;
        self.open_inner(Some(bound), state, claims, words, t)
    }

    fn open_inner<E: ChallengeField>(
        &self,
        bound: Option<&BoundStatement>,
        state: &BinProverState,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        t: &mut BinTranscript,
    ) -> Result<(BinPcsProof<E>, OpeningCoins<E>), UniformError> {
        self.open_checked(bound, state, claims, words, t, |claims, words, coins| {
            self.general_position(claims, words, coins)
        })
    }

    /// Check the drawn coins before publishing the transcript. The hidden-batch
    /// caller retains the table-order point as well as these code-order claims.
    fn open_checked<E: ChallengeField>(
        &self,
        bound: Option<&BoundStatement>,
        state: &BinProverState,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        t: &mut BinTranscript,
        checks: impl FnOnce(&[(Vec<E>, E)], Option<&WordClaim<E>>, &OpeningCoins<E>) -> bool,
    ) -> Result<(BinPcsProof<E>, OpeningCoins<E>), UniformError> {
        if claims.iter().any(|(z, _)| z.len() != self.params.bit_vars) {
            return Err(BinPcsError::Claims.into());
        }
        if words.is_some_and(|w| w.terms.iter().any(|&(i, _)| i >> self.params.word_vars != 0 || self.is_uniform(i))) {
            return Err(BinPcsError::Claims.into());
        }
        if self.check_shape(claims.len(), self.params.queries).is_none() {
            return Err(UniformError::InfeasibleShape);
        }
        let claims = self.code_claims(claims);
        let words = words.map(|w| self.code_words(w));
        let mut t_try = t.clone();
        let (proof, coins) = match bound {
            Some(b) => open_bound_with_coins(b, state, &claims, words.as_ref(), &mut t_try)?,
            None => open_with_coins(&self.params, state, &claims, words.as_ref(), &mut t_try)?,
        };
        if !checks(&claims, words.as_ref(), &coins) {
            return Err(UniformError::GeneralPosition);
        }
        *t = t_try;
        Ok((proof, coins))
    }

    pub fn verify<E: ChallengeField>(
        &self,
        commitment: &BinCommitment,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        proof: &BinPcsProof<E>,
        t: &mut BinTranscript,
    ) -> Result<(), BinPcsError> {
        self.validate()?;
        self.verify_inner_unchecked(commitment, claims, words, proof, t)
    }

    #[cfg(test)]
    pub(super) fn verify_toy_for_test<E: ChallengeField>(
        &self,
        commitment: &BinCommitment,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        proof: &BinPcsProof<E>,
        t: &mut BinTranscript,
    ) -> Result<(), BinPcsError> {
        self.validate_with_min_rows(MIN_UNIFORM_ROWS_TOY)?;
        self.verify_inner_unchecked(commitment, claims, words, proof, t)
    }

    /// The Rust replay's verdict ([`verify_replay`]) on an opening of this plan under `binding`,
    /// with full fibers: the check a refused opening fails.
    #[cfg(test)]
    pub(super) fn replay_for_test<E: ChallengeField>(
        &self,
        binding: Binding<'_>,
        commitment: &BinCommitment,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        proof: &BinPcsProof<E>,
        t: &mut BinTranscript,
    ) -> Result<(), BinPcsError> {
        let claims = self.code_claims(claims);
        let words = words.map(|w| self.code_words(w));
        verify_replay(binding, &self.params, commitment, &claims, words.as_ref(), proof, FiberWire::Full, t)
    }

    fn verify_inner_unchecked<E: ChallengeField>(
        &self,
        commitment: &BinCommitment,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        proof: &BinPcsProof<E>,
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

    /// [`Self::verify`] for an opening inside a proof that already bound `bound` (`Binding::InProof`).
    pub fn verify_bound<E: ChallengeField>(
        &self,
        bound: &BoundStatement,
        commitment: &BinCommitment,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        proof: &BinPcsProof<E>,
        t: &mut BinTranscript,
    ) -> Result<(), BinPcsError> {
        self.verify_bound_encoded(bound, commitment, claims, words, proof, FiberWire::Full, t)
    }

    /// The enclosing protocol fixes the fiber encoding.
    #[allow(clippy::too_many_arguments)]
    pub fn verify_bound_encoded<E: ChallengeField>(
        &self,
        bound: &BoundStatement,
        commitment: &BinCommitment,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        proof: &BinPcsProof<E>,
        wire: FiberWire,
        t: &mut BinTranscript,
    ) -> Result<(), BinPcsError> {
        self.validate()?;
        if claims.iter().any(|(z, _)| z.len() != self.params.bit_vars) {
            return Err(BinPcsError::Claims);
        }
        if words.is_some_and(|w| w.terms.iter().any(|&(i, _)| i >> self.params.word_vars != 0 || self.is_uniform(i))) {
            return Err(BinPcsError::Claims);
        }
        let claims = self.code_claims(claims);
        let words = words.map(|w| self.code_words(w));
        verify_bound_with_words(bound, commitment, &claims, words.as_ref(), proof, wire, t)
    }

    /// The numbers of [`Self::general_position`] for `claims` evaluation claims and `opened`
    /// opened fibers: the degree bound `D` of the syzygies it uses, how many multiples `w^j` of
    /// each, and `log2` of the columns of the rows it works on; `None` when the pad block or the
    /// row is too short.
    pub fn check_shape(&self, claims: usize, opened: usize) -> Option<(usize, usize, usize)> {
        self.check_shape_at(BinExt::WORDS, claims, opened)
    }

    /// [`Self::check_shape`] at a challenge field of `d` words (`E::WORDS`): the view is
    /// `64 d` words a claim and `4 d` words a round, the pencil `d x J`.
    pub fn check_shape_at(&self, d: usize, claims: usize, opened: usize) -> Option<(usize, usize, usize)> {
        if opened > 1 << self.pad_bits {
            return None;
        }
        let need = (64 * d).checked_mul(claims)?.checked_add((4 * d).checked_mul(self.f0())?)?;
        let j = self.uniform_rows;
        // The syzygies of a `d x J` pencil in general position are generated in degrees up to
        // `ceil(d / (J - d))` by `J - d` of them; the check takes generators of every syzygy of
        // degree below `deg`. (The constant ones alone, which exist from eleven rows on at 320
        // bits, do not span the rounds: measured, `80` of `100` words at `J = 16`.)
        let per_column = j.checked_sub(d).filter(|&p| p > 0)?;
        let deg = d.div_ceil(per_column) + 1;
        let multiples = need.checked_add(24)?.div_ceil(per_column);
        let total = opened.checked_add(multiples)?.checked_add(deg)?;
        let col_bits = total.checked_next_power_of_two()?.trailing_zeros() as usize;
        (col_bits <= self.row_bits()).then_some((deg, multiples, col_bits))
    }

    /// The flat matrix of `sum_v (c_v0 + c_v1 w) e_v(w)` on `e` of degree below `n`, as
    /// `WORDS (n + 1)` rows over `GF(2^64)` on the `J n` coefficients `e_(d, v)` (column `d J + v`).
    fn pencil_flat<E: ChallengeField>(weights: &[(E, E)], n: usize) -> FlatMatrix {
        let (j, w) = (weights.len(), E::WORDS);
        let cols = j * n;
        let mut mat = FlatMatrix::zeros(w * (n + 1), cols);
        for d in 0..n {
            for (v, (c0, c1)) in weights.iter().enumerate() {
                let col = d * j + v;
                for l in 0..w {
                    mat.data[(w * d + l) * cols + col] = c0.words()[l];
                    mat.data[(w * (d + 1) + l) * cols + col] = c1.words()[l];
                }
            }
        }
        mat
    }

    /// Generators of the syzygies of the pencil of degree below `deg`: at each bound, the
    /// syzygies ([`null_space_flat`] of [`Self::pencil_flat`]) that the generators of lower bounds,
    /// times powers of `w`, do not give.
    fn syzygy_generators<E: ChallengeField>(weights: &[(E, E)], deg: usize) -> Vec<(Vec<GF2_64>, usize)> {
        let j = weights.len();
        let mut generators: Vec<(Vec<GF2_64>, usize)> = Vec::new();
        for bound in 1..=deg {
            let width = j * bound;
            let mut known = Echelon::with_capacity(width, width);
            let shifted_count: usize = generators.iter().map(|(_, d)| bound - d + 1).sum();
            if shifted_count > 0 {
                let mut shifted = vec![GF2_64::ZERO; shifted_count * width];
                let mut row_i = 0usize;
                for (sigma, d) in &generators {
                    for a in 0..=bound - d {
                        let dst = &mut shifted[row_i * width..(row_i + 1) * width];
                        dst[a * j..(a + d) * j].copy_from_slice(&sigma[..d * j]);
                        row_i += 1;
                    }
                }
                known.extend_flat(&mut shifted, shifted_count);
            }
            let mut scratch = vec![GF2_64::ZERO; width];
            for sigma in null_space_flat(Self::pencil_flat(weights, bound), width) {
                scratch.copy_from_slice(&sigma);
                if known.push_row(&mut scratch) {
                    generators.push((sigma, bound));
                }
            }
        }
        generators
    }

    /// Uniform rows' Stage-0 affine-fold weights `(c_v0, c_v1)` at fixed coins: the Stage-1
    /// polynomial of each unit uniform row `v in 0..J` after folding `f0` rounds.
    fn uniform_row_weights<E: ChallengeField>(
        &self,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        coins: &OpeningCoins<E>,
    ) -> Vec<(E, E)> {
        let (f0, j, rows) = (self.f0(), self.uniform_rows, self.rows());
        let folds = &coins.folds[..f0];
        let subs = self.params.subspaces(self.params.word_vars + 1);
        let phi = PhiLut::new(&powers_alpha(coins.ring_alpha));
        let mut power = E::ONE;
        let monos1: Vec<(StreamingEq<E>, E)> = claims
            .iter()
            .map(|(z, _)| {
                let m = (StreamingEq::new_monomial(&z[6..6 + f0 + 1]), power);
                power *= coins.eta;
                m
            })
            .collect();
        let dual = words.map(|w| w.dual(power));
        (rows - j..rows)
            .map(|u| {
                let mut unit = vec![GF2_64::ZERO; 2 << f0];
                unit[u] = GF2_64::ONE;
                let (_, poly) = first_stage(&unit, &monos1, &phi, dual.as_ref(), folds, &subs);
                (poly[0], poly[1])
            })
            .collect()
    }

    /// `O(1)` Stage-0 pencil general-position check (`Dsig.Crypto.UniformChar2MaskHvzk`,
    /// `Dsig.Crypto.RowRank.reaches_of_rank`): checks ONLY that the `E::WORDS * (n0 + 1) x (J * n0)`
    /// (`10 x 16` at `BinExt`, `6 x 16` at `BinExt192`) pencil matrix of the `J` uniform rows has
    /// full row rank (`< 0.02 ms`). Sufficient for direct `Char2Mask`-blinded Stage-0 openings
    /// where `LR` (lanes + Stage-0 rounds) is masked directly and H3 (`451 x 420` syzygy rank) is
    /// not needed. Depends solely on public coins `(z, alpha, folds)`.
    pub fn pencil_general_position<E: ChallengeField>(
        &self,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        coins: &OpeningCoins<E>,
    ) -> bool {
        let j = self.uniform_rows;
        if j <= E::WORDS || coins.queries.len() > (1usize << self.pad_bits) {
            return false;
        }
        let weights = self.uniform_row_weights(claims, words, coins);
        let n0 = E::WORDS.div_ceil(j - E::WORDS);
        let mut reach = Self::pencil_flat(&weights, n0);
        reach.eliminate(j * n0).len() == E::WORDS * (n0 + 1)
    }

    /// The check's tables at the coins of an opening ([`Family`]); `None` when the layout has no
    /// room for them, or the rows' pencil does not reach every polynomial at the least degree
    /// bound (step 2 of the module's header), or it has no syzygy. `claims` and `words` are the
    /// opening's (committed indices).
    pub(super) fn family<E: ChallengeField>(&self, claims: &[(Vec<E>, E)], words: Option<&WordClaim<E>>, coins: &OpeningCoins<E>) -> Option<Family<E>> {
        let shape = self.check_shape_at(E::WORDS, claims.len(), coins.queries.len())?;
        // The rows' weights `(c_v0, c_v1)`: the polynomial after the stage of the row that is `1`.
        let weights = self.uniform_row_weights(claims, words, coins);

        // Step 2 of the header: the pencil reaches every polynomial at the least degree it can.
        // A pivot in every row of `eliminate` gives that reach: `Dsig.Crypto.RowRank.reaches_of_rank`
        // (`eliminate` and `pencil_flat` as `RowRank.eliminate`, `RowRank.pencilMat`).
        let j = self.uniform_rows;
        let n0 = E::WORDS.div_ceil(j - E::WORDS);
        let mut reach = Self::pencil_flat(&weights, n0);
        if reach.eliminate(j * n0).len() != E::WORDS * (n0 + 1) {
            return None;
        }
        self.family_from_weights(claims, words, coins, weights, shape)
    }

    /// No pencil decision here. Hidden batches obtain it from the emitted program.
    fn family_from_weights<E: ChallengeField>(
        &self, claims: &[(Vec<E>, E)], words: Option<&WordClaim<E>>, coins: &OpeningCoins<E>,
        weights: Vec<(E, E)>, (deg, multiples, col_bits): (usize, usize, usize),
    ) -> Option<Family<E>> {
        let (f0, j, rows) = (self.f0(), self.uniform_rows, self.rows());
        let folds = &coins.folds[..f0];
        let subs = self.params.subspaces(self.params.word_vars + 1);
        let phi = PhiLut::new(&powers_alpha(coins.ring_alpha));
        let mut eta_pow = E::ONE;
        // The weight of a table of `2^cols` columns: the claims' monomials on its variables.
        let monos_of = |cols: usize| -> Vec<(StreamingEq<E>, E)> {
            let mut power = E::ONE;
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

        let generators = Self::syzygy_generators(&weights, deg);
        if generators.is_empty() {
            return None;
        }
        let members = (0..multiples).flat_map(|e| (0..generators.len()).map(move |g| (g, e))).collect();

        let cols = 1usize << col_bits;
        let vw_len = multiples + deg - 1;
        let q_len = coins.queries.len();
        let max_len = (q_len + vw_len).min(cols);
        let scales = subs.times_y_scales(f0, col_bits);
        let times_w = |p: &[GF2_64], cur_len: usize| -> Vec<GF2_64> {
            let mut out = vec![GF2_64::ZERO; max_len];
            let limit = (cur_len + 1).min(max_len);
            for x in 1..limit {
                let r = x.trailing_zeros() as usize;
                let hi_idx = x + (1usize << r) - 1;
                let hi = if hi_idx < cur_len { p[hi_idx] } else { GF2_64::ZERO };
                let diff = p[x - 1] ^ hi;
                out[x] = if r == 0 { diff } else { diff * scales[r] };
            }
            out
        };
        // `vw[i] = V(w) w^i`, `V = prod_o (w - w_o)` over the opened fibers, truncated to its exact
        // active support `0..max_len` (all entries `>= q_len + i + 1` are identically zero).
        let mut v = vec![GF2_64::ZERO; max_len];
        v[0] = GF2_64::ONE;
        let mut v_len = 1usize;
        for &o in &coins.queries {
            let w_o = subs.point(f0, o);
            let shifted = times_w(&v, v_len);
            crate::clmul::gf64_scale_slice(&mut v[..v_len], w_o);
            let next_len = (v_len + 1).min(max_len);
            v[..next_len].iter_mut().zip(&shifted[..next_len]).for_each(|(a, &b)| *a ^= b);
            v_len = next_len;
        }
        let mut vw = Vec::with_capacity(vw_len);
        vw.push(v);
        let mut cur_len = v_len;
        for _ in 1..vw_len {
            let next = times_w(vw.last().unwrap(), cur_len);
            cur_len = (cur_len + 1).min(max_len);
            vw.push(next);
        }

        // The view of `vw[i]` in uniform row `v`, stored flat in a single `(j * vw.len()) x stride`
        // row-major buffer. Its lanes at a claim's point are those of the column vector at the
        // point's column coordinates, times the row's monomial. Since `vw[i][c] == 0` for
        // `c >= q_len + i + 1`, only the active prefix `0..len` contributes to each lane!
        let unit_stride = E::BITS * claims.len() + 4 * E::WORDS * f0;
        let unit_rows = j * vw_len;
        let mut unit = vec![GF2_64::ZERO; unit_rows * unit_stride];
        for (c_idx, (z, _)) in claims.iter().enumerate() {
            let columns = StreamingEq::new_monomial(&z[6 + f0..6 + f0 + col_bits]);
            let lo = columns.lo_table();
            let lo_len = lo.len();
            let col_monos: Vec<E> = if max_len <= lo_len {
                lo[..max_len].to_vec()
            } else {
                (0..max_len).map(|c| lo[c & (lo_len - 1)] * columns.block_scale(c / lo_len)).collect()
            };
            let lanes: Vec<[E; 64]> = par::map_range(vw_len, 1, |i| {
                let len = (q_len + i + 1).min(max_len);
                let mut acc = [E::ZERO; 64];
                let mut base = 0usize;
                while base < len {
                    let take = (len - base).min(64);
                    let mut block = [0u64; 64];
                    for u in 0..take {
                        block[u] = vw[i][base + u].0;
                    }
                    transpose64(&mut block);
                    for (bit, &mask_word) in block.iter().enumerate() {
                        let mut m = mask_word;
                        while m != 0 {
                            let u = m.trailing_zeros() as usize;
                            acc[bit] ^= col_monos[base + u];
                            m &= m - 1;
                        }
                    }
                    base += 64;
                }
                acc
            });
            let lane_off = E::BITS * c_idx;
            let row_monos: Vec<E> = (rows - j..rows)
                .map(|u| (0..f0).filter(|t| (u >> t) & 1 == 1).fold(E::ONE, |acc, t| acc * z[6 + t]))
                .collect();
            // Row `v |vw| + i` of the views: vw[i]'s lanes times row v's monomial, the rows in parallel.
            par::for_each_aligned_chunk_mut(&mut unit, unit_stride, 8, |off, part| {
                let mut scaled = [E::ZERO; 64];
                for (k, row) in part.chunks_exact_mut(unit_stride).enumerate() {
                    let at = off / unit_stride + k;
                    let (v, i) = (at / vw_len, at % vw_len);
                    E::scale_into(row_monos[v], &lanes[i], &mut scaled);
                    pack_lanes_into(&scaled, &mut row[lane_off..lane_off + E::BITS]);
                }
            });
        }
        // Its rounds: the stage's transpose on the uniform rows, truncated to the exact prefix
        // `0..max_len` that `vw[i]` supports (bit-identical to the full stage transpose).
        let on_rows = stage_rounds_transpose_prefix(cols << f0, folds, &subs, &monos_of(col_bits), &phi, dual.as_ref(), rows, j, max_len);
        let rounds_off = E::BITS * claims.len();
        if let Some(device) = code_device::device_for_products(unit_rows * on_rows.len() * max_len * E::WORDS) {
            // The entries `fill_round` makes, at once: `on_rows[b][v]` against every `vw[i]`, whose tails past `len` are zero.
            let products = code_device::certified_product(device.as_ref(), &on_rows, max_len, &vw);
            for (at, row) in unit.chunks_exact_mut(unit_stride).enumerate() {
                let (v, i) = (at / vw_len, at % vw_len);
                for (b, dst) in row[rounds_off..].chunks_exact_mut(E::WORDS).enumerate() {
                    dst.copy_from_slice(products[(b * j + v) * vw_len + i].words());
                }
            }
        } else {
            #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
            {
                crate::gf256_rank::dot_rounds_tower_gf64(&on_rows, j, max_len, &vw, q_len, &mut unit, unit_stride, rounds_off);
            }
            #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
            if crate::clmul::clmul_tier() == "portable" {
                crate::gf256_rank::dot_rounds_tower_gf64(&on_rows, j, max_len, &vw, q_len, &mut unit, unit_stride, rounds_off);
            } else {
                let fill_round = |at: usize, dst_row: &mut [GF2_64]| {
                    let (v, i) = (at / vw_len, at % vw_len);
                    let dst = &mut dst_row[rounds_off..];
                    let len = (q_len + i + 1).min(max_len);
                    for (b, words) in on_rows.iter().zip(dst.chunks_exact_mut(E::WORDS)) {
                        let d = dot_gf64(&b[v * max_len..v * max_len + len], &vw[i][..len]);
                        words.copy_from_slice(d.words());
                    }
                };
                if unit_rows * on_rows.len() * max_len < (1 << 17) {
                    for (at, row) in unit.chunks_exact_mut(unit_stride).enumerate() {
                        fill_round(at, row);
                    }
                } else {
                    par::for_each_aligned_chunk_mut(&mut unit, unit_stride, 8, |off, part| {
                        let base = off / unit_stride;
                        for (k, row) in part.chunks_exact_mut(unit_stride).enumerate() {
                            fill_round(base + k, row);
                        }
                    });
                }
            }
        }
        Some(Family { weights, generators, vw, members, unit, unit_stride })
    }

    /// Whether the coins of an opening are in general position for this layout: the two ranks of
    /// the module's header. `claims` and `words` are the opening's (committed indices); nothing of
    /// the table is read.
    pub fn general_position<E: ChallengeField>(&self, claims: &[(Vec<E>, E)], words: Option<&WordClaim<E>>, coins: &OpeningCoins<E>) -> bool {
        // `DSIG_PCS_TRACE=1`: the family (syzygies, their rows' lanes and rounds) and the rank.
        let mut trace = PhaseTrace::start();
        let Some(family) = self.family(claims, words, coins) else { return false };
        trace.lap(format_args!("general position: family of {} members", family.members.len()));
        // The sum-check ties the lanes and rounds to the stage's polynomial by one relation: its
        // claim after the stage is a function of that polynomial, and it is a combination of the
        // lanes and rounds in which the last round's `c0` has coefficient one, so the relation is
        // E::WORDS independent words. On tables that leave the polynomial and the word claim
        // alone the lanes and rounds span at most `need - E::WORDS` words, all of which we need.
        let need = E::BITS * claims.len() + 4 * E::WORDS * self.f0();
        let target_rank = need - E::WORDS;
        let total = family.members.len();
        if total < target_rank {
            return false;
        }
        // An invertible minor of this size witnesses the required lower bound. The upper
        // bound above uses that the word claim leaves the uniform rows alone. Check this
        // here as well, since callers can pass committed indices directly to this method.
        // A singular minor tells us nothing about the remaining rows: use the full test.
        let data_rows = self.rows() - self.uniform_rows;
        if words.is_none_or(|w| w.terms.iter().all(|&(i, _)| (i & (self.rows() - 1)) < data_rows))
            && family.view_rank(target_rank, true, &mut trace) == target_rank
        {
            return true;
        }
        family.view_rank(total, false, &mut trace) == target_rank
    }
}

impl<E: ChallengeField> Family<E> {
    /// Rank of the first `count` member views. With `project`, omit exactly the
    /// last round's c0 limbs (UniformShippedBridge.dropLastC0).
    fn view_rank(&self, count: usize, project: bool, trace: &mut PhaseTrace) -> usize {
        let need = self.unit_stride;
        let (skip, dropped) = if project { (need - 4 * E::WORDS, E::WORDS) } else { (need, 0) };
        let cols = need - dropped;
        let use_tower_family = ACTIVE_BINPCS_ACCEL.with(|slot| slot.borrow().is_none()) && {
            #[cfg(all(target_arch = "wasm32", target_feature = "simd128"))]
            { cols >= 32 }
            #[cfg(not(all(target_arch = "wasm32", target_feature = "simd128")))]
            { cols >= 32 && crate::clmul::clmul_tier() == "portable" }
        };
        if use_tower_family {
            let rank = crate::gf256_rank::forward_rank_family_gf64(
                &self.unit, need, self.weights.len(), self.vw.len(), &self.generators,
                &self.members[..count], skip, dropped,
            );
            trace.lap(format_args!("general position: tower-fused {count} x {cols} rank {rank}"));
            return rank;
        }
        let mut mat = FlatMatrix::zeros(count, cols);
        let fill = |off: usize, part: &mut [GF2_64]| {
            let mut full = if project { vec![GF2_64::ZERO; need] } else { Vec::new() };
            for (k, dst) in part.chunks_exact_mut(cols).enumerate() {
                if project {
                    self.view_into(off / cols + k, &mut full);
                    dst[..skip].copy_from_slice(&full[..skip]);
                    dst[skip..].copy_from_slice(&full[skip + dropped..]);
                } else {
                    self.view_into(off / cols + k, dst);
                }
            }
        };
        if count * cols < (1 << 16) {
            fill(0, &mut mat.data);
        } else {
            par::for_each_aligned_chunk_mut(&mut mat.data, cols, 8, fill);
        }
        trace.lap(format_args!("general position: {count} x {cols} views"));
        let rank = mat.forward_rank(cols);
        trace.lap(format_args!("general position: rank {rank} of {cols}"));
        rank
    }
}

#[inline(never)]
fn wipe_words_ct(buf: &mut [u64]) {
    for w in buf {
        // SAFETY: `w` is a valid mutable reference.
        unsafe { core::ptr::write_volatile(w, 0) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Right-inverse of a full-row-rank `m x n` flat matrix `mat` (`m <= n`) over `GF(2^64)`:
/// returns `inv` (`n x m`, stored as `n` rows of length `m` — i.e. `x[col] = sum_r inv[col][r] * rhs[r]`)
/// such that `mat * x == rhs`, or `None` if `mat` has rank `< m`.
fn right_inverse_flat(mat: &FlatMatrix) -> Option<Vec<Vec<GF2_64>>> {
    let (m, n) = (mat.rows, mat.cols);
    let aug_cols = n + m;
    let mut aug = FlatMatrix::zeros(m, aug_cols);
    for i in 0..m {
        aug.row_mut(i)[..n].copy_from_slice(mat.row(i));
        aug.data[i * aug_cols + n + i] = GF2_64::ONE;
    }
    let pivots = aug.eliminate(n);
    if pivots.len() != m {
        return None;
    }
    let mut inv = vec![vec![GF2_64::ZERO; m]; n];
    for (r, &p) in pivots.iter().enumerate() {
        inv[p].copy_from_slice(&aug.row(r)[n..]);
    }
    Some(inv)
}

/// Divide a polynomial `poly` in the step-`f0` novel basis by `(w - root)` using `scales =
/// subs.times_y_scales(f0, m)` (`poly.len() <= (1 << m) + 1`). Returns `None` if `poly(root) != 0`.
fn divide_novel_by_linear<E: ChallengeField>(poly: &[E], root: GF2_64, scales: &[GF2_64]) -> Option<Vec<E>> {
    let d = poly.len().checked_sub(1)?;
    let mut rem = poly.to_vec();
    let mut q = vec![E::ZERO; d];
    for i in (0..d).rev() {
        let t = i.trailing_ones() as usize;
        let qi = rem[i + 1].mul_gf64(scales[t].inverse());
        q[i] = qi;
        if qi != E::ZERO {
            rem[i] ^= qi.mul_gf64(root);
            rem[i + 1] ^= qi.mul_gf64(scales[t]);
            for r in 0..t {
                let target = i & !((1usize << r) - 1);
                let term = if r == 0 { qi } else { qi.mul_gf64(scales[r]) };
                rem[target] ^= term;
            }
        }
    }
    (rem[0] == E::ZERO).then_some(q)
}

/// Exact three-step opening-view shift solver at fixed coins (`hiding.md` §5.1, §5.5): given any
/// table difference `delta_data` (table index order, zero on uniform words, satisfying
/// `WordClaim<E>(delta_data) = 0`), computes a shift `delta_u` supported solely on the plan's uniform
/// words such that `delta_data ^ delta_u` has zero opened stage-0 fibers `F`, zero stage-1
/// polynomial `S`, and zero lanes + first-stage rounds `LR`. Also yields basis vectors of
/// `ker(V_open)` supported on the plan's uniform words (used by whole-proof two-witness tests).
#[doc(hidden)]
pub struct UniformShiftSolver<E = BinExt> {
    plan: UniformPlan,
    code_claims: Vec<(Vec<E>, E)>,
    code_words: Option<WordClaim<E>>,
    coins: OpeningCoins<E>,
    subs: Subspaces,
    /// `eq(y_vec(o_qi), y)` for each opened fiber `qi < q` and column `y < row_len`.
    fiber_eqs: Vec<Vec<GF2_64>>,
    /// Right-inverse of the pad-block matrix (`pad_len x q`).
    pad_rinv: Vec<Vec<GF2_64>>,
    /// Null space of the pad-block matrix (`pad_len - q` vectors of length `pad_len`).
    pad_null: Vec<Vec<GF2_64>>,
    /// `V(w) = prod_{o in queries} (w - w_o)` in the step-`f0` novel basis (length `row_len`).
    v_poly: Vec<GF2_64>,
    /// `subs.times_y_scales(f0, row_bits)`.
    row_scales: Vec<GF2_64>,
    /// Minimal degree bound `n0 = ceil(WORDS / (J - WORDS))` and right-inverse of `pencil(weights, n0)`.
    n0: usize,
    pencil_rinv: Vec<Vec<GF2_64>>,
    /// Step-3 family and augmented echelon basis `(reduced_view, pivot_col, member_coeffs)`.
    family: Family<E>,
    lr_rows: Vec<(Vec<GF2_64>, usize, Vec<(usize, GF2_64)>)>,
}

impl<E: ChallengeField> UniformShiftSolver<E> {
    /// Precompute the linear-algebraic inverse maps at `coins` (`claims` and `words` in table
    /// order). Returns `None` if `coins` are not in general position.
    pub fn new(
        plan: &UniformPlan,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        coins: &OpeningCoins<E>,
    ) -> Option<Self> {
        let code_claims = plan.code_claims(claims);
        let code_words = words.map(|w| plan.code_words(w));
        let family = plan.family(&code_claims, code_words.as_ref(), coins)?;
        let (f0, row_bits, j) = (plan.f0(), plan.row_bits(), plan.uniform_rows);
        let (row_len, pad_len) = (1usize << row_bits, 1usize << plan.pad_bits);
        let subs = plan.params.subspaces(plan.params.word_vars + 1);
        let q = coins.queries.len();

        // Step 1 precomputation: for each opened fiber `o`, `eq_gf64(y_vec(o), y)` over `y < row_len`.
        let fiber_eqs: Vec<Vec<GF2_64>> = coins
            .queries
            .iter()
            .map(|&o| {
                let mut eq = vec![GF2_64::ONE];
                for t in 0..row_bits {
                    let yt = subs.point(f0 + t, o >> t);
                    let one_y = GF2_64::ONE ^ yt;
                    let mut next = Vec::with_capacity(eq.len() * 2);
                    next.extend(eq.iter().map(|&v| v * one_y));
                    next.extend(eq.iter().map(|&v| v * yt));
                    eq = next;
                }
                eq
            })
            .collect();
        let mut pad_mat = FlatMatrix::zeros(fiber_eqs.len(), pad_len);
        for (i, row) in fiber_eqs.iter().enumerate() {
            pad_mat.row_mut(i).copy_from_slice(&row[..pad_len]);
        }
        let pad_rinv = right_inverse_flat(&pad_mat)?;
        let pad_null = null_space_flat(pad_mat, pad_len);

        // Step 2 precomputation: `V(w)` in step-`f0` novel basis of length `row_len`, and `R_pencil`.
        let row_scales = subs.times_y_scales(f0, row_bits);
        let mut v_poly = vec![GF2_64::ZERO; row_len];
        v_poly[0] = GF2_64::ONE;
        for &o in &coins.queries {
            let w_o = subs.point(f0, o);
            let lifted: Vec<E> = v_poly.iter().map(|&x| E::from_gf64(x)).collect();
            let shifted: Vec<GF2_64> = times_y(&lifted, &row_scales).iter().map(|e| e.words()[0]).collect();
            crate::clmul::gf64_scale_slice(&mut v_poly, w_o);
            v_poly.iter_mut().zip(&shifted).for_each(|(a, &b)| *a ^= b);
        }
        let n0 = E::WORDS.div_ceil(j - E::WORDS);
        let pencil_mat = UniformPlan::pencil_flat(&family.weights, n0);
        let pencil_rinv = right_inverse_flat(&pencil_mat)?;

        // Step 3 precomputation: augmented echelon of `family.view(m)` up to rank `need - WORDS`.
        let need = E::BITS * claims.len() + 4 * E::WORDS * f0;
        let target_rank = need - E::WORDS;
        let mut lr_rows: Vec<(Vec<GF2_64>, usize, Vec<(usize, GF2_64)>)> = Vec::with_capacity(target_rank);
        for m in 0..family.members.len() {
            let mut v = family.view(m);
            let mut comb: Vec<(usize, GF2_64)> = vec![(m, GF2_64::ONE)];
            for (row, p, rcomb) in &lr_rows {
                let p = *p;
                let f = v[p];
                if f != GF2_64::ZERO {
                    crate::clmul::gf64_mul_add_slice(&mut v[p..], &row[p..], f);
                    for &(rm, rc) in rcomb {
                        if let Some(slot) = comb.iter_mut().find(|(idx, _)| *idx == rm) {
                            slot.1 ^= f * rc;
                        } else {
                            comb.push((rm, f * rc));
                        }
                    }
                }
            }
            if let Some(p) = v.iter().position(|&x| x != GF2_64::ZERO) {
                let inv = v[p].inverse();
                crate::clmul::gf64_scale_slice(&mut v[p..], inv);
                comb.retain(|(_, c)| *c != GF2_64::ZERO);
                comb.iter_mut().for_each(|(_, c)| *c = *c * inv);
                lr_rows.push((v, p, comb));
                if lr_rows.len() == target_rank {
                    break;
                }
            }
        }
        if lr_rows.len() != target_rank {
            return None;
        }
        let _ = q;
        Some(Self {
            plan: plan.clone(),
            code_claims,
            code_words,
            coins: coins.clone(),
            subs,
            fiber_eqs,
            pad_rinv,
            pad_null,
            v_poly,
            row_scales,
            n0,
            pencil_rinv,
            family,
            lr_rows,
        })
    }

    fn times_w_row(&self, p: &[GF2_64]) -> Vec<GF2_64> {
        let lifted: Vec<E> = p.iter().map(|&x| E::from_gf64(x)).collect();
        times_y(&lifted, &self.row_scales).iter().map(|e| e.words()[0]).collect()
    }

    /// Compute `delta_u_rows` (table index order, supported ONLY on the `J` uniform rows) that
    /// cancels `S` and `LR` of `delta_1` (table index order, zero on uniform rows, with `F(delta_1) == 0`).
    fn solve_uniform_rows(&self, delta_1: &[u64]) -> Option<Vec<u64>> {
        let (f0, row_bits, rows, j) = (self.plan.f0(), self.plan.row_bits(), self.plan.rows(), self.plan.uniform_rows);
        let row_len = 1usize << row_bits;
        let n_words = 1usize << self.plan.params.word_vars;
        let folds = &self.coins.folds[..f0];
        let phi = PhiLut::new(&powers_alpha(self.coins.ring_alpha));
        let mut power = E::ONE;
        let monos: Vec<(StreamingEq<E>, E)> = self
            .code_claims
            .iter()
            .map(|(z, _)| {
                let m = (StreamingEq::new_monomial(&z[6..]), power);
                power *= self.coins.eta;
                m
            })
            .collect();
        let dual = self.code_words.as_ref().map(|w| w.dual(power));

        // Step 2: compute `S(delta_1)`, divide by `V(w)`, solve pencil `sum_v (c_v0 + c_v1 w) e_v = T`.
        let mut coeffs_1: Vec<GF2_64> = (0..n_words).map(|c| GF2_64(delta_1[self.plan.table_index(c)])).collect();
        mobius_gf64(&mut coeffs_1);
        let (_, s_poly) = first_stage(&coeffs_1, &monos, &phi, dual.as_ref(), folds, &self.subs);
        let mut t_novel = s_poly;
        for &o in &self.coins.queries {
            t_novel = divide_novel_by_linear(&t_novel, self.subs.point(f0, o), &self.row_scales)?;
        }
        // Convert `t_novel` (degree `<= n_t = row_len - q`) to `w`-power basis `t_pow[0..=n_t]`.
        let mut t_pow = Vec::with_capacity(t_novel.len());
        let mut cur = t_novel;
        loop {
            t_pow.push(cur[0]);
            if cur.len() == 1 {
                break;
            }
            cur[0] = E::ZERO;
            cur = divide_novel_by_linear(&cur, GF2_64::ZERO, &self.row_scales)?;
        }
        let n_t = t_pow.len() - 1;
        let n0 = self.n0;
        let mut e_rows = vec![vec![GF2_64::ZERO; n_t.max(n0)]; j];
        let apply_pencil = |rhs: &[GF2_64], shift: usize, e_rows: &mut [Vec<GF2_64>]| {
            for d in 0..n0 {
                for v in 0..j {
                    let col = d * j + v;
                    let val = self.pencil_rinv[col]
                        .iter()
                        .zip(rhs)
                        .fold(GF2_64::ZERO, |acc, (&a, &b)| acc ^ (a * b));
                    if val != GF2_64::ZERO {
                        e_rows[v][shift + d] ^= val;
                    }
                }
            }
        };
        if n_t > n0 {
            let mut rhs = vec![GF2_64::ZERO; E::WORDS * (n0 + 1)];
            for shift in (1..=n_t - n0).rev() {
                let top = t_pow[shift + n0];
                if top != E::ZERO {
                    rhs.fill(GF2_64::ZERO);
                    rhs[E::WORDS * n0..E::WORDS * (n0 + 1)].copy_from_slice(top.words());
                    apply_pencil(&rhs, shift, &mut e_rows);
                }
            }
        }
        let mut rhs0 = vec![GF2_64::ZERO; E::WORDS * (n0 + 1)];
        for d in 0..=n0.min(n_t) {
            rhs0[E::WORDS * d..E::WORDS * (d + 1)].copy_from_slice(t_pow[d].words());
        }
        apply_pencil(&rhs0, 0, &mut e_rows);

        // Convert `e_v(w)` to novel-basis `V(w) * e_v(w)` via Horner's rule and add directly into
        // `coeffs_2` (which lives in full-table novel-basis coefficient space `(y << f0) | u`).
        let mut u_novel = vec![vec![GF2_64::ZERO; row_len]; j];
        let mut coeffs_2 = coeffs_1;
        for v in 0..j {
            let mut row = vec![GF2_64::ZERO; row_len];
            for &coef in e_rows[v].iter().rev() {
                row = self.times_w_row(&row);
                if coef != GF2_64::ZERO {
                    for i in 0..row_len {
                        row[i] ^= coef * self.v_poly[i];
                    }
                }
            }
            let u = rows - j + v;
            for y in 0..row_len {
                coeffs_2[(y << f0) | u] ^= row[y];
            }
            u_novel[v] = row;
        }

        // Step 3: compute `LR(coeffs_2)` and cancel with `self.lr_rows`.
        let mut lr = Vec::with_capacity(E::BITS * self.code_claims.len() + 4 * E::WORDS * f0);
        for (z, _) in &self.code_claims {
            let lanes = lane_evals_by(n_words, 1, |c| coeffs_2[c].0, &StreamingEq::new_monomial(&z[6..]))[0];
            lr.extend(pack_lanes(&lanes));
        }
        let (rounds_2, s_2) = first_stage(&coeffs_2, &monos, &phi, dual.as_ref(), folds, &self.subs);
        if s_2.iter().any(|&x| x != E::ZERO) {
            return None;
        }
        lr.extend(rounds_2.iter().flatten().flat_map(|e| e.words().to_vec()));

        let mut member_scales = vec![GF2_64::ZERO; self.family.members.len()];
        for (row, p, rcomb) in &self.lr_rows {
            let p = *p;
            let f = lr[p];
            if f != GF2_64::ZERO {
                crate::clmul::gf64_mul_add_slice(&mut lr[p..], &row[p..], f);
                for &(rm, rc) in rcomb {
                    member_scales[rm] ^= f * rc;
                }
            }
        }
        if lr.iter().any(|&x| x != GF2_64::ZERO) {
            return None;
        }

        for (m, &scale) in member_scales.iter().enumerate() {
            if scale == GF2_64::ZERO {
                continue;
            }
            let (g, e) = self.family.members[m];
            let (sigma, d) = &self.family.generators[g];
            for (at, &s) in sigma[..d * j].iter().enumerate() {
                if s != GF2_64::ZERO {
                    let c = scale * s;
                    let v = at % j;
                    let vw = &self.family.vw[e + at / j];
                    for (dst, &src) in u_novel[v].iter_mut().zip(vw) {
                        *dst ^= c * src;
                    }
                }
            }
        }

        // Convert full-table novel-basis coefficients `u_novel` (supported only on the upper set
        // `rows - j .. rows` of row indices) back to table values via full `mobius_gf64`.
        let mut u_coeffs = vec![GF2_64::ZERO; n_words];
        for v in 0..j {
            let u = rows - j + v;
            for y in 0..row_len {
                u_coeffs[(y << f0) | u] = u_novel[v][y];
            }
        }
        mobius_gf64(&mut u_coeffs);
        let mut delta_u_rows = vec![0u64; n_words];
        for (c, &w) in u_coeffs.iter().enumerate() {
            delta_u_rows[self.plan.table_index(c)] = w.0;
        }
        Some(delta_u_rows)
    }

    /// Compute `delta_u` (table index order, zero on `!is_uniform(i)`) cancelling the opening's
    /// `(F, S, LR)` on `delta_data`.
    pub fn explain_shift(&self, delta_data: &[u64]) -> Option<Vec<u64>> {
        let (row_bits, rows, j) = (self.plan.row_bits(), self.plan.rows(), self.plan.uniform_rows);
        let (data_rows, row_len, pad_len) = (rows - j, 1usize << row_bits, 1usize << self.plan.pad_bits);
        let n_words = 1usize << self.plan.params.word_vars;
        assert_eq!(delta_data.len(), n_words);
        let mut delta_1 = delta_data.to_vec();
        let mut delta_u = vec![0u64; n_words];
        // Step 1: per data row, solve pad block to cancel every opened fiber.
        for u in 0..data_rows {
            let base = u << row_bits;
            let row = &delta_data[base..base + row_len];
            if row.iter().all(|&w| w == 0) {
                continue;
            }
            let rhs: Vec<GF2_64> = self
                .fiber_eqs
                .iter()
                .map(|eq| {
                    row.iter()
                        .zip(eq)
                        .fold(GF2_64::ZERO, |acc, (&w, &e)| if w == 0 { acc } else { acc ^ (GF2_64(w) * e) })
                })
                .collect();
            for y in 0..pad_len {
                let p = self.pad_rinv[y]
                    .iter()
                    .zip(&rhs)
                    .fold(GF2_64::ZERO, |acc, (&a, &b)| acc ^ (a * b));
                delta_u[base + y] = p.0;
                delta_1[base + y] ^= p.0;
            }
        }
        let u_rows = self.solve_uniform_rows(&delta_1)?;
        for i in 0..n_words {
            delta_u[i] ^= u_rows[i];
        }
        Some(delta_u)
    }

    /// Return up to `max_count` linearly independent kernel vectors of `V_open` supported solely on
    /// the plan's uniform words (nonzero in data rows' pad blocks and compensated in the uniform
    /// rows so `F = 0`, `S = 0`, `LR = 0`).
    pub fn pad_kernel_shifts(&self, max_count: usize) -> Option<Vec<Vec<u64>>> {
        let (row_bits, rows, j) = (self.plan.row_bits(), self.plan.rows(), self.plan.uniform_rows);
        let data_rows = rows - j;
        let n_words = 1usize << self.plan.params.word_vars;
        let mut out = Vec::new();
        for p in &self.pad_null {
            for u in 0..data_rows {
                if out.len() >= max_count {
                    return Some(out);
                }
                let mut delta_1 = vec![0u64; n_words];
                let base = u << row_bits;
                for (y, &w) in p.iter().enumerate() {
                    delta_1[base + y] = w.0;
                }
                let u_rows = self.solve_uniform_rows(&delta_1)?;
                for i in 0..n_words {
                    delta_1[i] ^= u_rows[i];
                }
                out.push(delta_1);
            }
        }
        Some(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
    }

    /// The terminal functional has rank at most two on the coefficient matrix.
    /// This identity alone doesn't authenticate the two contractions.
    #[test]
    fn quarter_terminal_as_two_bilinear_forms() {
        let p = BinPcsParams::new_with_schedule(20, 9, vec![6], 8, BinTarget::Qrom128, 18).unwrap();
        let plan = UniformPlan::from_params(p, MIN_UNIFORM_ROWS_128).unwrap();
        let mut rng = SplitMix64::new(0xB111_EA2);
        let full: Vec<u64> = (0..1 << 14).map(|_| rng.next_u64()).collect();
        let code: Vec<_> = (0..full.len()).map(|i| full[plan.table_index(i)]).collect();
        let (comm, state) = commit(&plan.params, &code);
        let z: Vec<_> = (0..20).map(|_| rand_ext(&mut rng)).collect();
        let claims = [(z.clone(), crate::poly::mle_eval_bits(&full, &z))];
        let bound = BoundStatement::new(&plan.params, &comm);
        let transcript = || {
            let mut t = BinTranscript::new(b"quarter-contraction");
            t.absorb_words(b"params", &plan.params.descriptor_words());
            t.absorb_digest(b"root", &comm.root);
            t
        };
        let (proof, coins) = plan.open_bound_with_coins(&bound, &state, &claims, None, &mut transcript()).unwrap();
        plan.verify_bound(&bound, &comm, &claims, None, &proof, &mut transcript()).unwrap();
        let subs = plan.params.subspaces(15);
        let phi = PhiLut::new(&powers_alpha(coins.ring_alpha));
        let monos = [(StreamingEq::new_monomial(&plan.code_claims(&claims)[0].0[6..13]), BinExt::ONE)];
        // The fold of a constant unit row is the affine polynomial a + w b.
        let pencil: Vec<_> = (0..64).map(|u| {
            let mut unit = [GF2_64::ZERO; 128];
            unit[u] = GF2_64::ONE;
            let (_, p) = first_stage(&unit, &monos, &phi, None, &coins.folds, &subs);
            assert_eq!(p[2], BinExt::ZERO);
            (p[0], p[1])
        }).collect();
        let scales = subs.times_y_scales(6, 8);
        for _ in 0..4 {
            let point: Vec<_> = (0..8).map(|_| rand_ext(&mut rng)).collect();
            let mut t = vec![BinExt::ONE];
            for &r in &point {
                for i in 0..t.len() {
                    t.push(t[i] * r);
                }
            }
            // Transpose low(w * f) onto the monomial evaluation weights.
            let mut adj = [BinExt::ZERO; 256];
            for (x, &weight) in t.iter().enumerate().skip(1) {
                let j = x.trailing_zeros() as usize;
                let v = weight.mul_gf64(scales[j]);
                adj[x - 1] ^= v;
                adj[x + (1 << j) - 1] ^= v;
            }
            let mut got = BinExt::ZERO;
            for (u, &(a, b)) in pencil.iter().enumerate() {
                let mut left = BinExt::ZERO;
                let mut right = BinExt::ZERO;
                for (i, row) in state.coeffs.chunks_exact(64).enumerate() {
                    left ^= t[i].mul_gf64(row[u]);
                    right ^= adj[i].mul_gf64(row[u]);
                }
                got ^= a * left ^ b * right;
            }
            let mut low = proof.final_coeffs[..256].to_vec();
            hypercube_monomial_transform(&mut low);
            assert_eq!(got, crate::poly::mle_eval(&low, &point));
        }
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
        let plan = UniformPlan::new(21, BinTarget::Classical128, MIN_UNIFORM_ROWS_128).unwrap();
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

    /// 128-bit hiding plans pin `J >= 16` (`MIN_UNIFORM_ROWS_128`) so the first-rank failure
    /// probability stays `< 10 * 2^-256 < 2^-252`; `J < 16` (including `J = 8..10` where failure
    /// exceeds `2^-128`) is rejected by `UniformPlan::new`.
    #[test]
    fn uniform_plan_pins_min_16_rows_for_128bit_targets() {
        for target in [BinTarget::Classical128, BinTarget::Qrom128] {
            for j in [0usize, 1, 7, 8, 9, 10, 15] {
                assert_eq!(UniformPlan::new(21, target, j), Err(BinPcsError::Size), "{target:?} J={j}");
            }
            let plan = UniformPlan::default_128(21, target).unwrap();
            assert_eq!(plan.uniform_rows, MIN_UNIFORM_ROWS_128);
            assert_eq!(UniformPlan::new(21, target, 16), Ok(plan.clone()));
            assert_eq!(UniformPlan::new(21, target, plan.rows()), Err(BinPcsError::Size));
        }
    }

    /// An infeasible multi-claim small-table shape (`check_shape(claims.len(), max_queries) == None`)
    /// must return `Err(UniformError::InfeasibleShape)` immediately before opening or mutating the
    /// transcript, so a retry loop on `UniformError::GeneralPosition` exits in 1 attempt instead of
    /// hanging indefinitely.
    #[test]
    fn uniform_plan_infeasible_multi_claim_shape_fails_immediately_without_retry_spin() {
        let plan = UniformPlan::default_128(21, BinTarget::Classical128).unwrap();
        // `row_bits = 10` (`1024` words/row), `queries = 179`, `J = 16` (`per_column = 11`):
        // 40 claims need `multiples = ceil((320 * 40 + 100 + 24) / 11) = 1175 > 1024`.
        let n_claims = 40usize;
        assert!(plan.check_shape(1, plan.params.queries).is_some());
        assert!(plan.check_shape(n_claims, plan.params.queries).is_none());

        let k = plan.params.word_vars;
        let data = vec![0u64; 1usize << k];
        let mut u_seed = SplitMix64::new(0x1234);
        let (_commitment, state) = plan.commit(&data, || u_seed.next_u64());

        let mut rng = SplitMix64::new(0x5678);
        let many_claims: Vec<(Vec<BinExt>, BinExt)> = (0..n_claims)
            .map(|_| ((0..plan.params.bit_vars).map(|_| rand_ext(&mut rng)).collect(), BinExt::ZERO))
            .collect();

        let mut t = BinTranscript::new(b"infeasible-retry");
        let before_challenge = t.clone().challenge_ext();
        let mut attempts = 0usize;
        let res = loop {
            attempts += 1;
            assert!(attempts <= 2, "infeasible shape must not spin in retry loop");
            match plan.open(&state, &many_claims, None, &mut t) {
                Err(UniformError::GeneralPosition) => continue,
                other => break other,
            }
        };
        assert_eq!(attempts, 1);
        assert_eq!(res, Err(UniformError::InfeasibleShape));
        assert_eq!(t.challenge_ext(), before_challenge, "transcript must be untouched on InfeasibleShape");
    }

    pub(super) fn rand_e<E: ChallengeField>(rng: &mut SplitMix64) -> E {
        let w: Vec<GF2_64> = (0..E::WORDS).map(|_| GF2_64(rng.next_u64())).collect();
        E::from_words(&w)
    }

    fn check_rank_fallback<E: ChallengeField>(
        plan: &UniformPlan,
        point: &[E],
        code_claims: &[(Vec<E>, E)],
        code_words: &WordClaim<E>,
        coins: &OpeningCoins<E>,
    ) {
        // Decline the minor as a witness even for these good coins. The full matrix must
        // still decide the opening, at both field widths, using the real CPU elimination.
        #[derive(Default)]
        struct RequireFull(std::cell::RefCell<Vec<bool>>);
        impl BinPcsAccelerator for RequireFull {
            fn commit(&self, _: &BinPcsParams, _: &[u64]) -> (BinCommitment, Box<dyn AcceleratedBinProverState>) {
                unreachable!("general_position does not commit")
            }

            fn forward_rank_gf64(&self, _: &[GF2_64], rows: usize, cols: usize, _: usize) -> Option<usize> {
                self.0.borrow_mut().push(rows == cols);
                (rows == cols).then_some(0)
            }
        }
        let probe = std::rc::Rc::new(RequireFull::default());
        with_binpcs_accelerator(probe.clone(), || {
            assert!(plan.general_position(code_claims, Some(code_words), coins));
            assert_eq!(probe.0.take(), [true, false]);
            assert!(plan.hidden_checks(point, code_claims, Some(code_words), coins));
            assert_eq!(probe.0.take(), [true, false]);
            // A direct caller that names a uniform row must go straight to the full check.
            let mut touches_uniform = code_words.clone();
            touches_uniform.terms[0].0 = plan.rows() - 1;
            let _ = plan.general_position(code_claims, Some(&touches_uniform), coins);
            assert_eq!(probe.0.take(), [false]);
        });
    }

    /// The bound opening of `plan` at `E` with a word claim, its verification, a false word claim
    /// refused, and the shift solver's exact view equality for a second table under the same
    /// claims (the hiding argument's three steps at the opening's coins): the commitment, its
    /// state, the claims, the proof and the bound statement, for the caller's further checks.
    #[allow(clippy::type_complexity)]
    fn opening_and_shift_solver_at<E: ChallengeField>(
        plan: &UniformPlan,
    ) -> (BinCommitment, BinProverState, Vec<(Vec<E>, E)>, BinPcsProof<E>, BoundStatement) {
        let n_words = 1usize << plan.params.word_vars;
        // Bound inside-proof opening (`open_bound` / `verify_bound`) + `UniformShiftSolver` exact view equality.
        let mut rng = SplitMix64::new(0x5A19);
        let data_a: Vec<u64> = (0..n_words).map(|i| if plan.is_uniform(i) { 0 } else { rng.next_u64() }).collect();
        let mut data_b: Vec<u64> = (0..n_words).map(|i| if plan.is_uniform(i) { 0 } else { rng.next_u64() }).collect();
        // Pick 10 free words for a WordClaim and make `data_b` satisfy the same WordClaim value by adjusting one word.
        let free: Vec<usize> = (0..n_words).filter(|&i| !plan.is_uniform(i)).take(10).collect();
        let mut w_terms: Vec<(usize, E)> = free.iter().map(|&i| (i, rand_e::<E>(&mut rng))).collect();
        // Make `data_a` and `data_b` match on the 10 word-claim words so `WordClaim(delta_data) == 0`.
        for &idx in &free {
            data_b[idx] = data_a[idx];
        }
        let mut u_seed = SplitMix64::new(0x1111);
        let full_a: Vec<u64> = (0..n_words).map(|i| if plan.is_uniform(i) { u_seed.next_u64() } else { data_a[i] }).collect();
        let code_a: Vec<u64> = (0..n_words).map(|c| full_a[plan.table_index(c)]).collect();
        let (comm_a, state_a) = commit(&plan.params, &code_a);

        let z: Vec<E> = (0..plan.params.bit_vars).map(|_| rand_e::<E>(&mut rng)).collect();
        let claims = vec![(z.clone(), crate::poly::mle_eval_bits(&full_a, &z))];
        let wc_val = w_terms.iter().fold(E::ZERO, |acc, &(i, w)| acc ^ w.mul_gf64(GF2_64(full_a[i])));
        let words = WordClaim { terms: w_terms.drain(..).collect(), value: wc_val };

        let bind_hdr = |t: &mut BinTranscript, comm: &BinCommitment| {
            t.absorb_words(b"hdr", &plan.params.descriptor_words());
            t.absorb_digest(b"root", &comm.root);
            BoundStatement::new(&plan.params, comm)
        };
        let mut tp = BinTranscript::new(b"bound-uniform");
        let bound_p = bind_hdr(&mut tp, &comm_a);
        let (proof_a, coins) = plan.open_bound_with_coins(&bound_p, &state_a, &claims, Some(&words), &mut tp).expect("general position");
        // The projected family assumes the checked word claim never touches
        // uniform rows, and the program reads a full table-order point.
        let mut invalid = words.clone();
        invalid.terms[0].0 = n_words - 1;
        let mut short = claims[0].clone();
        short.0.pop();
        for (claim, wc) in [(&claims[0], &invalid), (&short, &words)] {
            let mut t = BinTranscript::new(b"bound-uniform");
            let bound = bind_hdr(&mut t, &comm_a);
            let before = t.clone().challenge_ext();
            let err = plan.open_hidden_batch_encoded(&bound, &state_a, claim, Some(wc), FiberWire::Full, &mut t);
            assert!(matches!(err, Err(UniformError::Pcs(BinPcsError::Claims))));
            assert_eq!(t.challenge_ext(), before);
        }
        // Check the hidden-batch bank-row pad rank on top of `general_position`.
        // A Boolean pad point reads a single bit and cannot span the extension;
        // zero high-word or top-row selectors must also be refused.
        if plan.uniform_rows.is_power_of_two() && (1usize << plan.pad_bits) - plan.params.queries > E::WORDS {
            let got = plan.pad_row_rank(&z, &coins.queries);
            eprintln!("bank row rank: n={} q={} pad={} pivots={got}/{}", z.len(), coins.queries.len(), plan.pad_bits, E::BITS);
            assert_eq!(got, E::BITS);
            let mut boolean = z.clone();
            boolean[..6 + plan.pad_bits].fill(E::ZERO);
            assert!(plan.pad_row_rank(&boolean, &coins.queries) <= 1);
            let mut zero_factor = z.clone();
            zero_factor[6 + plan.pad_bits] = E::ONE;
            assert_eq!(plan.pad_row_rank(&zero_factor, &coins.queries), 0);

            // Top-row selector zero refuses `open_hidden_batch_encoded` without
            // mutating the transcript while ordinary `open_bound` still accepts.
            let top = 6 + plan.row_bits() + plan.uniform_rows.trailing_zeros() as usize;
            let mut zero_top = z.clone();
            zero_top[top] = E::ZERO;
            let top_claim = (zero_top.clone(), crate::poly::mle_eval_bits(&full_a, &zero_top));
            let mut t_top = BinTranscript::new(b"bound-uniform");
            let hdr_top = bind_hdr(&mut t_top, &comm_a);
            let mut before_top = t_top.clone();
            let err_top = plan.open_hidden_batch_encoded(&hdr_top, &state_a, &top_claim, Some(&words), FiberWire::Full, &mut t_top);
            assert!(matches!(err_top, Err(UniformError::GeneralPosition)));
            assert_eq!(t_top.challenge_ext(), before_top.challenge_ext());

            // The six lane coordinates do not enter the two PCS ranks.
            // Set only those to zero on a short row, leaving fewer than
            // `E::BITS` possible inputs to the binary read.
            if (1usize << plan.pad_bits) < E::BITS {
                let mut lane = z.clone();
                lane[..6].fill(E::ZERO);
                let low = (lane.clone(), crate::poly::mle_eval_bits(&full_a, &lane));
                let mut fresh = BinTranscript::new(b"bound-uniform");
                let hdr = bind_hdr(&mut fresh, &comm_a);
                let mut ordinary = fresh.clone();
                plan.open_bound(&hdr, &state_a, core::slice::from_ref(&low), Some(&words), &mut ordinary)
                    .expect("the ordinary opening still works");
                let mut before = fresh.clone();
                let err = plan.open_hidden_batch_encoded(&hdr, &state_a, &low, Some(&words), FiberWire::Full, &mut fresh);
                assert!(matches!(err, Err(UniformError::GeneralPosition)));
                assert_eq!(fresh.challenge_ext(), before.challenge_ext());
            }
        }
        let mut tv = BinTranscript::new(b"bound-uniform");
        let bound_v = bind_hdr(&mut tv, &comm_a);
        plan.verify_bound(&bound_v, &comm_a, &claims, Some(&words), &proof_a, &mut tv).unwrap();

        // A word claim of another value is refused, at the sum-check's last claim.
        let mut bad_words = words.clone();
        bad_words.value ^= E::ONE;
        let mut tv_bad = BinTranscript::new(b"bound-uniform");
        let bound_bad = bind_hdr(&mut tv_bad, &comm_a);
        let mut tv_replay = tv_bad.clone();
        assert_refused_at::<E>(
            plan.verify_bound(&bound_bad, &comm_a, &claims, Some(&bad_words), &proof_a, &mut tv_bad),
            plan.replay_for_test(Binding::InProof(&bound_bad), &comm_a, &claims, Some(&bad_words), &proof_a, &mut tv_replay),
            BinPcsError::Sumcheck,
            "a word claim of another value",
        );

        // Exact shift solver: compute `delta_u` so `full_b = data_b ^ u_b` has IDENTICAL `(F, S, LR)` to `full_a`!
        let solver = UniformShiftSolver::new(&plan, &claims, Some(&words), &coins).expect("solver");
        let delta_data: Vec<u64> = (0..n_words).map(|i| if plan.is_uniform(i) { 0 } else { data_a[i] ^ data_b[i] }).collect();
        let delta_u = solver.explain_shift(&delta_data).expect("shift exists");
        assert!((0..n_words).all(|i| plan.is_uniform(i) || delta_u[i] == 0), "shift touches only uniform words");
        let full_b: Vec<u64> = (0..n_words).map(|i| if plan.is_uniform(i) { full_a[i] ^ delta_u[i] } else { data_b[i] }).collect();
        // Check `full_b` has the exact same evaluation at `z`, same opened stage-0 fibers, same lanes, rounds, and stage-1 poly!
        assert_eq!(crate::poly::mle_eval_bits(&full_b, &z), claims[0].1);
        let code_b: Vec<u64> = (0..n_words).map(|c| full_b[plan.table_index(c)]).collect();
        let (_, state_b) = commit(&plan.params, &code_b);
        let f0_w = 1usize << plan.f0();
        for &o in &coins.queries {
            assert_eq!(&state_a.code0[o * f0_w..(o + 1) * f0_w], &state_b.code0[o * f0_w..(o + 1) * f0_w], "fiber {o}");
        }
        let code_claims = plan.code_claims(&claims);
        let code_words = plan.code_words(&words);
        check_rank_fallback(plan, &z, &code_claims, &code_words, &coins);
        let phi = PhiLut::new(&powers_alpha(coins.ring_alpha));
        let monos = vec![(StreamingEq::new_monomial(&code_claims[0].0[6..]), E::ONE)];
        let dual = code_words.dual(coins.eta);
        let subs = plan.params.subspaces(plan.params.word_vars + 1);
        let (r_a, s_a) = first_stage(&state_a.coeffs, &monos, &phi, Some(&dual), &coins.folds[..plan.f0()], &subs);
        let (r_b, s_b) = first_stage(&state_b.coeffs, &monos, &phi, Some(&dual), &coins.folds[..plan.f0()], &subs);
        assert_eq!(r_a, r_b, "first-stage rounds match");
        assert_eq!(s_a, s_b, "stage-1 polynomial matches");
        let l_a = lane_evals_by(n_words, 1, |c| state_a.coeffs[c].0, &StreamingEq::new_monomial(&code_claims[0].0[6..]))[0];
        let l_b = lane_evals_by(n_words, 1, |c| state_b.coeffs[c].0, &StreamingEq::new_monomial(&code_claims[0].0[6..]))[0];
        assert_eq!(l_a, l_b, "lane evaluations match");

        // Also check `pad_kernel_shifts` gives nonzero uniform-only vectors with zero `(F, S, LR)`.
        let kernels = solver.pad_kernel_shifts(4).expect("pad kernels");
        assert_eq!(kernels.len(), 4);
        for kv in &kernels {
            assert!(kv.iter().any(|&w| w != 0));
            assert!((0..n_words).all(|i| plan.is_uniform(i) || kv[i] == 0));
            let kc: Vec<u64> = (0..n_words).map(|c| kv[plan.table_index(c)]).collect();
            let (_, ks) = commit(&plan.params, &kc);
            for &o in &coins.queries {
                assert!(ks.code0[o * f0_w..(o + 1) * f0_w].iter().all(|&x| x == GF2_64::ZERO));
            }
            let (kr, kp) = first_stage(&ks.coeffs, &monos, &phi, Some(&dual), &coins.folds[..plan.f0()], &subs);
            assert!(kr.iter().flatten().all(|&x| x == E::ZERO));
            assert!(kp.iter().all(|&x| x == E::ZERO));
        }

        (comm_a, state_a, claims, proof_a, bound_v)
    }

    #[test]
    fn uniform_plan_for_slab_128_small_rate16_bound_and_shift_solver() {
        // `bit_vars = 19` uses the rate-1/16, f0 = 5, J = 16 plan with 2048 data words (2^17 bits).
        let plan = UniformPlan::for_slab_128(19, BinTarget::Classical128).unwrap();
        assert_eq!(plan.uniform_rows, MIN_UNIFORM_ROWS_128);
        assert_eq!(plan.params.log_inv_rate, 4);
        assert_eq!(plan.f0(), 5);
        assert_eq!(plan.pad_bits, 7);
        assert_eq!(plan.data_words(), 2048);
        assert_eq!(plan.params.canonical().unwrap(), plan.params);
        // `code_index` and `table_index` are exact inverses.
        let n_words = 1usize << plan.params.word_vars;
        for i in 0..n_words {
            assert_eq!(plan.table_index(plan.code_index(i)), i);
        }
        // `bit_vars = 20` uses the shipped plan row for both Classical128 and Qrom128.
        for target in [BinTarget::Classical128, BinTarget::Qrom128] {
            let p20 = UniformPlan::for_slab_128(20, target).unwrap();
            assert_eq!(p20, UniformPlan::default_128(20, target).unwrap());
            assert!(p20.data_words() > 0);
        }

        let (comm_a, state_a, claims, proof_a, bound_v) = opening_and_shift_solver_at::<BinExt>(&plan);
        // At GF(2^192) exercise both `Common128` and `Everyday80` hiding rows.
        let params = BinPcsParams::new_with_schedule(19, 4, vec![5], 8, BinTarget::Common128, 8).unwrap();
        opening_and_shift_solver_at::<BinExt192>(&UniformPlan::from_params(params, MIN_UNIFORM_ROWS_128).unwrap());
        let e80_row = crate::pcs_plan::hiding_plans(19, BinTarget::Everyday80, crate::pcs_plan::Destination::Offchain)
            .next()
            .expect("Everyday80 hiding row at bv=19");
        let e80_plan = UniformPlan::from_params(BinPcsParams::from_row(e80_row).unwrap(), MIN_UNIFORM_ROWS_128).unwrap();
        opening_and_shift_solver_at::<BinExt192>(&e80_plan);

        // `pad_null < target.field_bits() / 64` guard prevents `PlanChoice::Pinned`
        // from silently under-masking (canonical `18/Classical128/pow=20` has `queries = 60`,
        // `pad_bits = 6`, `pad_null = 4 < 5`).
        let short_null_params = BinPcsParams::new_with_schedule(18, 6, vec![5], 7, BinTarget::Classical128, 20).unwrap();
        assert_eq!(short_null_params.canonical().unwrap(), short_null_params);
        let short_pad_bits = (short_null_params.queries + 2).next_power_of_two().trailing_zeros() as usize;
        assert!((1usize << short_pad_bits) - short_null_params.queries < BinExt::WORDS);
        let short_plan = UniformPlan {
            params: short_null_params.clone(),
            uniform_rows: MIN_UNIFORM_ROWS_128,
            pad_bits: short_pad_bits,
        };
        assert_eq!(short_plan.validate(), Err(BinPcsError::Size));
        assert_eq!(UniformPlan::from_params(short_null_params, MIN_UNIFORM_ROWS_128), Err(BinPcsError::Size));

        // Canonical `Common128` row (`lastWireRows0`: `bv = 19, rate = 1/256, folds = [6, 1],
        // final = 6, pow = 20 -> queries = 29, pad_bits = 5, pad_null = 3 == BinExt192::WORDS`)
        // is valid for `BinExt192` (`192` bits) yet rejected by `open_hidden_batch_encoded::<BinExt>`
        // (`E::WORDS = 5 > 3`) with `InfeasibleShape`.
        let narrow_common = BinPcsParams::new_with_schedule(19, 8, vec![6, 1], 6, BinTarget::Common128, 20).unwrap();
        assert_eq!(narrow_common.queries, 29);
        let narrow_plan = UniformPlan::from_params(narrow_common.clone(), MIN_UNIFORM_ROWS_128).unwrap();
        assert_eq!((1usize << narrow_plan.pad_bits) - narrow_plan.params.queries, BinExt192::WORDS);
        {
            let n_words = 1usize << narrow_plan.params.word_vars;
            let data = vec![0u64; n_words];
            let mut u_seed = SplitMix64::new(0x9999);
            let (comm_n, state_n) = narrow_plan.commit(&data, || u_seed.next_u64());
            let mut tn = BinTranscript::new(b"narrow-common");
            let bound_n = BoundStatement::new(&narrow_plan.params, &comm_n);
            let dummy = (vec![BinExt::ONE; narrow_plan.params.bit_vars], BinExt::ZERO);
            assert_eq!(
                narrow_plan.open_hidden_batch_encoded(&bound_n, &state_n, &dummy, None, FiberWire::Full, &mut tn),
                Err(UniformError::InfeasibleShape)
            );
        }
        // A non-canonical `pad_null = 2 < 3` on a 192-bit target is refused by `validate`.
        let mut too_narrow = narrow_plan.clone();
        too_narrow.params.queries = 30;
        assert!(too_narrow.validate().is_err());

        // Tight `(18, 6)` `Classical128` (`queries = 59`, `pad_null = 5 == BinExt::WORDS`):
        // honest openings succeed cleanly through `GeneralPosition` retry when `pad_row_rank == 320`.
        let p18 = UniformPlan::for_slab_128(18, BinTarget::Classical128).unwrap();
        assert_eq!((1usize << p18.pad_bits) - p18.params.queries, BinExt::WORDS);
        let n18 = 1usize << p18.params.word_vars;
        let data18 = vec![0u64; n18];
        let mut rng18 = SplitMix64::new(0x1806_5905);
        let mut ok18 = false;
        for attempt in 0..64u64 {
            let mut u_seed = SplitMix64::new(0x1806_0000 + attempt);
            let (comm18, state18) = p18.commit(&data18, || u_seed.next_u64());
            let mut u_seed2 = SplitMix64::new(0x1806_0000 + attempt);
            let full18: Vec<u64> = (0..n18).map(|i| if p18.is_uniform(i) { u_seed2.next_u64() } else { 0 }).collect();
            let z18: Vec<BinExt> = (0..p18.params.bit_vars).map(|_| rand_ext(&mut rng18)).collect();
            let claim18 = (z18.clone(), crate::poly::mle_eval_bits(&full18, &z18));
            let mut tp18 = BinTranscript::new(b"tight-18-6");
            tp18.absorb_digest(b"root", &comm18.root);
            let bound18 = BoundStatement::new(&p18.params, &comm18);
            match p18.open_hidden_batch_encoded(&bound18, &state18, &claim18, None, FiberWire::Full, &mut tp18) {
                Ok(proof18) => {
                    let mut tv18 = BinTranscript::new(b"tight-18-6");
                    tv18.absorb_digest(b"root", &comm18.root);
                    p18.verify_bound(&bound18, &comm18, core::slice::from_ref(&claim18), None, &proof18, &mut tv18).unwrap();
                    ok18 = true;
                    break;
                }
                Err(UniformError::GeneralPosition) => continue,
                Err(e) => panic!("unexpected error on tight (18, 6): {e:?}"),
            }
        }
        assert!(ok18, "tight (18, 6) opening must succeed cleanly via GeneralPosition retry");

        // H-08 negative regression: malformed `UniformPlan` fields (`uniform_rows < 16`,
        // `uniform_rows > rows()`, `pad_bits >= 64`) MUST be rejected without panicking in
        // `open`, `verify`, and `verify_bound`!
        let mut low_rows = plan.clone();
        low_rows.uniform_rows = MIN_UNIFORM_ROWS_128 - 1;
        assert_eq!(low_rows.open(&state_a, &claims, None, &mut BinTranscript::new(b"bad")), Err(UniformError::Pcs(BinPcsError::Size)));
        assert_eq!(low_rows.verify(&comm_a, &claims, None, &proof_a, &mut BinTranscript::new(b"bad")), Err(BinPcsError::Size));
        assert_eq!(low_rows.verify_bound(&bound_v, &comm_a, &claims, None, &proof_a, &mut BinTranscript::new(b"bad")), Err(BinPcsError::Size));

        let mut huge_rows = plan.clone();
        huge_rows.uniform_rows = plan.rows() + 1;
        assert_eq!(huge_rows.open(&state_a, &claims, None, &mut BinTranscript::new(b"bad")), Err(UniformError::Pcs(BinPcsError::Size)));
        assert_eq!(huge_rows.verify(&comm_a, &claims, None, &proof_a, &mut BinTranscript::new(b"bad")), Err(BinPcsError::Size));
        assert_eq!(huge_rows.verify_bound(&bound_v, &comm_a, &claims, None, &proof_a, &mut BinTranscript::new(b"bad")), Err(BinPcsError::Size));

        let mut huge_pad = plan.clone();
        huge_pad.pad_bits = 64;
        assert_eq!(huge_pad.open(&state_a, &claims, None, &mut BinTranscript::new(b"bad")), Err(UniformError::Pcs(BinPcsError::Size)));
        assert_eq!(huge_pad.verify(&comm_a, &claims, None, &proof_a, &mut BinTranscript::new(b"bad")), Err(BinPcsError::Size));
        assert_eq!(huge_pad.verify_bound(&bound_v, &comm_a, &claims, None, &proof_a, &mut BinTranscript::new(b"bad")), Err(BinPcsError::Size));
    }

    #[cfg(feature = "comparison-params")]
    #[test]
    fn uniform_plan_rejects_non_deployable_conventional128() {
        assert_eq!(
            UniformPlan::default_128(20, BinTarget::Conventional128),
            Err(BinPcsError::Shape)
        );
        let conv_params = BinPcsParams::for_target(20, BinTarget::Conventional128).unwrap();
        let forged = UniformPlan {
            params: conv_params,
            uniform_rows: MIN_UNIFORM_ROWS_128,
            pad_bits: 7,
        };
        assert_eq!(forged.validate(), Err(BinPcsError::Shape));
    }

    /// Reference scalar nested-Vec elimination (the pre-SIMD baseline) for differential testing
    /// and speedup measurement against [`FlatMatrix::eliminate`].
    pub(super) fn eliminate_scalar_ref(rows: &mut [Vec<GF2_64>], n: usize) -> Vec<usize> {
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

    #[test]
    fn partial_pivot_panels_match_scalar_rank() {
        // The missing pivots change the panel stride. The odd tail crosses two panels.
        let mut rng = SplitMix64::new(0x5041_4e45_4c);
        let (m, n) = (79, 73);
        let mut matrix = FlatMatrix::zeros(m, n);
        for row in matrix.data.chunks_exact_mut(n) {
            for (j, x) in row.iter_mut().enumerate() {
                if !matches!(j, 2 | 31 | 32 | 53) {
                    *x = GF2_64(rng.next_u64());
                }
            }
        }
        let mut rows: Vec<_> = matrix.data.chunks_exact(n).map(<[_]>::to_vec).collect();
        let expected = eliminate_scalar_ref(&mut rows, n).len();
        assert_eq!(expected, n - 4);
        assert_eq!(matrix.forward_rank(n), expected);
    }

    #[test]
    fn flat_simd_eliminate_matches_scalar_and_micro_shapes_roundtrip() {
        use std::time::Instant;

        // 1. Differential correctness + timing on a 256 x 272 GF(2^64) matrix.
        let mut rng = SplitMix64::new(0xE11A_51AD);
        let (m, n) = (256usize, 272usize);
        let mut scalar_rows: Vec<Vec<GF2_64>> = (0..m)
            .map(|_| (0..n).map(|_| GF2_64(rng.next_u64())).collect())
            .collect();
        let mut flat = FlatMatrix::zeros(m, n);
        for (i, row) in scalar_rows.iter().enumerate() {
            flat.row_mut(i).copy_from_slice(row);
        }

        let t0 = Instant::now();
        let piv_scalar = eliminate_scalar_ref(&mut scalar_rows, n);
        let dt_scalar = t0.elapsed();

        let t1 = Instant::now();
        let piv_flat = flat.eliminate(n);
        let dt_flat = t1.elapsed();

        assert_eq!(piv_flat, piv_scalar);
        for (i, row) in scalar_rows.iter().enumerate() {
            assert_eq!(flat.row(i), row.as_slice(), "row {i} mismatch");
        }

        // Also test blocked `forward_rank` on a 451x420 general_position-sized matrix (with a
        // rank-5 deficiency, matching the exact codimension-5 general_position check!).
        let (gm, gn) = (451usize, 420usize);
        let mut gp_scalar: Vec<Vec<GF2_64>> = (0..gm)
            .map(|i| {
                let mut row: Vec<GF2_64> = (0..gn).map(|_| GF2_64(rng.next_u64())).collect();
                if i >= 415 {
                    row = (0..gn).map(|c| GF2_64::ZERO ^ GF2_64(if c == 0 { 0 } else { 0 })).collect();
                }
                row
            })
            .collect();
        // Force last 36 rows to be random linear combos of the first 415 rows (exact rank = 415).
        for i in 415..gm {
            let a = GF2_64(rng.next_u64());
            let b = GF2_64(rng.next_u64());
            let r0 = i % 200;
            let r1 = (i * 7 + 13) % 415;
            for c in 0..gn {
                gp_scalar[i][c] = a * gp_scalar[r0][c] ^ b * gp_scalar[r1][c];
            }
        }
        let mut gp_flat = FlatMatrix::zeros(gm, gn);
        for (i, row) in gp_scalar.iter().enumerate() {
            gp_flat.row_mut(i).copy_from_slice(row);
        }
        let ts = Instant::now();
        let rk_scalar = eliminate_scalar_ref(&mut gp_scalar, gn).len();
        let dt_gp_scalar = ts.elapsed();
        let tf = Instant::now();
        let rk_flat = gp_flat.forward_rank(gn);
        let dt_gp_flat = tf.elapsed();
        assert_eq!(rk_flat, 415);
        assert_eq!(rk_flat, rk_scalar);

        eprintln!(
            "[bench] eliminate {m}x{n}: scalar={:.2}ms flat+SIMD={:.2}ms ({:.2}x) | gp-rank {gm}x{gn}: scalar={:.2}ms blocked-SIMD={:.2}ms ({:.2}x)",
            dt_scalar.as_secs_f64() * 1e3,
            dt_flat.as_secs_f64() * 1e3,
            dt_scalar.as_secs_f64() / dt_flat.as_secs_f64().max(1e-9),
            dt_gp_scalar.as_secs_f64() * 1e3,
            dt_gp_flat.as_secs_f64() * 1e3,
            dt_gp_scalar.as_secs_f64() / dt_gp_flat.as_secs_f64().max(1e-9),
        );

        // 2. Certified sub-2^20 micro-shapes: 18/Classical128 (rate 1/64, pad_bits=6) and
        //    19/Qrom128 (rate 1/32, pad_bits=7); 16 and 17 honestly return Err(Size).
        for bv in [16usize, 17] {
            assert_eq!(UniformPlan::for_slab_128(bv, BinTarget::Classical128), Err(BinPcsError::Size));
            assert_eq!(UniformPlan::for_slab_128(bv, BinTarget::Qrom128), Err(BinPcsError::Size));
        }

        let cases = [
            (18usize, BinTarget::Classical128, 6usize, 6usize, 1024usize),
            (19usize, BinTarget::Classical128, 4usize, 7usize, 2048usize),
            (19usize, BinTarget::Qrom128, 5usize, 7usize, 2048usize),
            (20usize, BinTarget::Qrom128, 3usize, 8usize, 4096usize),
        ];
        for (bv, target, want_rate, want_pad, want_data) in cases {
            let plan = UniformPlan::for_slab_128(bv, target)
                .unwrap_or_else(|e| panic!("bv={bv} {target:?}: {e:?}"));
            assert_eq!(plan.uniform_rows, MIN_UNIFORM_ROWS_128);
            assert_eq!(plan.params.log_inv_rate, want_rate, "bv={bv} {target:?}");
            assert_eq!(plan.pad_bits, want_pad, "bv={bv} {target:?}");
            assert_eq!(plan.data_words(), want_data, "bv={bv} {target:?}");
            assert!(
                (1usize << plan.pad_bits) - plan.params.queries >= 5,
                "bv={bv} {target:?}: need >= 5 spare pad words/row for full BinExt pad-kernel span"
            );
            assert_eq!(plan.params.canonical().unwrap(), plan.params);
            if target == BinTarget::Qrom128 {
                assert!(plan.params.qrom_bits >= 128.0);
            } else {
                assert!(plan.params.classical_bits >= 128.0);
            }

            let n_words = 1usize << plan.params.word_vars;
            let data: Vec<u64> = (0..n_words).map(|i| if plan.is_uniform(i) { 0 } else { rng.next_u64() }).collect();
            let mut u_seed = SplitMix64::new(0x7700 + bv as u64);
            let tc = Instant::now();
            let (comm, state) = plan.commit(&data, || u_seed.next_u64());
            let dt_commit = tc.elapsed();
            let next = u_seed.next_u64();

            let mut u_seed = SplitMix64::new(0x7700 + bv as u64);
            let full: Vec<u64> = (0..n_words).map(|i| if plan.is_uniform(i) { u_seed.next_u64() } else { data[i] }).collect();
            assert_eq!(next, u_seed.next_u64(), "uniform tape consumption");
            let mut expected = vec![GF2_64::ZERO; n_words];
            for (i, &word) in full.iter().enumerate() {
                expected[plan.code_index(i)] = GF2_64(word);
            }
            mobius_gf64(&mut expected);
            assert_eq!(&state.coeffs[..], &expected[..], "committed permutation");
            let z: Vec<BinExt> = (0..plan.params.bit_vars).map(|_| rand_ext(&mut rng)).collect();
            let claims = vec![(z.clone(), crate::poly::mle_eval_bits(&full, &z))];

            let to = Instant::now();
            let (proof, coins) = plan
                .open_inner(None, &state, &claims, None, &mut BinTranscript::new(b"micro-shape"))
                .expect("general position");
            let dt_open = to.elapsed();

            let tv = Instant::now();
            plan.verify(&comm, &claims, None, &proof, &mut BinTranscript::new(b"micro-shape")).unwrap();
            let dt_verify = tv.elapsed();

            let tgp = Instant::now();
            assert!(plan.general_position(&plan.code_claims(&claims), None, &coins));
            let dt_gp = tgp.elapsed();

            let proof_bytes = proof.to_bytes().len();
            eprintln!(
                "[bench] UniformPlan bv={bv} {target:?} rate=1/{} q={} data_w={} | commit={:.2}ms open={:.2}ms (gp={:.2}ms) verify={:.2}ms size={} B ({:.1} KiB)",
                1usize << plan.params.log_inv_rate,
                plan.params.queries,
                plan.data_words(),
                dt_commit.as_secs_f64() * 1e3,
                dt_open.as_secs_f64() * 1e3,
                dt_gp.as_secs_f64() * 1e3,
                dt_verify.as_secs_f64() * 1e3,
                proof_bytes,
                proof_bytes as f64 / 1024.0,
            );
        }
    }

    #[test]
    fn uniform_plan_commit_refuses_invalid_shape_before_randomness() {
        let plan = UniformPlan::for_slab_128(18, BinTarget::Classical128).unwrap();
        let data = vec![0; 1 << plan.params.word_vars];
        let mut bad = plan.clone();
        bad.uniform_rows = plan.rows() + 1;
        assert!(bad.try_commit(&data, || panic!("unexpected entropy draw")).is_err());
        bad = plan.clone();
        bad.pad_bits = usize::MAX;
        assert!(bad.try_commit(&data, || panic!("unexpected entropy draw")).is_err());
        assert!(plan.try_commit(&data[1..], || panic!("unexpected entropy draw")).is_err());
    }

    #[test]
    fn tower_fused_family_rank_and_pencil_gp_and_lazy_pad_row_rank_match_reference() {
        let plan = UniformPlan::for_slab_128(19, BinTarget::Classical128).unwrap();
        let n_words = 1usize << plan.params.word_vars;
        let mut rng = SplitMix64::new(0xC4A2_BA5E);
        let data: Vec<u64> = (0..n_words).map(|i| if plan.is_uniform(i) { 0 } else { rng.next_u64() }).collect();
        let mut u_seed = SplitMix64::new(0x7109);
        let (_comm, state) = plan.commit(&data, || u_seed.next_u64());
        let mut u_seed = SplitMix64::new(0x7109);
        let full: Vec<u64> = (0..n_words).map(|i| if plan.is_uniform(i) { u_seed.next_u64() } else { data[i] }).collect();
        let z: Vec<BinExt> = (0..plan.params.bit_vars).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z.clone(), crate::poly::mle_eval_bits(&full, &z))];
        let (_proof, coins) = plan.open_inner(None, &state, &claims, None, &mut BinTranscript::new(b"tower-diff")).unwrap();
        let code_claims = plan.code_claims(&claims);

        // 1. `pencil_general_position` (`10 x 16`, O(1)) agrees on good coins and refuses degenerate beta = 0.
        assert!(plan.pencil_general_position(&code_claims, None, &coins));
        let mut deg_coins = coins.clone();
        deg_coins.folds.iter_mut().for_each(|(_, b)| *b = BinExt::ZERO);
        assert!(!plan.pencil_general_position(&code_claims, None, &deg_coins));

        // 1b. `stage_rounds_transpose_prefix` matches full `first_round_blocks` + `stage_rounds_transpose`
        // entry-for-entry on `0..j * max_len`.
        {
            let f0 = plan.f0();
            let rows = plan.rows();
            let j = plan.uniform_rows;
            let col_bits = plan.row_bits();
            let cols = 1usize << col_bits;
            let max_len = (coins.queries.len() + 30).min(cols);
            let subs = plan.params.subspaces(plan.params.word_vars + 1);
            let phi = PhiLut::new(&powers_alpha(coins.ring_alpha));
            let monos = vec![(StreamingEq::new_monomial(&code_claims[0].0[6..6 + f0 + col_bits]), BinExt::ONE)];
            let (w_full, _) = first_round_blocks(cols << f0, &monos, &phi, None, None);
            let full_tr = stage_rounds_transpose(w_full, &coins.folds[..f0], &subs, j * cols, |i| ((i % cols) << f0) | (rows - j + i / cols));
            let pref_tr = stage_rounds_transpose_prefix(cols << f0, &coins.folds[..f0], &subs, &monos, &phi, None, rows, j, max_len);
            assert_eq!(pref_tr.len(), full_tr.len());
            for b in 0..full_tr.len() {
                for v in 0..j {
                    assert_eq!(&pref_tr[b][v * max_len..(v + 1) * max_len], &full_tr[b][v * cols..v * cols + max_len]);
                }
            }
        }

        // 2. Fused tower family rank matches explicit `FlatMatrix::forward_rank` on BOTH square minor and full matrix.
        let family = plan.family(&code_claims, None, &coins).expect("family");
        let need = BinExt::BITS * code_claims.len() + 4 * BinExt::WORDS * plan.f0();
        let target_rank = need - BinExt::WORDS;
        let c0 = need - 4 * BinExt::WORDS;
        let mut sq = FlatMatrix::zeros(target_rank, target_rank);
        let mut full_row = vec![GF2_64::ZERO; need];
        for r in 0..target_rank {
            family.view_into(r, &mut full_row);
            sq.row_mut(r)[..c0].copy_from_slice(&full_row[..c0]);
            sq.row_mut(r)[c0..].copy_from_slice(&full_row[c0 + BinExt::WORDS..]);
        }
        let rk_ref_sq = sq.forward_rank(target_rank);
        let rk_tower_sq = crate::gf256_rank::forward_rank_family_gf64(
            &family.unit,
            family.unit_stride,
            plan.uniform_rows,
            family.vw.len(),
            &family.generators,
            &family.members[..target_rank],
            c0,
            BinExt::WORDS,
        );
        assert_eq!(rk_tower_sq, rk_ref_sq);
        assert_eq!(rk_tower_sq, target_rank);

        // 3. Lazy forward-echelon `pad_row_rank` matches reference `null_space_flat + mle_eval_bits`.
        let pad_ref = |pt: &[BinExt], qs: &[usize]| -> usize {
            let s = plan.pad_bits;
            if pt[6 + s..6 + plan.row_bits()].contains(&BinExt::ONE) {
                return 0;
            }
            let len = 1usize << s;
            let subs = plan.params.subspaces(plan.params.word_vars + 1);
            let mut mat = FlatMatrix::zeros(qs.len(), len);
            for (i, &o) in qs.iter().enumerate() {
                let row = mat.row_mut(i);
                row[0] = GF2_64::ONE;
                for t in 0..s {
                    let y = subs.point(plan.f0() + t, o >> t);
                    for j in 0..1usize << t {
                        let hi = row[j] * y;
                        row[j + (1 << t)] = hi;
                        row[j] ^= hi;
                    }
                }
            }
            let mut basis = vec![BinExt::ZERO; BinExt::BITS];
            let mut rk = 0usize;
            let mut scaled = vec![0u64; len];
            for k in null_space_flat(mat, len) {
                for bit in 0..64 {
                    let scale = GF2_64(1u64 << bit);
                    for (dst, &x) in scaled.iter_mut().zip(&k) {
                        *dst = (x * scale).0;
                    }
                    let mut v = crate::poly::mle_eval_bits(&scaled, &pt[..6 + s]);
                    while let Some(p) = v.words().iter().enumerate().find_map(|(i, w)| {
                        (w.0 != 0).then(|| i * 64 + w.0.trailing_zeros() as usize)
                    }) {
                        if basis[p] == BinExt::ZERO {
                            basis[p] = v;
                            rk += 1;
                            if rk == BinExt::BITS {
                                return rk;
                            }
                            break;
                        }
                        v ^= basis[p];
                    }
                }
            }
            rk
        };
        assert_eq!(plan.pad_row_rank(&z, &coins.queries), pad_ref(&z, &coins.queries));
        assert_eq!(plan.pad_row_rank(&z, &coins.queries), BinExt::BITS);
        let mut low_z = z.clone();
        low_z[..6 + plan.pad_bits].fill(BinExt::ZERO);
        assert_eq!(plan.pad_row_rank(&low_z, &coins.queries), pad_ref(&low_z, &coins.queries));
        let mut bad_hi = z.clone();
        bad_hi[6 + plan.pad_bits] = BinExt::ONE;
        assert_eq!(plan.pad_row_rank(&bad_hi, &coins.queries), 0);
    }

    #[test]
    fn open_errors_leave_caller_transcript_untouched() {
        let plan = UniformPlan::for_slab_128(18, BinTarget::Classical128).unwrap();
        let n_words = 1usize << plan.params.word_vars;
        let data = vec![0u64; n_words];
        let mut u_seed = SplitMix64::new(0x1234);
        let (_comm, state) = plan.commit(&data, || u_seed.next_u64());

        // Malformed claim length and infeasible claim count must leave `t` untouched.
        let mut t = BinTranscript::new(b"transactional-open");
        let expected_challenge = t.clone().challenge_ext();
        assert_eq!(
            plan.open(&state, &[(vec![BinExt::ZERO; 3], BinExt::ZERO)], None, &mut t),
            Err(UniformError::Pcs(BinPcsError::Claims))
        );
        assert_eq!(t.clone().challenge_ext(), expected_challenge);

        let many_claims = vec![(vec![BinExt::ZERO; 18], BinExt::ZERO); 64];
        assert_eq!(
            plan.open(&state, &many_claims, None, &mut t),
            Err(UniformError::InfeasibleShape)
        );
        assert_eq!(t.challenge_ext(), expected_challenge);
    }
}
