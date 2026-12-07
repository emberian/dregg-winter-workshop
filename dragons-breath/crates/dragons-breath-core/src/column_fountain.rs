//! Output-column strip fountain over a public weight, with Reed-Solomon error correction.
//!
//! `W in F^{K x N}` is public. It is cut along the output columns into `B` strips `W_s` of `N/B`
//! columns each. The worker for task point `a` (distinct, nonzero) holds a single coded strip
//! `C_a = sum_s a^s W_s` (`K x N/B`) and answers any query matrix `q` with `q C_a`. For a fixed
//! query row and output column the answers over the tasks are evaluations of the polynomial
//! `sum_s (q W_s) a^s` of degree `< B`, so `n >= B + 2e` answers recover all `B` blocks `q W_s`
//! while correcting `e` wrong answers (erasures are simply absent answers).
//!
//! Because `W` is public and the query is already masked by the row layer, this layer needs no
//! mask of its own.
//!
//! The module also holds the single-row alternative, [`InnerK`]: a Lagrange-masked sub-sharding of
//! the inner dimension in which a device holds only `1/ks` of the rows of `W`, at the price of
//! returning a full-width answer.
//!
//! Evidence of a wrong answer is a [`SlashCert`]: the signed answers plus one accused task and one
//! output column, checkable offline by re-running bounded-distance decoding. See its docs for what
//! that does and does not establish.

use crate::field::{batch_finv, dot, fadd, finv, fmul, fpow, fsub, le_blocks, lincomb, matmul, matmul_slice, powers, Mat, Xof, P};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use dregg_id::ed448::{
    Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN,
};
use dregg_id::node::OperatorId;
use dregg_id::slash::{verify_signed_statement, FraudKind, FraudProofEnvelope, FraudStatement};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;
use zeroize::Zeroize;

// ---------------------------------------------------------------------------------------------
// Reed-Solomon decoding over arbitrary distinct nonzero points
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DecodeError {
    /// Inconsistent lengths, values outside the field, or too few points for the stated radius.
    Shape,
    ZeroPoint,
    DuplicatePoint,
    /// Berlekamp-Massey produced a locator of degree above the budget or without constant term 1.
    Locator,
    /// The locator's root set or the actual mismatch set exceeds the budget.
    TooManyErrors,
    /// The locator's root set differs from the actual set of mismatching positions.
    Inconsistent,
}

/// A decode failure at one flattened response position.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnFailure {
    pub flat: usize,
    pub error: DecodeError,
}

/// One decoded column: polynomial coefficients (low degree first) and the positions, among the
/// received answers, that disagree with that polynomial.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColumnDecode {
    pub coefficients: Vec<u32>,
    pub errors: Vec<usize>,
}

/// Largest error count a code of `n` received points and dimension `dim` can correct.
pub fn max_correctable(n: usize, dim: usize) -> usize {
    n.saturating_sub(dim) / 2
}

fn eval_poly(p: &[u32], x: u32) -> u32 {
    p.iter().rev().fold(0u32, |acc, &c| fadd(fmul(acc, x), c))
}

/// Berlekamp-Massey on a syndrome sequence: connection polynomial (constant term 1) and length.
fn berlekamp_massey(s: &[u32]) -> (Vec<u32>, usize) {
    let mut c = vec![1u32];
    let mut b = vec![1u32];
    let (mut l, mut shift, mut last_d) = (0usize, 1usize, 1u32);
    for (step, &sv) in s.iter().enumerate() {
        if c.len() <= l {
            c.resize(l + 1, 0);
        }
        let mut d = sv;
        for i in 1..=l {
            d = fadd(d, fmul(c[i], s[step - i]));
        }
        if d == 0 {
            shift += 1;
            continue;
        }
        let factor = fmul(d, finv(last_d));
        let old_c = c.clone();
        if c.len() < b.len() + shift {
            c.resize(b.len() + shift, 0);
        }
        for i in 0..b.len() {
            c[i + shift] = fsub(c[i + shift], fmul(factor, b[i]));
        }
        if 2 * l <= step {
            l = step + 1 - l;
            b = old_c;
            last_d = d;
            shift = 1;
        } else {
            shift += 1;
        }
    }
    c.resize(l + 1, 0);
    (c, l)
}

/// Inverse-Vandermonde style interpolation operator for a fixed set of `dim` points:
/// `rows[i]` are the coefficients of the Lagrange basis polynomial of point `i`.
struct Interp {
    /// Row-major `dim x dim`, transposed so that coefficient `d` is the dot with `col[d]`.
    by_degree: Vec<u32>,
}

impl Interp {
    fn new(xs: &[u32]) -> Interp {
        let d = xs.len();
        // M(x) = prod (x - x_j), degree d.
        let mut m = vec![0u32; d + 1];
        m[0] = 1;
        for (deg, &xj) in xs.iter().enumerate() {
            for i in (0..=deg + 1).rev() {
                let lower = if i > 0 { m[i - 1] } else { 0 };
                m[i] = fsub(lower, fmul(xj, m[i]));
            }
        }
        let mut by_degree = vec![0u32; d * d];
        let mut den = vec![0u32; d];
        let mut q = vec![0u32; d];
        for (i, &xi) in xs.iter().enumerate() {
            // q = M / (x - xi) by synthetic division.
            let mut carry = 0u32;
            for deg in (0..d).rev() {
                carry = fadd(m[deg + 1], fmul(carry, xi));
                q[deg] = carry;
            }
            den[i] = eval_poly(&q, xi);
            for deg in 0..d {
                by_degree[deg * d + i] = q[deg];
            }
        }
        batch_finv(&mut den);
        for row in by_degree.chunks_exact_mut(d) {
            for (v, &w) in row.iter_mut().zip(&den) {
                *v = fmul(*v, w);
            }
        }
        Interp { by_degree }
    }

    /// Direct Lagrange erasure interpolation of `strips` matrix coefficients from `strips` verified
    /// worker responses at `xs` (`xs.len() == strips == responses.len()`).
    fn decode_strips(xs: &[u32], responses: &[&Mat], n_cols: usize) -> Mat {
        let slices: Vec<&[u32]> = responses.iter().map(|m| m.d.as_slice()).collect();
        Self::decode_strip_slices(xs, &slices, responses[0].r, responses[0].c, n_cols)
    }

    fn decode_strip_slices(xs: &[u32], responses: &[&[u32]], r: usize, width: usize, n_cols: usize) -> Mat {
        let strips = xs.len();
        debug_assert_eq!(responses.len(), strips);
        debug_assert_eq!(strips * width, n_cols);
        let interp = Interp::new(xs);
        let mut product = Mat::zeros(r, n_cols);
        let mut plane = vec![0u32; r * width];
        let mut terms: Vec<(u32, &[u32])> = Vec::with_capacity(strips);
        for (s, coeffs) in interp.by_degree.chunks_exact(strips).enumerate() {
            terms.clear();
            for (&c, &slice) in coeffs.iter().zip(responses) {
                terms.push((c, slice));
            }
            lincomb(&mut plane, &terms);
            for (row, src) in plane.chunks_exact(width).enumerate() {
                product.row_mut(row)[s * width..(s + 1) * width].copy_from_slice(src);
            }
        }
        product
    }
}

/// Precomputed barycentric weights `w_u = 1 / prod_{v != u} (xs[u] - xs[v])` so each subsequent
/// evaluation at a point `gamma` takes `O(B)` field ops instead of `O(B^2)`.
struct Barycentric<'a> {
    xs: &'a [u32],
    inv_w: Vec<u32>,
}

impl<'a> Barycentric<'a> {
    fn new(xs: &'a [u32]) -> Self {
        let mut den: Vec<u32> = xs
            .iter()
            .enumerate()
            .map(|(u, &xu)| {
                let mut d = 1u32;
                for (v, &xv) in xs.iter().enumerate() {
                    if u != v {
                        d = fmul(d, fsub(xu, xv));
                    }
                }
                d
            })
            .collect();
        batch_finv(&mut den);
        Self { xs, inv_w: den }
    }

    fn eval_weights(&self, gamma: u32) -> Vec<u32> {
        let mut num_all = 1u32;
        let mut diff: Vec<u32> = self
            .xs
            .iter()
            .map(|&x| {
                let d = fsub(gamma, x);
                num_all = fmul(num_all, d);
                d
            })
            .collect();
        batch_finv(&mut diff);
        for (d, &iw) in diff.iter_mut().zip(&self.inv_w) {
            *d = fmul(num_all, fmul(iw, *d));
        }
        diff
    }
}

/// Barycentric Lagrange weights `lambda_u(gamma) = prod_{v != u} (gamma - xs[v]) / (xs[u] - xs[v])`
/// for distinct `xs` and `gamma` not in `xs`.
pub fn lagrange_eval_weights(xs: &[u32], gamma: u32) -> Vec<u32> {
    Barycentric::new(xs).eval_weights(gamma)
}

/// A Reed-Solomon code of dimension `dim` over the received evaluation points, with a decoding
/// budget of `max_errors` wrong answers. Needs `points.len() >= dim + 2 * max_errors`.
pub struct RsCode {
    points: Vec<u32>,
    inv_points: Vec<u32>,
    dim: usize,
    max_errors: usize,
    /// `2 * max_errors` rows of `n`: `a_i^r / prod_{j != i} (a_i - a_j)`.
    syndrome_map: Vec<u32>,
}

/// Interpolation operators keyed by the set of points they were built on.
#[derive(Default)]
pub struct InterpCache {
    map: BTreeMap<Vec<u32>, Interp>,
}

impl InterpCache {
    const CAP: usize = 128;
}

impl RsCode {
    pub fn new(points: &[u32], dim: usize, max_errors: usize) -> Result<RsCode, DecodeError> {
        let n = points.len();
        if dim == 0 || n < dim + 2 * max_errors {
            return Err(DecodeError::Shape);
        }
        if points.iter().any(|&a| a == 0 || a >= P) {
            return Err(DecodeError::ZeroPoint);
        }
        let unique: BTreeSet<u32> = points.iter().copied().collect();
        if unique.len() != n {
            return Err(DecodeError::DuplicatePoint);
        }
        // One batch inversion covers the `n` node products and the `n` points.
        let mut inv = vec![0u32; 2 * n];
        for i in 0..n {
            let mut node = 1u32;
            for j in 0..n {
                if i != j {
                    node = fmul(node, fsub(points[i], points[j]));
                }
            }
            inv[i] = node;
            inv[n + i] = points[i];
        }
        batch_finv(&mut inv);
        let (inv_node, inv_points) = inv.split_at(n);
        let mut syndrome_map = vec![0u32; 2 * max_errors * n];
        let mut powers = vec![1u32; n];
        for r in 0..2 * max_errors {
            for i in 0..n {
                syndrome_map[r * n + i] = fmul(powers[i], inv_node[i]);
                powers[i] = fmul(powers[i], points[i]);
            }
        }
        Ok(RsCode { points: points.to_vec(), inv_points: inv_points.to_vec(), dim, max_errors, syndrome_map })
    }

    pub fn dim(&self) -> usize {
        self.dim
    }
    pub fn max_errors(&self) -> usize {
        self.max_errors
    }
    pub fn len(&self) -> usize {
        self.points.len()
    }
    pub fn is_empty(&self) -> bool {
        self.points.is_empty()
    }

    /// Bounded-distance decoding of one received word. The final check, that the set of positions
    /// disagreeing with the interpolated polynomial equals the locator's root set, is mandatory.
    pub fn decode_with(
        &self,
        values: &[u32],
        cache: &mut InterpCache,
    ) -> Result<ColumnDecode, DecodeError> {
        let n = self.points.len();
        if values.len() != n || values.iter().any(|&v| v >= P) {
            return Err(DecodeError::Shape);
        }
        let syndromes: Vec<u32> = (0..2 * self.max_errors)
            .map(|r| dot(&self.syndrome_map[r * n..(r + 1) * n], values))
            .collect();
        let mut errors: Vec<usize> = Vec::new();
        if syndromes.iter().any(|&s| s != 0) {
            let (locator, degree) = berlekamp_massey(&syndromes);
            if degree > self.max_errors || locator.first() != Some(&1) {
                return Err(DecodeError::Locator);
            }
            errors = (0..n).filter(|&i| eval_poly(&locator, self.inv_points[i]) == 0).collect();
            if errors.len() != degree || errors.len() > self.max_errors {
                return Err(DecodeError::TooManyErrors);
            }
        }
        let skip: BTreeSet<usize> = errors.iter().copied().collect();
        let chosen: Vec<usize> = (0..n).filter(|i| !skip.contains(i)).take(self.dim).collect();
        if chosen.len() < self.dim {
            return Err(DecodeError::Shape);
        }
        let key: Vec<u32> = chosen.iter().map(|&i| self.points[i]).collect();
        if !cache.map.contains_key(&key) {
            if cache.map.len() >= InterpCache::CAP {
                cache.map.clear();
            }
            cache.map.insert(key.clone(), Interp::new(&key));
        }
        let interp = &cache.map[&key];
        let y: Vec<u32> = chosen.iter().map(|&i| values[i]).collect();
        let coefficients: Vec<u32> = (0..self.dim)
            .map(|d| dot(&interp.by_degree[d * self.dim..(d + 1) * self.dim], &y))
            .collect();
        let chosen_set: BTreeSet<usize> = chosen.into_iter().collect();
        let mut actual = Vec::new();
        for i in 0..n {
            if !chosen_set.contains(&i) && eval_poly(&coefficients, self.points[i]) != values[i] {
                actual.push(i);
            }
        }
        // Positions in `chosen` agree by construction; the rest must be exactly the located set.
        if actual.len() > self.max_errors {
            return Err(DecodeError::TooManyErrors);
        }
        if actual != errors {
            return Err(DecodeError::Inconsistent);
        }
        Ok(ColumnDecode { coefficients, errors })
    }

    /// Decode one received word with a throwaway cache.
    pub fn decode(&self, values: &[u32]) -> Result<ColumnDecode, DecodeError> {
        self.decode_with(values, &mut InterpCache::default())
    }

    /// Decode every position of equally shaped response matrices (one per received point, same
    /// order as the code's points). Returns, for each degree in `keep`, the matrix of coefficients,
    /// and the received indices found wrong with the first flat position where each was caught.
    pub fn decode_matrices(
        &self,
        responses: &[&Mat],
        keep: core::ops::Range<usize>,
    ) -> Result<MatrixDecode, ColumnFailure> {
        let shape_err = ColumnFailure { flat: 0, error: DecodeError::Shape };
        if responses.len() != self.points.len() || keep.end > self.dim {
            return Err(shape_err);
        }
        let (r, c) = (responses[0].r, responses[0].c);
        if responses.iter().any(|m| (m.r, m.c) != (r, c)) {
            return Err(shape_err);
        }
        let mut planes: Vec<Mat> = keep.clone().map(|_| Mat::zeros(r, c)).collect();
        let mut first_flat: BTreeMap<usize, usize> = BTreeMap::new();
        let mut cache = InterpCache::default();
        let mut column = vec![0u32; responses.len()];
        for flat in 0..r * c {
            for (slot, m) in column.iter_mut().zip(responses) {
                *slot = m.d[flat];
            }
            let dec = self
                .decode_with(&column, &mut cache)
                .map_err(|error| ColumnFailure { flat, error })?;
            for (pi, deg) in keep.clone().enumerate() {
                planes[pi].d[flat] = dec.coefficients[deg];
            }
            for e in dec.errors {
                first_flat.entry(e).or_insert(flat);
            }
        }
        Ok(MatrixDecode { planes, bad: first_flat.into_iter().collect() })
    }
}

/// Result of [`RsCode::decode_matrices`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MatrixDecode {
    /// One matrix per kept degree, shaped like a single response.
    pub planes: Vec<Mat>,
    /// `(received index, first flattened position where it disagreed)`, ascending by index.
    pub bad: Vec<(usize, usize)>,
}

// ---------------------------------------------------------------------------------------------
// Task points
// ---------------------------------------------------------------------------------------------

/// Evaluation point of a task: distinct, nonzero, below `P`.
pub fn task_point(task: u32) -> u32 {
    assert!(task < P - 1);
    task + 1
}

// ---------------------------------------------------------------------------------------------
// Strip mode
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FountainError {
    /// `n_cols` is not a multiple of the strip count, or a dimension is zero.
    Shape,
    /// Fewer answers than `strips + 2 * e` (or fewer than `strips` verified honest answers).
    Stall { have: usize, need: usize },
    /// Post-commitment Freivalds convicted `bad` liars, leaving fewer than `strips` honest answers.
    StallAfterBlame { have: usize, need: usize, bad: Vec<Blame> },
    /// Post-commitment `SRPM3 Remark 2` 2-gamma evaluation check failed without localized blame.
    PostCommitCheckFailed,
    /// A generated blame certificate failed direct `verify_against_strip` verification.
    InvalidBlame,
    Decode(ColumnFailure),
}

/// A task that gave a wrong answer at some position.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Blame {
    pub task: u32,
    /// Index into the answers handed to the decoder.
    pub index: usize,
    /// Flattened position in the answer matrix where the task was first caught.
    pub flat: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StripDecode {
    /// `q W`, `R x N`.
    pub product: Mat,
    pub bad: Vec<Blame>,
}

/// Geometry of the output-column fountain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ColumnFountain {
    pub k: usize,
    pub n_cols: usize,
    pub strips: usize,
}

impl ColumnFountain {
    pub fn new(k: usize, n_cols: usize, strips: usize) -> Result<ColumnFountain, FountainError> {
        if k == 0 || strips == 0 || n_cols == 0 || n_cols % strips != 0 {
            return Err(FountainError::Shape);
        }
        Ok(ColumnFountain { k, n_cols, strips })
    }

    /// Columns per strip.
    pub fn width(&self) -> usize {
        self.n_cols / self.strips
    }

    /// Bytes of one coded strip (`u32` entries).
    pub fn strip_bytes(&self) -> usize {
        4 * self.k * self.width()
    }

    /// The coded strip `C_a = sum_s a^s W_s` for a task.
    pub fn strip_for(&self, w: &Mat, task: u32) -> Mat {
        self.strip_at_point(w, task_point(task))
    }

    /// What a worker computes: `q C_a`.
    pub fn respond(strip: &Mat, q: &Mat) -> Mat {
        matmul(q, strip)
    }

    /// Code for the given received tasks with error budget `e`.
    pub fn code(&self, tasks: &[u32], e: usize) -> Result<RsCode, FountainError> {
        let need = self.strips + 2 * e;
        if tasks.len() < need {
            return Err(FountainError::Stall { have: tasks.len(), need });
        }
        let points: Vec<u32> = tasks.iter().map(|&t| task_point(t)).collect();
        RsCode::new(&points, self.strips, e).map_err(|error| FountainError::Decode(ColumnFailure { flat: 0, error }))
    }

    /// Recover `q W` from answers `responses[i]` of `tasks[i]`, correcting up to `e` wrong ones.
    pub fn decode(
        &self,
        tasks: &[u32],
        responses: &[&Mat],
        e: usize,
    ) -> Result<StripDecode, FountainError> {
        if tasks.len() != responses.len() {
            return Err(FountainError::Shape);
        }
        let code = self.code(tasks, e)?;
        let dec = code.decode_matrices(responses, 0..self.strips).map_err(FountainError::Decode)?;
        let (r, width) = (responses[0].r, self.width());
        if responses[0].c != width {
            return Err(FountainError::Shape);
        }
        let mut product = Mat::zeros(r, self.n_cols);
        for (s, plane) in dec.planes.iter().enumerate() {
            for i in 0..r {
                product.row_mut(i)[s * width..(s + 1) * width].copy_from_slice(plane.row(i));
            }
        }
        let bad = dec
            .bad
            .into_iter()
            .map(|(index, flat)| Blame { task: tasks[index], index, flat })
            .collect();
        Ok(StripDecode { product, bad })
    }

    /// Evaluate the coded strip `C_gamma = sum_{s=0}^{B-1} gamma^s W_s` at an arbitrary field point `gamma`.
    pub fn strip_at_point(&self, w: &Mat, gamma: u32) -> Mat {
        assert_eq!((w.r, w.c), (self.k, self.n_cols));
        let width = self.width();
        let pows = powers(gamma, self.strips);
        let mut out = Mat::zeros(self.k, width);
        let mut terms: Vec<(u32, &[u32])> = Vec::with_capacity(self.strips);
        for i in 0..self.k {
            let row = w.row(i);
            terms.clear();
            for (&p, ws) in pows.iter().zip(row.chunks_exact(width)) {
                terms.push((p, ws));
            }
            lincomb(out.row_mut(i), &terms);
        }
        out
    }

    /// Fresh per-query full-width post-commit Fiat-Shamir `F_{M31}` Freivalds verification and
    /// beyond-Singleton erasure interpolation against the public weight matrix `w` (**ZERO** static
    /// probe bank!).
    ///
    /// * Strictly **AFTER** all worker `SignedResponse`s are collected and committed, derives fresh
    ///   row-combination probes `alpha^(p) <- (F_{M31}^*)^rows` (`min(rows, 4)` trials; full-rank
    ///   when `rows <= 4`, `4` independent uniform trials when `rows > 4`) and `4` distinct fresh
    ///   Lagrange evaluation points `gamma_0..gamma_3 <- F_{M31}^* \ {beta_i}` via `BLAKE3`.
    /// * Checks `<alpha^(p), Y_i[:, c]> == <(alpha^(p) * Q), C_{beta_i}[:, c]>` across the **FULL**
    ///   strip width `c in 0..width` for every worker `i`, plus 4-`gamma` full-width Lagrange
    ///   cross-strip consistency on the chosen `B` honest workers.
    /// * Soundness error: `0` when `rows <= 4` (full-rank invertible `alpha` matrix over `F_{M31}`),
    ///   and `<= (1 / (M31 - 1))^4 < 2^-123 < (4 / M31)^4 < 2^-116` when `rows > 4`, with **ZERO**
    ///   long-lived secret probe bank that could leak or admit a persistent error kernel.
    /// * Drops all `a` convicted liars, pinpoints each liar's exact corrupted `(row, col)` entry
    ///   (`SlashCert::verify_against_strip` verified), and interpolates directly from any `B`
    ///   remaining honest responses (`n_resp - a >= B`, `2x` beyond Singleton).
    pub fn decode_postcommit_fullwidth_freivalds(
        &self,
        query: &Mat,
        w: &Mat,
        context: &[u8; 32],
        post_commit_entropy: &[u8; 32],
        responses: &[SignedResponse],
    ) -> Result<StripDecode, FountainError> {
        let width = self.width();
        if query.r == 0 || query.c != self.k || (w.r, w.c) != (self.k, self.n_cols) {
            return Err(FountainError::Shape);
        }
        if responses.len() < self.strips {
            return Err(FountainError::Stall { have: responses.len(), need: self.strips });
        }
        let rows = query.r;
        let mut seen = BTreeSet::new();
        let mut points = Vec::with_capacity(responses.len());
        for r in responses {
            if r.rows as usize != rows
                || r.cols as usize != width
                || r.values.len() != rows * width
                || r.task >= P - 1
                || !seen.insert(r.task)
                || r.values.iter().any(|&v| v >= P)
            {
                return Err(FountainError::Shape);
            }
            points.push(task_point(r.task));
        }

        let (gammas, alphas) = post_commit_fullwidth_challenges(
            context,
            post_commit_entropy,
            query,
            responses,
            &points,
        );
        let trials = alphas.len();
        let alpha = Mat::from_vec(trials, rows, alphas.concat());

        // `u_strip = (alpha Q) W` (`trials x n_cols`): row `p`, columns `s * width..`, is
        // `alpha[p]^T Q W_s`.
        let u_strip = matmul(&matmul(&alpha, query), w);
        let mut exp_terms: Vec<(u32, &[u32])> = Vec::with_capacity(self.strips);

        let mut verified_pts = Vec::with_capacity(responses.len());
        let mut verified_slices: Vec<&[u32]> = Vec::with_capacity(responses.len());
        // `alpha Y_i` (`trials x width`) of each verified response.
        let mut verified_lhs: Vec<Mat> = Vec::with_capacity(responses.len());
        let mut bad_candidates: Vec<(u32, usize, usize)> = Vec::new();
        let mut rhs = vec![0u32; width];

        for (idx, (resp, &beta)) in responses.iter().zip(&points).enumerate() {
            let beta_pows = powers(beta, self.strips);
            // Zero-copy matmul directly on `resp.values` (avoids cloning every worker response).
            let lhs = matmul_slice(&alpha, rows, width, &resp.values);
            let mut failed_col = None;
            for p in 0..trials {
                exp_terms.clear();
                for (&c, us) in beta_pows.iter().zip(u_strip.row(p).chunks_exact(width)) {
                    exp_terms.push((c, us));
                }
                lincomb(&mut rhs, &exp_terms);
                if let Some(c) = lhs.row(p).iter().zip(&rhs).position(|(l, r)| l != r) {
                    failed_col = Some(c);
                    break;
                }
            }
            if let Some(col) = failed_col {
                bad_candidates.push((resp.task, idx, col));
            } else {
                verified_pts.push(beta);
                verified_slices.push(&resp.values);
                verified_lhs.push(lhs);
            }
        }

        if verified_slices.len() < self.strips {
            // Even when honest responders fall below `B`, pinpoint each liar's exact `(row, col)`
            // directly against the public weight `w` so `SlashCert::verify_against_strip` succeeds.
            let mut bad = Vec::with_capacity(bad_candidates.len());
            for (task, index, failed_col) in bad_candidates {
                let resp = &responses[index];
                let beta_pows = powers(task_point(task), self.strips);
                let mut w_col = vec![0u32; self.strips];
                let strip_col: Vec<u32> = (0..self.k)
                    .map(|i| {
                        for (s, v) in w_col.iter_mut().enumerate() {
                            *v = w.at(i, s * width + failed_col);
                        }
                        dot(&beta_pows, &w_col)
                    })
                    .collect();
                let mut exact_flat = None;
                for row in 0..rows {
                    let honest_val = dot(query.row(row), &strip_col);
                    let flat = row * width + failed_col;
                    if resp.values[flat] != honest_val {
                        exact_flat = Some(flat);
                        break;
                    }
                }
                if exact_flat.is_none() {
                    let honest = ColumnFountain::respond(&self.strip_for(w, task), query);
                    exact_flat = (0..rows * width).find(|&flat| resp.values[flat] != honest.d[flat]);
                }
                let flat = exact_flat.ok_or(FountainError::InvalidBlame)?;
                bad.push(Blame { task, index, flat });
            }
            return Err(FountainError::StallAfterBlame {
                have: verified_slices.len(),
                need: self.strips,
                bad,
            });
        }

        // Full-width post-commitment 4-`gamma` Lagrange cross-strip consistency check over the
        // chosen `B` verified responses across ALL `width` columns, using precomputed barycentric
        // weights (`O(B)` per gamma/blame point instead of `O(B^2)`).
        let chosen_pts = &verified_pts[..self.strips];
        let bary = Barycentric::new(chosen_pts);
        let mut lhs = vec![0u32; width];
        let mut lhs_terms: Vec<(u32, &[u32])> = Vec::with_capacity(self.strips);
        for &gamma in &gammas {
            let lambdas = bary.eval_weights(gamma);
            let gamma_pows = powers(gamma, self.strips);
            for p in 0..trials {
                lhs_terms.clear();
                for (&l, m) in lambdas.iter().zip(&verified_lhs) {
                    lhs_terms.push((l, m.row(p)));
                }
                lincomb(&mut lhs, &lhs_terms);
                exp_terms.clear();
                for (&c, us) in gamma_pows.iter().zip(u_strip.row(p).chunks_exact(width)) {
                    exp_terms.push((c, us));
                }
                lincomb(&mut rhs, &exp_terms);
                if lhs != rhs {
                    return Err(FountainError::PostCommitCheckFailed);
                }
            }
        }

        // Pinpoint the exact corrupted flattened entry `(row * width + col)` for every convicted
        // worker by interpolating the verified honest strip responses at `beta = task_point(task)`.
        let mut bad = Vec::with_capacity(bad_candidates.len());
        for (task, index, failed_col) in bad_candidates {
            let resp = &responses[index];
            let beta = task_point(task);
            let lambdas = bary.eval_weights(beta);
            let mut exact_flat = None;
            for row in 0..rows {
                let flat = row * width + failed_col;
                let mut honest_val = 0u32;
                for u in 0..self.strips {
                    honest_val = fadd(honest_val, fmul(lambdas[u], verified_slices[u][flat]));
                }
                if resp.values[flat] != honest_val {
                    exact_flat = Some(flat);
                    break;
                }
            }
            if exact_flat.is_none() {
                'scan: for row in 0..rows {
                    for col in 0..width {
                        let flat = row * width + col;
                        let mut honest_val = 0u32;
                        for u in 0..self.strips {
                            honest_val = fadd(honest_val, fmul(lambdas[u], verified_slices[u][flat]));
                        }
                        if resp.values[flat] != honest_val {
                            exact_flat = Some(flat);
                            break 'scan;
                        }
                    }
                }
            }
            let flat = exact_flat.ok_or(FountainError::InvalidBlame)?;
            bad.push(Blame { task, index, flat });
        }

        let product = Interp::decode_strip_slices(
            chosen_pts,
            &verified_slices[..self.strips],
            rows,
            width,
            self.n_cols,
        );
        Ok(StripDecode { product, bad })
    }

    /// Legacy low-RAM `SRPM3 Remark 2` post-commitment 2-`gamma` + 2-probe Freivalds verification
    /// against a precomputed client-private [`StripSparkHint`] (`W_s * bank`).
    ///
    /// Security note: because `StripSparkHint` compresses strip width into a fixed 4-column secret
    /// bank, soundness against a static bank-kernel error depends on keeping `StripSparkHint` secret.
    /// Production deployments MUST prefer [`ColumnFountain::decode_postcommit_fullwidth_freivalds`]
    /// (the default in [`crate::engine::SprayEngine`]), which uses fresh per-query full-width
    /// post-commit Fiat-Shamir challenges with zero long-lived probe bank.
    pub fn decode_postcommit_freivalds(
        &self,
        query: &Mat,
        spark: &StripSparkHint,
        context: &[u8; 32],
        post_commit_entropy: &[u8; 32],
        responses: &[SignedResponse],
    ) -> Result<StripDecode, FountainError> {
        let width = self.width();
        if query.c != self.k
            || spark.k != self.k
            || spark.strips != self.strips
            || spark.width != width
        {
            return Err(FountainError::Shape);
        }
        if responses.len() < self.strips {
            return Err(FountainError::Stall { have: responses.len(), need: self.strips });
        }
        let rows = query.r;
        let mut seen = BTreeSet::new();
        let mut points = Vec::with_capacity(responses.len());
        for r in responses {
            if r.rows as usize != rows
                || r.cols as usize != width
                || r.values.len() != rows * width
                || r.task >= P - 1
                || !seen.insert(r.task)
                || r.values.iter().any(|&v| v >= P)
            {
                return Err(FountainError::Shape);
            }
            points.push(task_point(r.task));
        }

        let (gammas, mix_seed) =
            post_commit_challenges(context, post_commit_entropy, &spark.probe_seed, responses, &points);
        let ([nu0, nu1], [u0, u1]) = spark.sample_two_probes(&mix_seed);

        // Precompute expected strip probe scalars `v[p][row * B + s] = <q_row, W_s * nu_p>`.
        let mut v0 = vec![0u32; rows * self.strips];
        let mut v1 = vec![0u32; rows * self.strips];
        for row in 0..rows {
            let q_row = query.row(row);
            for s in 0..self.strips {
                v0[row * self.strips + s] = dot(q_row, &u0[s]);
                v1[row * self.strips + s] = dot(q_row, &u1[s]);
            }
        }

        let mut verified_pts = Vec::with_capacity(responses.len());
        let mut verified_mats = Vec::with_capacity(responses.len());
        let mut bad_candidates: Vec<(u32, usize, usize)> = Vec::new();

        for (idx, (resp, &beta)) in responses.iter().zip(&points).enumerate() {
            let mat = resp.to_mat();
            let mut failed_row = None;
            for row in 0..rows {
                let y_row = mat.row(row);
                let lhs0 = dot(y_row, &nu0);
                let rhs0 = eval_poly(&v0[row * self.strips..(row + 1) * self.strips], beta);
                if lhs0 != rhs0 {
                    failed_row = Some(row);
                    break;
                }
                let lhs1 = dot(y_row, &nu1);
                let rhs1 = eval_poly(&v1[row * self.strips..(row + 1) * self.strips], beta);
                if lhs1 != rhs1 {
                    failed_row = Some(row);
                    break;
                }
            }
            if let Some(row) = failed_row {
                bad_candidates.push((resp.task, idx, row));
            } else {
                verified_pts.push(beta);
                verified_mats.push(mat);
            }
        }

        if verified_mats.len() < self.strips {
            let bad = bad_candidates
                .into_iter()
                .map(|(task, index, row)| Blame { task, index, flat: row * width })
                .collect();
            return Err(FountainError::StallAfterBlame {
                have: verified_mats.len(),
                need: self.strips,
                bad,
            });
        }

        // `SRPM3 Remark 2` post-commitment 2-gamma check over the chosen `B` interpolation responses.
        let chosen_pts = &verified_pts[..self.strips];
        for (probe_idx, &gamma) in gammas.iter().enumerate() {
            let (nu, v_exp) = if probe_idx == 0 { (&nu0, &v0) } else { (&nu1, &v1) };
            let lambdas = lagrange_eval_weights(chosen_pts, gamma);
            for row in 0..rows {
                let mut interp_gamma = 0u32;
                for u in 0..self.strips {
                    let y_nu = dot(verified_mats[u].row(row), nu);
                    interp_gamma = fadd(interp_gamma, fmul(lambdas[u], y_nu));
                }
                let want_gamma = eval_poly(&v_exp[row * self.strips..(row + 1) * self.strips], gamma);
                if interp_gamma != want_gamma {
                    return Err(FountainError::PostCommitCheckFailed);
                }
            }
        }

        // Pinpoint the exact corrupted flattened entry `(row * width + col)` for every convicted
        // worker by interpolating the verified honest strip response at `beta = task_point(task)`.
        let mut bad = Vec::with_capacity(bad_candidates.len());
        for (task, index, failed_row) in bad_candidates {
            let resp = &responses[index];
            let beta = task_point(task);
            let lambdas = lagrange_eval_weights(chosen_pts, beta);
            let mut exact_flat = None;
            for col in 0..width {
                let mut honest_val = 0u32;
                for u in 0..self.strips {
                    honest_val = fadd(honest_val, fmul(lambdas[u], verified_mats[u].at(failed_row, col)));
                }
                let flat = failed_row * width + col;
                if resp.values[flat] != honest_val {
                    exact_flat = Some(flat);
                    break;
                }
            }
            if exact_flat.is_none() {
                'scan: for row in 0..rows {
                    for col in 0..width {
                        let mut honest_val = 0u32;
                        for u in 0..self.strips {
                            honest_val = fadd(honest_val, fmul(lambdas[u], verified_mats[u].at(row, col)));
                        }
                        let flat = row * width + col;
                        if resp.values[flat] != honest_val {
                            exact_flat = Some(flat);
                            break 'scan;
                        }
                    }
                }
            }
            let flat = exact_flat.ok_or(FountainError::InvalidBlame)?;
            bad.push(Blame { task, index, flat });
        }

        let refs: Vec<&Mat> = verified_mats[..self.strips].iter().collect();
        let product = Interp::decode_strips(chosen_pts, &refs, self.n_cols);
        Ok(StripDecode { product, bad })
    }
}

/// Number of independent fresh post-commit `F_{M31}` Freivalds challenge rounds (`(4 / M31)^4 < 2^-116`,
/// and exact `<= (1 / (M31 - 1))^4 < 2^-123` for uniform full-width row probes).
pub const FRESH_FREIVALDS_ROUNDS: usize = 4;

/// Number of client-private right-probe columns per strip in the legacy low-RAM [`StripSparkHint`].
pub const STRIP_PROBE_BANK: usize = 4;

/// Legacy client-private precomputed strip probe images `W_s * bank` (`~2.6 MB` for `5120 x 4096, B = 32`),
/// retained only for explicit opt-in low-RAM verification when `W` is not kept at runtime.
///
/// Production code defaults to [`ColumnFountain::decode_postcommit_fullwidth_freivalds`], which
/// derives fresh full-width Fiat-Shamir challenges per query with zero long-lived secret bank.
#[derive(Clone, Debug)]
pub struct StripSparkHint {
    pub k: usize,
    pub strips: usize,
    pub width: usize,
    probe_seed: [u8; 32],
    bank: Mat,
    w_bank: Vec<Mat>,
}

impl Drop for StripSparkHint {
    fn drop(&mut self) {
        self.probe_seed.zeroize();
    }
}

impl StripSparkHint {
    pub fn new(w: &Mat, fountain: &ColumnFountain, probe_seed: &[u8; 32]) -> StripSparkHint {
        assert_eq!((w.r, w.c), (fountain.k, fountain.n_cols));
        let width = fountain.width();
        let bank_m = if width <= 1 { 1 } else { STRIP_PROBE_BANK };
        let mut h = blake3::Hasher::new();
        h.update(b"dragons-breath/strip-spark-bank/v1");
        h.update(probe_seed);
        h.update(&(fountain.k as u64).to_le_bytes());
        h.update(&(fountain.n_cols as u64).to_le_bytes());
        h.update(&(fountain.strips as u64).to_le_bytes());
        let mut xof = h.finalize_xof();

        let mut draw_m31_nonzero = || -> u32 {
            loop {
                let mut b = [0u8; 4];
                xof.fill(&mut b);
                let v = u32::from_le_bytes(b) & P;
                if v > 0 && v < P {
                    return v;
                }
            }
        };

        let mut bank = Mat::zeros(width, bank_m);
        if width == 1 {
            bank.d[0] = draw_m31_nonzero();
        } else {
            loop {
                for v in bank.d.iter_mut() {
                    *v = draw_m31_nonzero();
                }
                // Ensure the first two bank columns are linearly independent over M31.
                let mut indep = false;
                let r0 = bank.at(0, 0);
                let r1 = bank.at(0, 1);
                let ratio = fmul(r1, finv(r0));
                for r in 1..width {
                    if fmul(bank.at(r, 0), ratio) != bank.at(r, 1) {
                        indep = true;
                        break;
                    }
                }
                if indep {
                    break;
                }
            }
        }

        let mut w_bank = Vec::with_capacity(fountain.strips);
        for s in 0..fountain.strips {
            let ws = w.cols(s * width, (s + 1) * width);
            w_bank.push(matmul(&ws, &bank));
        }
        StripSparkHint {
            k: fountain.k,
            strips: fountain.strips,
            width,
            probe_seed: *probe_seed,
            bank,
            w_bank,
        }
    }

    pub fn bytes(&self) -> usize {
        32 + 4 * self.bank.d.len() + self.w_bank.iter().map(|m| 4 * m.d.len()).sum::<usize>()
    }

    /// Derive two independent post-commitment right-probes `nu_0, nu_1 in F_{M31}^width` and their
    /// per-strip weight images `u_p[s] = W_s * nu_p in F_{M31}^k`.
    fn sample_two_probes(&self, mix_seed: &[u8; 32]) -> ([Vec<u32>; 2], [Vec<Vec<u32>>; 2]) {
        if self.width == 1 {
            let c0 = self.bank.d[0];
            let nu0 = vec![c0];
            let nu1 = vec![c0];
            let u0: Vec<Vec<u32>> = self.w_bank.iter().map(|m| m.d.clone()).collect();
            let u1 = u0.clone();
            return ([nu0, nu1], [u0, u1]);
        }
        let mut h = blake3::Hasher::new();
        h.update(b"dragons-breath/strip-spark-mix/v1");
        h.update(&self.probe_seed);
        h.update(mix_seed);
        let mut xof = h.finalize_xof();
        let mut draw_nz = || -> u32 {
            loop {
                let mut b = [0u8; 4];
                xof.fill(&mut b);
                let v = u32::from_le_bytes(b) & P;
                if v > 0 && v < P {
                    return v;
                }
            }
        };

        let m = self.bank.c;
        // Full-rank 2 x m combination: row 0 = (a0, 0, c0_2, ...), row 1 = (0, a1, c1_2, ...) with a0, a1 != 0.
        let mut coef0 = vec![0u32; m];
        let mut coef1 = vec![0u32; m];
        coef0[0] = draw_nz();
        coef1[1] = draw_nz();
        for j in 2..m {
            coef0[j] = draw_nz();
            coef1[j] = draw_nz();
        }

        let nu0: Vec<u32> = (0..self.width).map(|r| dot(self.bank.row(r), &coef0)).collect();
        let nu1: Vec<u32> = (0..self.width).map(|r| dot(self.bank.row(r), &coef1)).collect();
        let u0: Vec<Vec<u32>> = self
            .w_bank
            .iter()
            .map(|wb| (0..self.k).map(|r| dot(wb.row(r), &coef0)).collect())
            .collect();
        let u1: Vec<Vec<u32>> = self
            .w_bank
            .iter()
            .map(|wb| (0..self.k).map(|r| dot(wb.row(r), &coef1)).collect())
            .collect();
        ([nu0, nu1], [u0, u1])
    }
}

/// `BLAKE3` Fiat-Shamir post-commitment challenge derivation over ALL committed worker responses
/// plus cluster context and post-collection secret entropy.
pub fn post_commit_challenges(
    context: &[u8; 32],
    post_commit_entropy: &[u8; 32],
    secret_salt: &[u8; 32],
    responses: &[SignedResponse],
    forbidden_points: &[u32],
) -> ([u32; 2], [u8; 32]) {
    let mut h = blake3::Hasher::new();
    h.update(b"dragons-breath/srpm3-remark2/postcommit/v1");
    h.update(context);
    h.update(post_commit_entropy);
    h.update(secret_salt);
    h.update(&(responses.len() as u64).to_le_bytes());
    for r in responses {
        h.update(&r.task.to_le_bytes());
        h.update(&r.strip_digest);
        h.update(&r.rows.to_le_bytes());
        h.update(&r.cols.to_le_bytes());
        h.update(&r.signature);
        le_blocks(&r.values, |b| {
            h.update(b);
        });
    }
    let mut xof = h.finalize_xof();
    let mut mix_seed = [0u8; 32];
    xof.fill(&mut mix_seed);

    let mut draw_gamma = |avoid_extra: Option<u32>| -> u32 {
        loop {
            let mut b = [0u8; 4];
            xof.fill(&mut b);
            let g = u32::from_le_bytes(b) & P;
            if g > 0
                && g < P
                && !forbidden_points.contains(&g)
                && avoid_extra != Some(g)
            {
                return g;
            }
        }
    };
    let g1 = draw_gamma(None);
    let g2 = draw_gamma(Some(g1));
    ([g1, g2], mix_seed)
}

/// `BLAKE3` Fiat-Shamir post-commitment challenge derivation for full-width fresh Freivalds
/// verification (`4` distinct Lagrange check points `gammas` outside `forbidden_points` and
/// `min(query.r, FRESH_FREIVALDS_ROUNDS)` fresh nonzero row-probe vectors in `(F_{M31}^*)^rows`,
/// full-rank when `query.r <= FRESH_FREIVALDS_ROUNDS`).
pub fn post_commit_fullwidth_challenges(
    context: &[u8; 32],
    post_commit_entropy: &[u8; 32],
    query: &Mat,
    responses: &[SignedResponse],
    forbidden_points: &[u32],
) -> ([u32; FRESH_FREIVALDS_ROUNDS], Vec<Vec<u32>>) {
    let mut h = blake3::Hasher::new();
    h.update(b"dragons-breath/postcommit-fullwidth-freivalds/v1");
    h.update(context);
    h.update(post_commit_entropy);
    h.update(&(query.r as u64).to_le_bytes());
    h.update(&(query.c as u64).to_le_bytes());
    le_blocks(&query.d, |b| {
        h.update(b);
    });
    h.update(&(responses.len() as u64).to_le_bytes());
    for r in responses {
        h.update(&r.task.to_le_bytes());
        h.update(&r.strip_digest);
        h.update(&r.rows.to_le_bytes());
        h.update(&r.cols.to_le_bytes());
        h.update(&r.signature);
        le_blocks(&r.values, |b| {
            h.update(b);
        });
    }
    let mut xof = h.finalize_xof();

    let mut draw_nz = || -> u32 {
        loop {
            let mut b = [0u8; 4];
            xof.fill(&mut b);
            let v = u32::from_le_bytes(b) & P;
            if v > 0 && v < P {
                return v;
            }
        }
    };

    let mut gammas = [0u32; FRESH_FREIVALDS_ROUNDS];
    for i in 0..FRESH_FREIVALDS_ROUNDS {
        loop {
            let g = draw_nz();
            if !forbidden_points.contains(&g) && !gammas[..i].contains(&g) {
                gammas[i] = g;
                break;
            }
        }
    }

    let rows = query.r;
    let trials = rows.min(FRESH_FREIVALDS_ROUNDS);
    let alphas = if rows == 0 {
        Vec::new()
    } else if rows <= FRESH_FREIVALDS_ROUNDS {
        loop {
            let mat: Vec<Vec<u32>> = (0..trials)
                .map(|_| (0..rows).map(|_| draw_nz()).collect())
                .collect();
            if rank(mat.clone()) == rows {
                break mat;
            }
        }
    } else {
        (0..FRESH_FREIVALDS_ROUNDS)
            .map(|_| (0..rows).map(|_| draw_nz()).collect())
            .collect()
    };

    (gammas, alphas)
}

// ---------------------------------------------------------------------------------------------
// Signed answers and the slash certificate
// ---------------------------------------------------------------------------------------------

/// Maximum flat `M31` strip length for inline `DRGCFLT1/M31/PAYLOAD/v1` (`DROPLET_FREIVALDS`)
/// post-commit Freivalds commitments (`136` elements = `544 B`, fitting the `600 B` single-tx
/// on-chain computational fault witness cap).
pub const MAX_DROPLET_FREIVALDS_STRIP_LEN: usize = 136;

/// Canonical `BLAKE3` commitment to a coded strip matrix, bound into every [`SignedResponse`].
pub fn strip_digest(strip: &Mat) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"dragons-breath/column-fountain/strip/v1");
    h.update(&(strip.r as u64).to_le_bytes());
    h.update(&(strip.c as u64).to_le_bytes());
    le_blocks(&strip.d, |b| {
        h.update(b);
    });
    *h.finalize().as_bytes()
}

/// Derive the canonical `DRGSLSH1` `session_id` for a [`SignedResponse`], binding the
/// worker-derived `query_context`, `strip_digest`, and worker-generated monotonic `worker_nonce`
/// so no client can ever induce a `(kind, epoch, session_id, task, operator)` slot collision.
pub fn droplet_response_session_id(
    context: &[u8; 32],
    strip_digest: &[u8; 32],
    worker_nonce: &[u8; 32],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"dragons-breath/column-fountain/session/v1");
    h.update(context);
    h.update(strip_digest);
    h.update(worker_nonce);
    *h.finalize().as_bytes()
}

/// Domain-separated `session_id` for a worker's [`SignedFreivaldsCommitment`]
/// (`DRGCFLT1/M31/PAYLOAD/v1`), ensuring it never collides in `FraudStatement` slot space with
/// the parent [`SignedResponse`]'s `response/v3` statement.
pub fn droplet_freivalds_session_id(
    context: &[u8; 32],
    strip_digest: &[u8; 32],
    worker_nonce: &[u8; 32],
) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"dragons-breath/column-fountain/freivalds-session/v1");
    h.update(context);
    h.update(strip_digest);
    h.update(worker_nonce);
    *h.finalize().as_bytes()
}

/// Deterministic nonzero `M31` Fiat-Shamir challenge scalar `gamma_i in 1..M31` derived from
/// `commitment_header`, byte-identical to `dreggference-wire::ed448_slash::droplet_freivalds_gamma_at`.
#[inline]
pub fn droplet_freivalds_gamma_at(commitment_header: &[u8; 32], idx: u32) -> u32 {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGCFLT1/M31/GAMMA/v1");
    h.update(commitment_header);
    h.update(&(idx / 4).to_le_bytes());
    let digest = *h.finalize().as_bytes();
    let lane = ((idx % 4) as usize) * 8;
    let word = u64::from_le_bytes(digest[lane..lane + 8].try_into().unwrap());
    1 + (word % u64::from(P - 1)) as u32
}

fn freivalds_commitment_header(
    session_id: &[u8; 32],
    task: u32,
    session_context: &[u8; 32],
    values: &[u32],
) -> [u8; 32] {
    let len_le = (values.len() as u32).to_le_bytes();
    let mut hs = blake3::Hasher::new();
    hs.update(b"DRGCFLT1/M31/STRIP_VALUES/v1");
    hs.update(&len_le);
    le_blocks(values, |b| {
        hs.update(b);
    });
    let strip_values_digest = *hs.finalize().as_bytes();

    let mut hc = blake3::Hasher::new();
    hc.update(b"DRGCFLT1/M31/COMMIT_HDR/v1");
    hc.update(session_id);
    hc.update(&(task as u64).to_le_bytes());
    hc.update(session_context);
    hc.update(&strip_values_digest);
    *hc.finalize().as_bytes()
}

fn freivalds_honest_eval(commitment_header: &[u8; 32], values: &[u32]) -> u32 {
    let mut acc = 0u32;
    for (i, &v) in values.iter().enumerate() {
        let g = droplet_freivalds_gamma_at(commitment_header, i as u32);
        acc = fadd(acc, fmul(g, v));
    }
    acc
}

fn freivalds_payload_digest(
    commitment_header: &[u8; 32],
    spark_hint_eval: u32,
    strip_len: usize,
) -> [u8; 32] {
    let mut hp = blake3::Hasher::new();
    hp.update(b"DRGCFLT1/M31/PAYLOAD/v1");
    hp.update(commitment_header);
    hp.update(&spark_hint_eval.to_le_bytes());
    hp.update(&(strip_len as u32).to_le_bytes());
    *hp.finalize().as_bytes()
}

/// Worker-signed `DRGCFLT1/M31/PAYLOAD/v1` (`DROPLET_FREIVALDS`) post-commit Fiat-Shamir
/// inner-product commitment over a compact (`<= 136` `M31` words) strip answer.
///
/// The worker commits to `values` inside `commitment_header`, derives Fiat-Shamir `gamma` from
/// `commitment_header`, and signs `<gamma, values> mod M31` as `spark_hint_eval`. Any honest
/// worker satisfies `<gamma, values> == spark_hint_eval` identically (zero framing risk); a lying
/// worker whose `spark_hint_eval != <gamma, values>` can be convicted directly on-chain via
/// `OPEN_ED448_FRAUD_SLASH` (`comp_fault::DROPLET_FREIVALDS`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedFreivaldsCommitment {
    pub session_id: [u8; 32],
    pub spark_hint_eval: u32,
    pub signature: [u8; SIGNATURE_LEN],
}

impl SignedFreivaldsCommitment {
    /// Sign a `DRGCFLT1/M31/PAYLOAD/v1` commitment for `values` if `1 <= values.len() <= 136`
    /// and all values are canonical `< M31`. Pass `claimed_eval = None` for honest signing;
    /// adversarial tests may pass `Some(corrupt_eval)` to inject a Freivalds hint lie.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_strip(
        task: u32,
        context: [u8; 32],
        strip_digest: [u8; 32],
        worker_nonce: [u8; 32],
        values: &[u32],
        epoch: u64,
        pq_root: [u8; 32],
        claimed_eval: Option<u32>,
        key: &Ed448SigningKey,
    ) -> Option<Self> {
        if values.is_empty()
            || values.len() > MAX_DROPLET_FREIVALDS_STRIP_LEN
            || values.iter().any(|&v| v >= P)
        {
            return None;
        }
        let session_id = droplet_freivalds_session_id(&context, &strip_digest, &worker_nonce);
        let header = freivalds_commitment_header(&session_id, task, &context, values);
        let honest = freivalds_honest_eval(&header, values);
        let spark_hint_eval = claimed_eval.unwrap_or(honest);
        if spark_hint_eval >= P {
            return None;
        }
        let payload_digest = freivalds_payload_digest(&header, spark_hint_eval, values.len());
        let stmt = FraudStatement {
            kind: FraudKind::CorruptDropletStrip,
            epoch,
            session_id,
            round_or_step: task as u64,
            accused_operator: OperatorId::derive(&key.verifying_key(), &pq_root),
            payload_digest,
        };
        let signature = stmt.sign(key).to_bytes();
        Some(Self {
            session_id,
            spark_hint_eval,
            signature,
        })
    }

    /// Reconstruct the canonical `DRGSLSH1` [`FraudStatement`] signed by this commitment.
    pub fn fraud_statement(
        &self,
        task: u32,
        context: &[u8; 32],
        values: &[u32],
        epoch: u64,
        accused_pk: &Ed448VerifyingKey,
        pq_root: [u8; 32],
    ) -> FraudStatement {
        let header = freivalds_commitment_header(&self.session_id, task, context, values);
        let payload_digest = freivalds_payload_digest(&header, self.spark_hint_eval, values.len());
        FraudStatement {
            kind: FraudKind::CorruptDropletStrip,
            epoch,
            session_id: self.session_id,
            round_or_step: task as u64,
            accused_operator: OperatorId::derive(accused_pk, &pq_root),
            payload_digest,
        }
    }

    /// Recompute `<gamma, values> mod M31` from `commitment_header` and return whether it equals
    /// `self.spark_hint_eval`.
    pub fn hint_matches(&self, task: u32, context: &[u8; 32], values: &[u32]) -> bool {
        if values.is_empty()
            || values.len() > MAX_DROPLET_FREIVALDS_STRIP_LEN
            || self.spark_hint_eval >= P
            || values.iter().any(|&v| v >= P)
        {
            return false;
        }
        let header = freivalds_commitment_header(&self.session_id, task, context, values);
        freivalds_honest_eval(&header, values) == self.spark_hint_eval
    }
}

/// An answer matrix signed by the worker that produced it with strict RFC 8032 Ed448 under
/// context `DRGSLSH1`. The canonical [`FraudStatement`] binds `(FraudKind::CorruptDropletStrip,
/// epoch, session_id, task, OperatorId::derive(&signer_pk, &pq_root), payload_digest)`, where
/// `session_id = droplet_response_session_id(&context, &strip_digest, &worker_nonce)` and
/// `payload_digest` covers the task, worker-derived query context, [`strip_digest`], shape, and M31
/// values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedResponse {
    pub task: u32,
    pub context: [u8; 32],
    pub strip_digest: [u8; 32],
    pub rows: u32,
    pub cols: u32,
    pub values: Vec<u32>,
    pub signature: [u8; SIGNATURE_LEN],
    pub signer_pk: Ed448VerifyingKey,
    pub epoch: u64,
    pub session_id: [u8; 32],
    pub pq_root: [u8; 32],
    pub worker_nonce: [u8; 32],
    pub freivalds: Option<SignedFreivaldsCommitment>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertError {
    Shape,
    Context,
    StripDigest,
    UnknownWorker,
    Signature,
    /// The accused task is not among the answers.
    NoSuchTask,
    Decode(DecodeError),
    /// Decoding succeeded but did not find the accused task wrong at the stated column.
    NotBlamed,
}

impl SignedResponse {
    /// Sign a strip answer under canonical `DRGSLSH1` context with default `(epoch = 0,
    /// worker_nonce = [0u8; 32], pq_root = [0u8; 32])`.
    pub fn sign(
        task: u32,
        context: [u8; 32],
        strip_digest: [u8; 32],
        response: &Mat,
        key: &Ed448SigningKey,
    ) -> SignedResponse {
        Self::sign_for_epoch(task, context, strip_digest, response, 0, [0u8; 32], [0u8; 32], key)
    }

    /// Sign a strip answer binding explicit `(epoch, worker_nonce, pq_root)` into the canonical
    /// `DRGSLSH1` [`FraudStatement`] (`FraudKind::CorruptDropletStrip`), deriving
    /// `session_id = droplet_response_session_id(&context, &strip_digest, &worker_nonce)` and
    /// attaching a compact `DRGCFLT1/M31/PAYLOAD/v1` [`SignedFreivaldsCommitment`] whenever
    /// `response.d.len() <= MAX_DROPLET_FREIVALDS_STRIP_LEN`.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_for_epoch(
        task: u32,
        context: [u8; 32],
        strip_digest: [u8; 32],
        response: &Mat,
        epoch: u64,
        worker_nonce: [u8; 32],
        pq_root: [u8; 32],
        key: &Ed448SigningKey,
    ) -> SignedResponse {
        Self::sign_for_epoch_with_freivalds_override(
            task,
            context,
            strip_digest,
            response,
            epoch,
            worker_nonce,
            pq_root,
            None,
            key,
        )
    }

    /// Like [`Self::sign_for_epoch`], allowing fault-injection harnesses to override the signed
    /// `spark_hint_eval` inside [`Self::freivalds`]. Honest workers MUST pass `None`.
    #[allow(clippy::too_many_arguments)]
    pub fn sign_for_epoch_with_freivalds_override(
        task: u32,
        context: [u8; 32],
        strip_digest: [u8; 32],
        response: &Mat,
        epoch: u64,
        worker_nonce: [u8; 32],
        pq_root: [u8; 32],
        freivalds_eval_override: Option<u32>,
        key: &Ed448SigningKey,
    ) -> SignedResponse {
        let signer_pk = key.verifying_key();
        let session_id = droplet_response_session_id(&context, &strip_digest, &worker_nonce);
        let freivalds = SignedFreivaldsCommitment::sign_strip(
            task,
            context,
            strip_digest,
            worker_nonce,
            &response.d,
            epoch,
            pq_root,
            freivalds_eval_override,
            key,
        );
        let mut out = SignedResponse {
            task,
            context,
            strip_digest,
            rows: response.r as u32,
            cols: response.c as u32,
            values: response.d.clone(),
            signature: [0u8; SIGNATURE_LEN],
            signer_pk,
            epoch,
            session_id,
            pq_root,
            worker_nonce,
            freivalds,
        };
        let stmt = out.fraud_statement(epoch, session_id, &signer_pk, pq_root);
        out.signature = stmt.sign(key).to_bytes();
        out
    }

    /// Domain-separated `BLAKE3` digest of the signed response payload.
    pub fn payload_digest(&self) -> [u8; 32] {
        let mut h = blake3::Hasher::new();
        h.update(b"dragons-breath/column-fountain/response/v3");
        h.update(&self.task.to_le_bytes());
        h.update(&self.context);
        h.update(&self.strip_digest);
        h.update(&self.rows.to_le_bytes());
        h.update(&self.cols.to_le_bytes());
        le_blocks(&self.values, |b| {
            h.update(b);
        });
        *h.finalize().as_bytes()
    }

    /// Build the canonical `DRGSLSH1` [`FraudStatement`] (`FraudKind::CorruptDropletStrip`) for
    /// this response.
    pub fn fraud_statement(
        &self,
        epoch: u64,
        session_id: [u8; 32],
        accused_pk: &Ed448VerifyingKey,
        pq_root: [u8; 32],
    ) -> FraudStatement {
        FraudStatement {
            kind: FraudKind::CorruptDropletStrip,
            epoch,
            session_id,
            round_or_step: self.task as u64,
            accused_operator: OperatorId::derive(accused_pk, &pq_root),
            payload_digest: self.payload_digest(),
        }
    }

    /// Strictly verify the Ed448 `DRGSLSH1` signature(s) and worker-nonce session binding against `key`.
    pub fn verify(&self, key: &Ed448VerifyingKey) -> Result<(), CertError> {
        if self.signer_pk != *key {
            return Err(CertError::Signature);
        }
        let expected_sid =
            droplet_response_session_id(&self.context, &self.strip_digest, &self.worker_nonce);
        if self.session_id != expected_sid {
            return Err(CertError::Context);
        }
        let sig = Ed448Signature::from_bytes(self.signature);
        let stmt = self.fraud_statement(self.epoch, self.session_id, key, self.pq_root);
        verify_signed_statement(key, &stmt, &sig).map_err(|_| CertError::Signature)?;
        if let Some(fc) = &self.freivalds {
            let expected_fsid = droplet_freivalds_session_id(
                &self.context,
                &self.strip_digest,
                &self.worker_nonce,
            );
            if fc.session_id != expected_fsid || fc.spark_hint_eval >= P {
                return Err(CertError::Context);
            }
            let fstmt = fc.fraud_statement(
                self.task,
                &self.context,
                &self.values,
                self.epoch,
                key,
                self.pq_root,
            );
            let fsig = Ed448Signature::from_bytes(fc.signature);
            verify_signed_statement(key, &fstmt, &fsig).map_err(|_| CertError::Signature)?;
        }
        Ok(())
    }

    /// Returns `true` if no Freivalds commitment is attached OR if the attached commitment's
    /// `spark_hint_eval` equals `<gamma, self.values> mod M31`.
    pub fn freivalds_hint_matches(&self) -> bool {
        match &self.freivalds {
            None => true,
            Some(fc) => fc.hint_matches(self.task, &self.context, &self.values),
        }
    }

    /// Export a compact (`<= 600 B`) self-verifying `DRGCFLT1` (`variant = 1`, `DROPLET_FREIVALDS`)
    /// on-chain computational fault witness when this response carries a validly-signed
    /// [`SignedFreivaldsCommitment`] whose `spark_hint_eval != <gamma, values> mod M31`.
    pub fn to_onchain_freivalds_fault_witness(
        &self,
    ) -> Result<(FraudStatement, Ed448Signature, Vec<u8>), CertError> {
        let Some(fc) = &self.freivalds else {
            return Err(CertError::NotBlamed);
        };
        if self.values.is_empty()
            || self.values.len() > MAX_DROPLET_FREIVALDS_STRIP_LEN
            || self.values.iter().any(|&v| v >= P)
            || fc.spark_hint_eval >= P
        {
            return Err(CertError::Shape);
        }
        self.verify(&self.signer_pk)?;
        if fc.hint_matches(self.task, &self.context, &self.values) {
            return Err(CertError::NotBlamed);
        }
        let stmt = fc.fraud_statement(
            self.task,
            &self.context,
            &self.values,
            self.epoch,
            &self.signer_pk,
            self.pq_root,
        );
        let sig = Ed448Signature::from_bytes(fc.signature);
        let mut witness = Vec::with_capacity(9 + 40 + 4 * self.values.len());
        witness.extend_from_slice(b"DRGCFLT1");
        witness.push(1u8); // comp_fault::DROPLET_FREIVALDS
        witness.extend_from_slice(&self.context);
        witness.extend_from_slice(&fc.spark_hint_eval.to_le_bytes());
        witness.extend_from_slice(&(self.values.len() as u32).to_le_bytes());
        le_blocks(&self.values, |b| witness.extend_from_slice(b));
        Ok((stmt, sig, witness))
    }

    pub fn to_mat(&self) -> Mat {
        Mat::from_vec(self.rows as usize, self.cols as usize, self.values.clone())
    }

    /// Wire size in bytes.
    pub fn bytes(&self) -> usize {
        4 + 32
            + 32
            + 4
            + 4
            + 4 * self.values.len()
            + SIGNATURE_LEN
            + PUBLIC_KEY_LEN
            + 8
            + 32
            + 32
            + 32
            + 1
            + if self.freivalds.is_some() {
                32 + 4 + SIGNATURE_LEN
            } else {
                0
            }
    }
}

/// Digest of a query matrix and an id, suitable as a [`SignedResponse`] context.
pub fn query_context(id: u64, query: &Mat) -> [u8; 32] {
    let mut h = Shake256::default();
    h.update(b"dragons-breath/column-fountain/context/v1");
    h.update(&id.to_le_bytes());
    h.update(&(query.r as u64).to_le_bytes());
    h.update(&(query.c as u64).to_le_bytes());
    le_blocks(&query.d, |b| {
        h.update(b);
    });
    let mut out = [0u8; 32];
    h.finalize_xof().read(&mut out);
    out
}

/// Evidence that one task answered wrongly at one flattened position of its answer.
///
/// The certificate carries the complete signed answers. Anyone holding the workers' public keys
/// can re-run bounded-distance decoding at `column` and check that the accused task is among the
/// positions that disagree with the unique nearest codeword within `max_errors` of the received
/// word. That is a statement about the answers alone: it needs neither the query nor the weight.
///
/// Boundary. The certificate is confidential to the client and auditors: the answers are
/// `q C_a` for the client's masked query, so releasing them publicly would release material the
/// row layer's mask is meant to protect. It is the input from which a single-column claim for the
/// on-chain `PTJ1` fraud court is built; the court recomputes that one column from the public
/// weight. The guarantee is conditional on the error budget: if more than `max_errors` workers
/// answer wrongly and collude, the decoder can land on a different codeword and blame workers that
/// were honest (see `over_radius_miscorrection_blames_honest_workers` in the tests). Accusation by
/// certificate alone is therefore sound only up to that many poisoners; the court's recomputation
/// is what removes the assumption.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlashCert {
    /// Number of strips (code dimension).
    pub strips: u32,
    pub max_errors: u32,
    pub context: [u8; 32],
    /// Flattened position in each answer.
    pub column: u64,
    pub accused_task: u32,
    pub responses: Vec<SignedResponse>,
}

impl SlashCert {
    /// Build a certificate for `accused_task` at `column` from signed answers.
    pub fn new(
        strips: usize,
        max_errors: usize,
        context: [u8; 32],
        column: usize,
        accused_task: u32,
        responses: Vec<SignedResponse>,
    ) -> SlashCert {
        SlashCert {
            strips: strips as u32,
            max_errors: max_errors as u32,
            context,
            column: column as u64,
            accused_task,
            responses,
        }
    }

    pub fn verify(&self, workers: &BTreeMap<u32, Ed448VerifyingKey>) -> Result<(), CertError> {
        let (b, e) = (self.strips as usize, self.max_errors as usize);
        if self.responses.len() < b + 2 * e || self.responses.is_empty() {
            return Err(CertError::Shape);
        }
        let (rows, cols) = (self.responses[0].rows, self.responses[0].cols);
        if self.column >= rows as u64 * cols as u64 {
            return Err(CertError::Shape);
        }
        let mut tasks = BTreeSet::new();
        for r in &self.responses {
            if r.context != self.context
                || (r.rows, r.cols) != (rows, cols)
                || r.values.len() != (rows as usize) * (cols as usize)
                || r.task >= P - 1
                || !tasks.insert(r.task)
                || r.values.iter().any(|&v| v >= P)
            {
                return Err(CertError::Context);
            }
            r.verify(workers.get(&r.task).ok_or(CertError::UnknownWorker)?)?;
        }
        let accused = self
            .responses
            .iter()
            .position(|r| r.task == self.accused_task)
            .ok_or(CertError::NoSuchTask)?;
        let points: Vec<u32> = self.responses.iter().map(|r| task_point(r.task)).collect();
        let code = RsCode::new(&points, b, e).map_err(CertError::Decode)?;
        let values: Vec<u32> = self.responses.iter().map(|r| r.values[self.column as usize]).collect();
        let dec = code.decode(&values).map_err(CertError::Decode)?;
        if dec.errors.contains(&accused) { Ok(()) } else { Err(CertError::NotBlamed) }
    }

    /// Direct public-strip blame verification (`Y_accused[column] != (query * C_accused)[column]`),
    /// recomputing `query_context(id, query)` and `strip_digest(strip)` directly from the supplied
    /// inputs so no honest worker can ever be framed with a substituted query, strip, or column.
    pub fn verify_against_strip(
        &self,
        id: u64,
        query: &Mat,
        strip: &Mat,
        workers: &BTreeMap<u32, Ed448VerifyingKey>,
    ) -> Result<(), CertError> {
        let expected_ctx = query_context(id, query);
        if self.context != expected_ctx {
            return Err(CertError::Context);
        }
        let resp = self
            .responses
            .iter()
            .find(|r| r.task == self.accused_task)
            .ok_or(CertError::NoSuchTask)?;
        if resp.context != expected_ctx {
            return Err(CertError::Context);
        }
        if resp.task >= P - 1
            || resp.rows as usize != query.r
            || resp.cols as usize != strip.c
            || query.c != strip.r
            || resp.values.len() != query.r * strip.c
            || resp.values.iter().any(|&v| v >= P)
        {
            return Err(CertError::Shape);
        }
        if self.column >= resp.values.len() as u64 {
            return Err(CertError::Shape);
        }
        let expected_strip = strip_digest(strip);
        if resp.strip_digest != expected_strip {
            return Err(CertError::StripDigest);
        }
        resp.verify(workers.get(&resp.task).ok_or(CertError::UnknownWorker)?)?;
        // Compute ONLY the accused `(row, col)` dot product instead of the full `query * strip` matmul.
        let flat = self.column as usize;
        let row = flat / strip.c;
        let col = flat % strip.c;
        let strip_col: Vec<u32> = (0..strip.r).map(|k| strip.at(k, col)).collect();
        let honest_val = dot(query.row(row), &strip_col);
        if resp.values[flat] != honest_val {
            Ok(())
        } else {
            Err(CertError::NotBlamed)
        }
    }

    /// Return the accused worker's [`SignedResponse`] carried inside this certificate.
    pub fn accused_response(&self) -> Option<&SignedResponse> {
        self.responses.iter().find(|r| r.task == self.accused_task)
    }

    /// Convert this droplet [`SlashCert`] into a canonical `DRGSLSH1` [`FraudProofEnvelope`]
    /// using the accused response's own signed `(epoch, session_id, pq_root)`.
    pub fn to_accused_fraud_envelope(&self) -> Option<FraudProofEnvelope> {
        let resp = self.accused_response()?;
        Some(self.to_fraud_envelope(resp.epoch, resp.session_id, resp.pq_root))
    }

    /// Convert this droplet [`SlashCert`] into a canonical `DRGSLSH1` [`FraudProofEnvelope`]
    /// (`FraudKind::CorruptDropletStrip`) verifiable on-chain via `dregg-id`.
    pub fn to_fraud_envelope(
        &self,
        epoch: u64,
        session_id: [u8; 32],
        pq_root: [u8; 32],
    ) -> FraudProofEnvelope {
        let resp = self
            .responses
            .iter()
            .find(|r| r.task == self.accused_task)
            .expect("SlashCert must contain a SignedResponse for accused_task");
        let accused_pk = resp.signer_pk;
        let stmt_a = resp.fraud_statement(epoch, session_id, &accused_pk, pq_root);
        let sig_a = Ed448Signature::from_bytes(resp.signature);

        let mut aux_evidence =
            Vec::with_capacity(8 + 4 + 4 + 32 + 8 + 4 + 32 + 8 + 4 * resp.values.len());
        aux_evidence.extend_from_slice(b"DRGDRPL1");
        aux_evidence.extend_from_slice(&self.strips.to_le_bytes());
        aux_evidence.extend_from_slice(&self.max_errors.to_le_bytes());
        aux_evidence.extend_from_slice(&self.context);
        aux_evidence.extend_from_slice(&self.column.to_le_bytes());
        aux_evidence.extend_from_slice(&self.accused_task.to_le_bytes());
        aux_evidence.extend_from_slice(&resp.strip_digest);
        aux_evidence.extend_from_slice(&resp.rows.to_le_bytes());
        aux_evidence.extend_from_slice(&resp.cols.to_le_bytes());
        le_blocks(&resp.values, |b| {
            aux_evidence.extend_from_slice(b);
        });

        FraudProofEnvelope {
            accused_pk,
            pq_root,
            stmt_a,
            sig_a,
            equivocation_b: None,
            aux_evidence,
        }
    }

    /// Export a compact (`<= 600 B`), self-verifying `DRGCFLT1` (`variant = 2`,
    /// `DROPLET_SIGNED_RESPONSE`) on-chain mathematical fault witness directly for
    /// `dreggference`'s `OPEN_ED448_FRAUD_SLASH` (`purpose::COMPUTATIONAL_FAULT = 2`).
    ///
    /// Recomputes `query_context(id, query)`, `strip_digest(strip)`,
    /// `droplet_response_session_id(&ctx, &strip_dig, &resp.worker_nonce)`, and the accused cell
    /// dot product over `F_{M31}` before emitting, returning `(stmt, sig, witness)` only when the
    /// response genuinely contradicts `(query * strip)[column]` and fits the single-tx witness cap.
    pub fn to_onchain_comp_fault_witness(
        &self,
        id: u64,
        query: &Mat,
        strip: &Mat,
    ) -> Result<(FraudStatement, Ed448Signature, Vec<u8>), CertError> {
        const MAX_ONCHAIN_WITNESS_BYTES: usize = 600;
        let expected_ctx = query_context(id, query);
        if self.context != expected_ctx {
            return Err(CertError::Context);
        }
        let resp = self
            .responses
            .iter()
            .find(|r| r.task == self.accused_task)
            .ok_or(CertError::NoSuchTask)?;
        if resp.context != expected_ctx {
            return Err(CertError::Context);
        }
        if resp.task >= P - 1
            || resp.rows as usize != query.r
            || resp.cols as usize != strip.c
            || query.c != strip.r
            || query.r == 0
            || query.c == 0
            || strip.c == 0
            || query.r > u16::MAX as usize
            || query.c > u16::MAX as usize
            || strip.c > u16::MAX as usize
            || resp.values.len() != query.r * strip.c
            || query.d.iter().any(|&v| v >= P)
            || strip.d.iter().any(|&v| v >= P)
            || resp.values.iter().any(|&v| v >= P)
            || self.column >= resp.values.len() as u64
        {
            return Err(CertError::Shape);
        }
        let expected_strip = strip_digest(strip);
        if resp.strip_digest != expected_strip {
            return Err(CertError::StripDigest);
        }
        let expected_sid =
            droplet_response_session_id(&expected_ctx, &expected_strip, &resp.worker_nonce);
        if resp.session_id != expected_sid {
            return Err(CertError::Context);
        }
        resp.verify(&resp.signer_pk)?;
        let flat = self.column as usize;
        let row = flat / strip.c;
        let col = flat % strip.c;
        let strip_col: Vec<u32> = (0..strip.r).map(|k| strip.at(k, col)).collect();
        let honest_val = dot(query.row(row), &strip_col);
        if resp.values[flat] == honest_val {
            return Err(CertError::NotBlamed);
        }
        let total_words = query.d.len() + strip.d.len() + resp.values.len();
        let total_bytes = 9 + 50 + 4 * total_words;
        if total_bytes > MAX_ONCHAIN_WITNESS_BYTES {
            return Err(CertError::Shape);
        }
        let mut witness = Vec::with_capacity(total_bytes);
        witness.extend_from_slice(b"DRGCFLT1");
        witness.push(2u8); // comp_fault::DROPLET_SIGNED_RESPONSE
        witness.extend_from_slice(&id.to_le_bytes());
        witness.extend_from_slice(&resp.worker_nonce);
        witness.extend_from_slice(&(query.r as u16).to_le_bytes());
        witness.extend_from_slice(&(query.c as u16).to_le_bytes());
        witness.extend_from_slice(&(strip.c as u16).to_le_bytes());
        witness.extend_from_slice(&(flat as u32).to_le_bytes());
        for slice in [&query.d[..], &strip.d[..], &resp.values[..]] {
            le_blocks(slice, |b| witness.extend_from_slice(b));
        }
        let stmt = resp.fraud_statement(resp.epoch, resp.session_id, &resp.signer_pk, resp.pq_root);
        let sig = Ed448Signature::from_bytes(resp.signature);
        Ok((stmt, sig, witness))
    }

    /// Wire size in bytes.
    pub fn bytes(&self) -> usize {
        4 + 4 + 32 + 8 + 4 + self.responses.iter().map(SignedResponse::bytes).sum::<usize>()
    }
}

// ---------------------------------------------------------------------------------------------
// Inner-dimension sub-sharding (single-row, ultra-low RAM)
// ---------------------------------------------------------------------------------------------

/// `W` is cut into `ks` row chunks `W^s` (`K/ks` rows each). The shard for point `z` is
/// `Wt(z) = sum_s z^(ks-1-s) W^s`. The query is cut into `ks` column chunks `x^s` and masked with
/// `t` uniform blocks `R_j`: `At(z) = sum_s z^s x^s + sum_j z^(ks+j) R_j`. The device returns
/// `At(z) Wt(z)`, a degree `2 ks + t - 2` polynomial in `z` whose coefficient of `z^(ks-1)` is
/// exactly `sum_s x^s W^s = x W`, because mask terms only reach degrees `>= ks`.
///
/// Any `t` queries are statistically independent of `x`: the mask coefficients of `t` distinct
/// nonzero points form an invertible `t x t` generalised Vandermonde matrix. Recovery needs
/// `2 ks + t - 1` answers plus `2e` for `e` errors, each answer being a full `R x N` matrix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InnerK {
    pub k: usize,
    pub n_cols: usize,
    pub ks: usize,
    pub t: usize,
}

impl InnerK {
    pub fn new(k: usize, n_cols: usize, ks: usize, t: usize) -> Result<InnerK, FountainError> {
        if k == 0 || n_cols == 0 || ks == 0 || k % ks != 0 {
            return Err(FountainError::Shape);
        }
        Ok(InnerK { k, n_cols, ks, t })
    }

    /// Dimension of the product polynomial in `z`.
    pub fn dim(&self) -> usize {
        2 * self.ks + self.t - 1
    }

    /// Rows of `W` per chunk.
    pub fn chunk(&self) -> usize {
        self.k / self.ks
    }

    pub fn shard_bytes(&self) -> usize {
        4 * self.chunk() * self.n_cols
    }

    pub fn shard_for(&self, w: &Mat, task: u32) -> Mat {
        assert_eq!((w.r, w.c), (self.k, self.n_cols));
        let z = task_point(task);
        let kc = self.chunk();
        let mut m = Mat::zeros(kc, self.n_cols);
        for s in 0..self.ks {
            m.axpy(fpow(z, (self.ks - 1 - s) as u64), &w.rows(s * kc, (s + 1) * kc));
        }
        m
    }

    /// `t` mask blocks for an `R`-row query, derived deterministically from `seed`.
    pub fn masks(&self, rows: usize, seed: &[u8]) -> Vec<Mat> {
        let mut x = Xof::new(&[b"dragons-breath/inner-k/mask/v1", seed]);
        (0..self.t).map(|_| Mat::rand(rows, self.chunk(), &mut x)).collect()
    }

    /// The masked query chunk for a task: `R x K/ks`.
    pub fn query_for(&self, x: &Mat, masks: &[Mat], task: u32) -> Mat {
        assert_eq!(x.c, self.k);
        assert_eq!(masks.len(), self.t);
        let z = task_point(task);
        let kc = self.chunk();
        let mut out = Mat::zeros(x.r, kc);
        for s in 0..self.ks {
            out.axpy(fpow(z, s as u64), &x.cols(s * kc, (s + 1) * kc));
        }
        for (j, m) in masks.iter().enumerate() {
            out.axpy(fpow(z, (self.ks + j) as u64), m);
        }
        out
    }

    /// What a device computes.
    pub fn respond(shard: &Mat, masked_query: &Mat) -> Mat {
        matmul(masked_query, shard)
    }

    /// Recover `x W` (`R x N`) from answers, correcting up to `e` wrong ones.
    pub fn decode(
        &self,
        tasks: &[u32],
        responses: &[&Mat],
        e: usize,
    ) -> Result<StripDecode, FountainError> {
        if tasks.len() != responses.len() {
            return Err(FountainError::Shape);
        }
        let need = self.dim() + 2 * e;
        if tasks.len() < need {
            return Err(FountainError::Stall { have: tasks.len(), need });
        }
        if responses
            .iter()
            .any(|m| m.c != self.n_cols || m.d.iter().any(|&v| v >= P))
        {
            return Err(FountainError::Shape);
        }
        let points: Vec<u32> = tasks.iter().map(|&t| task_point(t)).collect();
        let code = RsCode::new(&points, self.dim(), e)
            .map_err(|error| FountainError::Decode(ColumnFailure { flat: 0, error }))?;
        let mut dec = code
            .decode_matrices(responses, self.ks - 1..self.ks)
            .map_err(FountainError::Decode)?;
        let bad = dec
            .bad
            .into_iter()
            .map(|(index, flat)| Blame { task: tasks[index], index, flat })
            .collect();
        Ok(StripDecode { product: dec.planes.remove(0), bad })
    }

    /// Number of dimensions of `(x blocks)` determined by the queries at `tasks`: the rank of the
    /// full coefficient rows minus the rank of their mask part. Zero means the queries together
    /// reveal nothing about `x`; guaranteed for at most `t` distinct tasks.
    pub fn leak_dims(&self, tasks: &[u32]) -> usize {
        let row = |z: u32, range: core::ops::Range<usize>| -> Vec<u32> {
            range.map(|e| fpow(z, e as u64)).collect()
        };
        let full: Vec<Vec<u32>> = tasks.iter().map(|&t| row(task_point(t), 0..self.ks + self.t)).collect();
        let mask: Vec<Vec<u32>> = tasks.iter().map(|&t| row(task_point(t), self.ks..self.ks + self.t)).collect();
        rank(full) - rank(mask)
    }
}

/// Rank of a matrix over the field.
pub fn rank(mut a: Vec<Vec<u32>>) -> usize {
    let cols = a.first().map_or(0, |r| r.len());
    let mut rk = 0;
    for c in 0..cols {
        let Some(p) = (rk..a.len()).find(|&r| a[r][c] != 0) else { continue };
        a.swap(rk, p);
        let inv = finv(a[rk][c]);
        for v in a[rk].iter_mut() {
            *v = fmul(*v, inv);
        }
        for r in 0..a.len() {
            if r != rk && a[r][c] != 0 {
                let f = a[r][c];
                for j in c..cols {
                    let sub = fmul(f, a[rk][j]);
                    a[r][j] = fsub(a[r][j], sub);
                }
            }
        }
        rk += 1;
    }
    rk
}

// ---------------------------------------------------------------------------------------------
// Memory and wire report
// ---------------------------------------------------------------------------------------------

/// Shape of a deployment: `W` is `K x N`; `B` strips (or inner chunks), `T` inner-K masks, `n`
/// tasks offered, `e` errors corrected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Profile {
    pub k: usize,
    pub n_cols: usize,
    pub b: usize,
    pub t: usize,
    pub n: usize,
    pub e: usize,
}

/// Per-mode memory and wire figures. Multipliers are relative to the clear `R x N` result for the
/// return direction and to the clear `R x K` query for the upload direction.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ModeReport {
    /// Bytes of weight data one device holds.
    pub weight_bytes: usize,
    /// Answers needed to decode while correcting `e` errors.
    pub needed: usize,
    /// Columns in one answer.
    pub answer_cols: usize,
    /// Upload to all `n` devices, in units of the clear query.
    pub upload_offered: f64,
    /// Return wire if every offered device answers.
    pub return_offered: f64,
    /// Return wire for the `needed` answers actually consumed.
    pub return_needed: f64,
}

impl Profile {
    pub fn strip(&self) -> ModeReport {
        let cols = self.n_cols / self.b;
        let needed = self.b + 2 * self.e;
        ModeReport {
            weight_bytes: 4 * self.k * cols,
            needed,
            answer_cols: cols,
            upload_offered: self.n as f64,
            return_offered: (self.n * cols) as f64 / self.n_cols as f64,
            return_needed: (needed * cols) as f64 / self.n_cols as f64,
        }
    }

    pub fn inner_k(&self) -> ModeReport {
        let needed = 2 * self.b + self.t - 1 + 2 * self.e;
        ModeReport {
            weight_bytes: 4 * (self.k / self.b) * self.n_cols,
            needed,
            answer_cols: self.n_cols,
            upload_offered: self.n as f64 / self.b as f64,
            return_offered: self.n as f64,
            return_needed: needed as f64,
        }
    }
}

#[cfg(test)]
mod tests;
