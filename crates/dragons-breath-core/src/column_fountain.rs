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

use crate::field::{fadd, finv, fmul, fpow, fred, fsub, matmul, Mat, Xof, P};
use alloc::collections::{BTreeMap, BTreeSet};
use alloc::vec;
use alloc::vec::Vec;
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;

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

/// Dot product of two equal-length slices with lazy reduction.
#[inline]
fn dot(a: &[u32], b: &[u32]) -> u32 {
    let mut acc = 0u64;
    for (&x, &y) in a.iter().zip(b) {
        acc += x as u64 * y as u64;
        if acc >= 1 << 63 {
            acc = fred(acc) as u64;
        }
    }
    fred(acc)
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
        for (i, &xi) in xs.iter().enumerate() {
            // q = M / (x - xi) by synthetic division.
            let mut q = vec![0u32; d];
            let mut carry = 0u32;
            for deg in (0..d).rev() {
                carry = fadd(m[deg + 1], fmul(carry, xi));
                q[deg] = carry;
            }
            let w = finv(eval_poly(&q, xi));
            for deg in 0..d {
                by_degree[deg * d + i] = fmul(q[deg], w);
            }
        }
        Interp { by_degree }
    }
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
        let mut inv_node = vec![0u32; n];
        for i in 0..n {
            let mut node = 1u32;
            for j in 0..n {
                if i != j {
                    node = fmul(node, fsub(points[i], points[j]));
                }
            }
            inv_node[i] = finv(node);
        }
        let mut syndrome_map = vec![0u32; 2 * max_errors * n];
        let mut powers = vec![1u32; n];
        for r in 0..2 * max_errors {
            for i in 0..n {
                syndrome_map[r * n + i] = fmul(powers[i], inv_node[i]);
                powers[i] = fmul(powers[i], points[i]);
            }
        }
        let inv_points = points.iter().map(|&a| finv(a)).collect();
        Ok(RsCode { points: points.to_vec(), inv_points, dim, max_errors, syndrome_map })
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
    /// Fewer answers than `strips + 2 * e`.
    Stall { have: usize, need: usize },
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
        assert_eq!((w.r, w.c), (self.k, self.n_cols));
        let a = task_point(task);
        let width = self.width();
        let pows: Vec<u32> = (0..self.strips).map(|s| fpow(a, s as u64)).collect();
        let mut out = Mat::zeros(self.k, width);
        let mut acc = vec![0u64; width];
        for i in 0..self.k {
            acc.iter_mut().for_each(|v| *v = 0);
            let row = w.row(i);
            for (s, &p) in pows.iter().enumerate() {
                for (slot, &wv) in acc.iter_mut().zip(&row[s * width..(s + 1) * width]) {
                    *slot += p as u64 * wv as u64;
                    if *slot >= 1 << 63 {
                        *slot = fred(*slot) as u64;
                    }
                }
            }
            for (o, &v) in out.row_mut(i).iter_mut().zip(&acc) {
                *o = fred(v);
            }
        }
        out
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
}

// ---------------------------------------------------------------------------------------------
// Signed answers and the slash certificate
// ---------------------------------------------------------------------------------------------

/// An answer matrix signed by the worker that produced it. The signature covers the task, a
/// caller-chosen 32-byte context (for instance a digest of the query), the shape and the values.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedResponse {
    pub task: u32,
    pub context: [u8; 32],
    pub rows: u32,
    pub cols: u32,
    pub values: Vec<u32>,
    pub signature: [u8; 64],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CertError {
    Shape,
    Context,
    UnknownWorker,
    Signature,
    /// The accused task is not among the answers.
    NoSuchTask,
    Decode(DecodeError),
    /// Decoding succeeded but did not find the accused task wrong at the stated column.
    NotBlamed,
}

impl SignedResponse {
    pub fn sign(task: u32, context: [u8; 32], response: &Mat, key: &SigningKey) -> SignedResponse {
        let mut out = SignedResponse {
            task,
            context,
            rows: response.r as u32,
            cols: response.c as u32,
            values: response.d.clone(),
            signature: [0; 64],
        };
        out.signature = key.sign(&out.message()).to_bytes();
        out
    }

    fn message(&self) -> Vec<u8> {
        let mut m = Vec::with_capacity(64 + 4 * self.values.len());
        m.extend_from_slice(b"dragons-breath/column-fountain/response/v1");
        m.extend_from_slice(&self.task.to_le_bytes());
        m.extend_from_slice(&self.context);
        m.extend_from_slice(&self.rows.to_le_bytes());
        m.extend_from_slice(&self.cols.to_le_bytes());
        for &v in &self.values {
            m.extend_from_slice(&v.to_le_bytes());
        }
        m
    }

    pub fn verify(&self, key: &VerifyingKey) -> Result<(), CertError> {
        let sig = Signature::from_slice(&self.signature).map_err(|_| CertError::Signature)?;
        key.verify_strict(&self.message(), &sig).map_err(|_| CertError::Signature)
    }

    pub fn to_mat(&self) -> Mat {
        Mat::from_vec(self.rows as usize, self.cols as usize, self.values.clone())
    }

    /// Wire size in bytes.
    pub fn bytes(&self) -> usize {
        4 + 32 + 4 + 4 + 4 * self.values.len() + 64
    }
}

/// Digest of a query matrix and an id, suitable as a [`SignedResponse`] context.
pub fn query_context(id: u64, query: &Mat) -> [u8; 32] {
    let mut h = Shake256::default();
    h.update(b"dragons-breath/column-fountain/context/v1");
    h.update(&id.to_le_bytes());
    h.update(&(query.r as u64).to_le_bytes());
    h.update(&(query.c as u64).to_le_bytes());
    for v in &query.d {
        h.update(&v.to_le_bytes());
    }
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

    pub fn verify(&self, workers: &BTreeMap<u32, VerifyingKey>) -> Result<(), CertError> {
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
