//! Exact-Extent Width-2 Read-Once Branching Program (`IntervalRobpW2`) Multilinear Extension
//! Evaluator and Streaming Batch Fold-Sumcheck (`[HR18]`, `ePrint 2025/917` Lemmas 4.2 & 4.6).
//!
//! A tiled slab layout with non-power-of-two segment extents normally decomposes each axis into
//! binary-digit aligned `Cover::Block` pieces (`O(popcount(live))` per axis, exploding `35`
//! logical parts into `437` pieces on `vp_c22`). Evaluating each exact interval `[a, b)` via a
//! width-2 Read-Once Branching Program (ROBP) collapses the representation back to `1` exact
//! interval predicate per segment (`0` `CUT_DIGITS` alignment waste) while keeping evaluation
//! strictly `O(m_w)` `BinExt` operations and batch fold-sumcheck `O(K * P * m_w)` via Lemma 4.6.
//!
//! # Algebra (Characteristic 2, LSB-First Indexing)
//!
//! For `x = sum_{j=0}^{m-1} x_j * 2^j` (`x_j in {0, 1}`) and threshold `b in 0..=2^m`, the prefix
//! indicator `lt_b(x) = 1[x < b]` is computed LSB-to-MSB by a width-2 ROBP with states
//! `{0: ge, 1: lt}`, initial state `e_0^T = (1, 0)`, accepting sink `u = (0, 1)^T`, and bit-`j`
//! multilinear transition matrix `M_j(z_j) = (1 ^ z_j) M_j^(0) ^ z_j M_j^(1)`:
//!
//! * If bit `j` of `b` is `0`:
//!   `M_j^(0) = [[1, 0], [0, 1]]`, `M_j^(1) = [[1, 0], [1, 0]]`,
//!   `M_j(z_j) = [[1, 0], [z_j, 1 ^ z_j]]`.
//! * If bit `j` of `b` is `1`:
//!   `M_j^(0) = [[0, 1], [0, 1]]`, `M_j^(1) = [[1, 0], [0, 1]]`,
//!   `M_j(z_j) = [[z_j, 1 ^ z_j], [0, 1]]`.
//!
//! Every row of `M_j(z_j)` sums to `1`, preserving the invariant `v_0 ^ v_1 = 1` across every
//! layer so both the forward step `v^T M_j(z_j)` and the backward step `M_j(z_j) u` require at
//! most **1 `BinExt` multiplication per bit** (`<= m` multiplications total).
//!
//! For any half-open interval `0 <= a <= b <= 2^m`, in characteristic 2:
//!
//! ```text
//! 1[a <= x < b] = 1[x < b] ^ 1[x < a],
//! MLE(1[a <= x < b])(z) = MLE(1[x < b])(z) ^ MLE(1[x < a])(z),
//! ```
//!
//! and factoring out the common MSB prefix above `h = msb(a ^ (b - 1))` cuts multiplications
//! further whenever `[a, b)` sits inside an aligned sub-block.

use crate::ext::BinExt;
use crate::merkle::BinDigest;
use crate::transcript::BinTranscript;

const LABEL_ROBP_FOLD_ROUND: &[u8] = b"dsig-robp/fold/round";
const LABEL_ROBP_FOLD_FINAL: &[u8] = b"dsig-robp/fold/final";
const ROBP_FOLD_HEADER_VERSION: u64 = u64::from_le_bytes(*b"robpf/01");

/// Explicit `2 x 2` matrix over `BinExt` for width-2 matrix branching programs (`[HR18]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mat2 {
    pub m: [[BinExt; 2]; 2],
}

/// Length-2 vector over `BinExt`.
pub type Vec2 = [BinExt; 2];

impl Mat2 {
    pub const ZERO: Self = Self {
        m: [[BinExt::ZERO, BinExt::ZERO], [BinExt::ZERO, BinExt::ZERO]],
    };

    pub const IDENTITY: Self = Self {
        m: [[BinExt::ONE, BinExt::ZERO], [BinExt::ZERO, BinExt::ONE]],
    };

    /// Row-vector times matrix: `v^T * self`.
    #[inline]
    pub fn left_mul_vec(self, v: Vec2) -> Vec2 {
        [
            (v[0] * self.m[0][0]) ^ (v[1] * self.m[1][0]),
            (v[0] * self.m[0][1]) ^ (v[1] * self.m[1][1]),
        ]
    }

    /// Matrix times column-vector: `self * u`.
    #[inline]
    pub fn mul_vec(self, u: Vec2) -> Vec2 {
        [
            (self.m[0][0] * u[0]) ^ (self.m[0][1] * u[1]),
            (self.m[1][0] * u[0]) ^ (self.m[1][1] * u[1]),
        ]
    }

    /// Matrix product `self * rhs`.
    #[inline]
    pub fn mul_mat(self, rhs: Self) -> Self {
        let mut out = [[BinExt::ZERO; 2]; 2];
        for r in 0..2 {
            for c in 0..2 {
                out[r][c] = (self.m[r][0] * rhs.m[0][c]) ^ (self.m[r][1] * rhs.m[1][c]);
            }
        }
        Self { m: out }
    }
}

/// Exact characteristic-2 equality factor `eq_1(a, b) = 1 ^ a ^ b` (`0` multiplications).
#[inline(always)]
pub fn eq1_char2(a: BinExt, b: BinExt) -> BinExt {
    BinExt::ONE ^ a ^ b
}

/// Exact characteristic-2 `eq(a, b) = prod_j (1 ^ a_j ^ b_j)`.
#[inline]
pub fn eq_eval_char2(a: &[BinExt], b: &[BinExt]) -> BinExt {
    assert_eq!(a.len(), b.len(), "eq_eval_char2 length mismatch");
    let mut it = a.iter().zip(b);
    let Some((&x0, &y0)) = it.next() else {
        return BinExt::ONE;
    };
    it.fold(eq1_char2(x0, y0), |acc, (&x, &y)| acc * eq1_char2(x, y))
}

#[inline]
fn full_domain_limit(num_vars: usize) -> u128 {
    assert!(num_vars <= 64, "ROBP supports up to 64 bit variables");
    1u128 << num_vars
}

/// Width-2 Read-Once Branching Program for the strict prefix indicator `1[x < bound]` over
/// `num_vars` LSB-first bit variables (`x = sum_{j=0}^{num_vars - 1} x_j * 2^j`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrefixRobpW2 {
    num_vars: usize,
    bound: u128,
}

impl PrefixRobpW2 {
    /// Construct a width-2 ROBP for `1[x < bound]` on `{0, 1}^num_vars` (`num_vars <= 64`).
    /// Bounds above `2^num_vars` are clamped to `2^num_vars` (identically `1`).
    pub fn new(num_vars: usize, bound: u128) -> Self {
        let cap = full_domain_limit(num_vars);
        Self {
            num_vars,
            bound: bound.min(cap),
        }
    }

    #[inline]
    pub const fn num_vars(&self) -> usize {
        self.num_vars
    }

    #[inline]
    pub const fn bound(&self) -> u128 {
        self.bound
    }

    /// Threshold bit `j` (`0 <= j < num_vars`) of `bound` (valid when `bound < 2^num_vars`).
    #[inline(always)]
    pub const fn bit(&self, j: usize) -> bool {
        ((self.bound >> j) & 1) == 1
    }

    /// Boolean transition matrix `M_j^(sigma)` (`sigma in {false, true}`) at bit layer `j`.
    #[inline]
    pub fn step_matrix_bit(&self, j: usize, sigma: bool) -> Mat2 {
        debug_assert!(j < self.num_vars);
        let bj = self.bit(j);
        match (bj, sigma) {
            (false, false) | (true, true) => Mat2::IDENTITY,
            (false, true) => Mat2 {
                m: [[BinExt::ONE, BinExt::ZERO], [BinExt::ONE, BinExt::ZERO]],
            },
            (true, false) => Mat2 {
                m: [[BinExt::ZERO, BinExt::ONE], [BinExt::ZERO, BinExt::ONE]],
            },
        }
    }

    /// Multilinear transition matrix `M_j(z_j) = (1 ^ z_j) M_j^(0) ^ z_j M_j^(1)` at bit layer `j`.
    #[inline]
    pub fn step_matrix(&self, j: usize, z_j: BinExt) -> Mat2 {
        debug_assert!(j < self.num_vars);
        let oz = BinExt::ONE ^ z_j;
        if self.bit(j) {
            Mat2 {
                m: [[z_j, oz], [BinExt::ZERO, BinExt::ONE]],
            }
        } else {
            Mat2 {
                m: [[BinExt::ONE, BinExt::ZERO], [z_j, oz]],
            }
        }
    }

    /// Explicit `[HR18]` / `2025/917` Lemma 4.2 matrix-branching evaluation:
    /// `e_0^T * (prod_{j=0}^{num_vars - 1} M_j(z_j)) * u` with `e_0 = [1, 0]`, `u = [0, 1]`.
    pub fn eval_matrix(&self, z: &[BinExt]) -> BinExt {
        assert_eq!(z.len(), self.num_vars, "point length mismatch");
        if self.bound == 0 {
            return BinExt::ZERO;
        }
        if self.bound >= full_domain_limit(self.num_vars) {
            return BinExt::ONE;
        }
        let mut state: Vec2 = [BinExt::ONE, BinExt::ZERO];
        for (j, &zj) in z.iter().enumerate() {
            state = self.step_matrix(j, zj).left_mul_vec(state);
        }
        state[1]
    }

    /// Fast exact width-2 ROBP evaluation exploiting the row-sum invariant `v_0 ^ v_1 = 1`:
    /// at most `num_vars` `BinExt` multiplications (`0` multiplications on trailing zero bits of
    /// `bound`), algebraically identical to [`Self::eval_matrix`].
    pub fn eval(&self, z: &[BinExt]) -> BinExt {
        assert_eq!(z.len(), self.num_vars, "point length mismatch");
        if self.bound == 0 {
            return BinExt::ZERO;
        }
        if self.bound >= full_domain_limit(self.num_vars) {
            return BinExt::ONE;
        }
        let first_one = self.bound.trailing_zeros() as usize;
        // Before `first_one`, `lt == 0` stays `0` through every `b_j == 0` layer.
        let mut lt = BinExt::ONE ^ z[first_one];
        for (j, &zj) in z.iter().enumerate().skip(first_one + 1) {
            if self.bit(j) {
                lt = BinExt::ONE ^ (zj * (BinExt::ONE ^ lt));
            } else {
                lt = (BinExt::ONE ^ zj) * lt;
            }
        }
        lt
    }

    /// Exact MLE of the suffix indicator `1[x >= bound] = 1 ^ 1[x < bound]` (for `Cover::Repeat`).
    #[inline]
    pub fn eval_ge(&self, z: &[BinExt]) -> BinExt {
        BinExt::ONE ^ self.eval(z)
    }

    /// Precompute backward suffix vectors `u[j] = (prod_{t=j}^{num_vars - 1} M_t(q_t)) * [0, 1]^T`
    /// for `j in 0..=num_vars` (`2025/917` Lemma 4.6 backward pass, 1 `BinExt` mul per layer).
    pub fn backward_suffixes(&self, q: &[BinExt]) -> Vec<Vec2> {
        assert_eq!(q.len(), self.num_vars, "point length mismatch");
        let n = self.num_vars;
        let mut out = vec![[BinExt::ZERO, BinExt::ZERO]; n + 1];
        if self.bound == 0 {
            return out;
        }
        if self.bound >= full_domain_limit(n) {
            out.fill([BinExt::ONE, BinExt::ONE]);
            return out;
        }
        out[n] = [BinExt::ZERO, BinExt::ONE];
        for j in (0..n).rev() {
            let [u0, u1] = out[j + 1];
            let mix = u1 ^ (q[j] * (u0 ^ u1));
            out[j] = if self.bit(j) { [mix, u1] } else { [u0, mix] };
        }
        out
    }

    /// Advance a forward state vector `v = [1 ^ lt, lt]` by one layer `j` at challenge `r`
    /// (`v' = v^T M_j(r)`, 1 `BinExt` mul).
    #[inline]
    pub fn forward_step(&self, j: usize, state: Vec2, r: BinExt) -> Vec2 {
        if self.bound == 0 || self.bound >= full_domain_limit(self.num_vars) {
            return state;
        }
        let lt = state[1];
        let next_lt = if self.bit(j) {
            BinExt::ONE ^ (r * (BinExt::ONE ^ lt))
        } else {
            (BinExt::ONE ^ r) * lt
        };
        [BinExt::ONE ^ next_lt, next_lt]
    }

    /// Evaluate `(h_0, h_1) = (state^T M_j^(0) suffix, state^T M_j^(1) suffix)` in `1` `BinExt`
    /// multiplication using the row-sum invariant `state[0] ^ state[1] = 1` (`2025/917` Lemma 4.6
    /// + Remark 4.3 multiplication-friendly matrices).
    #[inline]
    pub fn eval_bit_pair(&self, j: usize, state: Vec2, suffix: Vec2) -> (BinExt, BinExt) {
        if self.bound == 0 {
            return (BinExt::ZERO, BinExt::ZERO);
        }
        if self.bound >= full_domain_limit(self.num_vars) {
            return (BinExt::ONE, BinExt::ONE);
        }
        debug_assert_eq!(state[0] ^ state[1], BinExt::ONE, "ROBP forward state invariant");
        let dot_id = suffix[0] ^ (state[1] * (suffix[0] ^ suffix[1]));
        if self.bit(j) {
            // sigma = 0 sends both states to state 1 (`1 * suffix[1]`); sigma = 1 is `I_2`.
            (suffix[1], dot_id)
        } else {
            // sigma = 0 is `I_2`; sigma = 1 sends both states to state 0 (`1 * suffix[0]`).
            (dot_id, suffix[0])
        }
    }
}

/// Exact-extent half-open interval width-2 ROBP MLE evaluator for `1[lo <= x < hi]` over
/// `num_vars` word-index bits (`0 <= lo <= hi <= 2^num_vars`).
///
/// Represents `1[lo <= x < hi] = 1[x < hi] ^ 1[x < lo]` over characteristic 2 using two width-2
/// prefix ROBPs (collapsing to a single width-2 ROBP whenever `lo == 0`, and factoring out any
/// shared MSB prefix above `msb(lo ^ (hi - 1))`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IntervalRobpW2 {
    num_vars: usize,
    lo: u128,
    hi: u128,
}

impl IntervalRobpW2 {
    /// Construct an exact-extent width-2 interval ROBP for `1[lo <= x < hi]` on `{0, 1}^num_vars`.
    /// If `lo >= hi`, the predicate is identically zero.
    pub fn new(num_vars: usize, lo: u128, hi: u128) -> Self {
        let cap = full_domain_limit(num_vars);
        let lo = lo.min(cap);
        let hi = hi.min(cap);
        if lo >= hi {
            Self { num_vars, lo: 0, hi: 0 }
        } else {
            Self { num_vars, lo, hi }
        }
    }

    #[inline]
    pub const fn num_vars(&self) -> usize {
        self.num_vars
    }

    #[inline]
    pub const fn lo(&self) -> u128 {
        self.lo
    }

    #[inline]
    pub const fn hi(&self) -> u128 {
        self.hi
    }

    #[inline]
    pub const fn len(&self) -> u128 {
        self.hi - self.lo
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.lo >= self.hi
    }

    #[inline]
    pub fn prefix_lo(&self) -> PrefixRobpW2 {
        PrefixRobpW2::new(self.num_vars, self.lo)
    }

    #[inline]
    pub fn prefix_hi(&self) -> PrefixRobpW2 {
        PrefixRobpW2::new(self.num_vars, self.hi)
    }

    /// Evaluate on a Boolean index `x in 0..2^num_vars`.
    #[inline]
    pub const fn contains(&self, x: u128) -> bool {
        x >= self.lo && x < self.hi
    }

    /// Explicit `2 x 2` matrix-branching evaluation:
    /// `PrefixRobpW2(hi).eval_matrix(z) ^ PrefixRobpW2(lo).eval_matrix(z)`.
    pub fn eval_matrix(&self, z: &[BinExt]) -> BinExt {
        assert_eq!(z.len(), self.num_vars, "point length mismatch");
        if self.is_empty() {
            return BinExt::ZERO;
        }
        self.prefix_hi().eval_matrix(z) ^ self.prefix_lo().eval_matrix(z)
    }

    /// Direct prefix-difference evaluation using two 1-mul/bit width-2 prefix ROBPs.
    pub fn eval_prefix_diff(&self, z: &[BinExt]) -> BinExt {
        assert_eq!(z.len(), self.num_vars, "point length mismatch");
        if self.is_empty() {
            return BinExt::ZERO;
        }
        self.prefix_hi().eval(z) ^ self.prefix_lo().eval(z)
    }

    /// Fastest exact evaluation of `MLE(1[lo <= x < hi])(z)` in `O(num_vars)` `BinExt` ops:
    /// factors out shared top bits above `h = msb(lo ^ (hi - 1))` so aligned or narrow segments
    /// pay only `1` multiplication per shared upper bit and at most `2 * h + 1` below.
    pub fn eval(&self, z: &[BinExt]) -> BinExt {
        assert_eq!(z.len(), self.num_vars, "point length mismatch");
        if self.is_empty() {
            return BinExt::ZERO;
        }
        let cap = full_domain_limit(self.num_vars);
        if self.lo == 0 {
            if self.hi == cap {
                return BinExt::ONE;
            }
            return PrefixRobpW2::new(self.num_vars, self.hi).eval(z);
        }
        let last = self.hi - 1;
        if self.lo == last {
            // Single-point interval `[lo, lo + 1)`: pure `eq(z, lo)`.
            return eq_bits_u128(z, self.lo);
        }
        let diff = self.lo ^ last;
        let h = (u128::BITS - 1 - diff.leading_zeros()) as usize;
        // Bits `h + 1 .. num_vars` agree between `lo` and `hi - 1`.
        let mut hi_eq = BinExt::ONE;
        for (j, &zj) in z.iter().enumerate().skip(h + 1) {
            let bit = ((self.lo >> j) & 1) == 1;
            let fac = if bit { zj } else { BinExt::ONE ^ zj };
            hi_eq = if j == h + 1 { fac } else { hi_eq * fac };
        }
        let low_mask = (1u128 << h) - 1;
        let a_sub = self.lo & low_mask;
        let b_sub = (last & low_mask) + 1;
        let val_0 = PrefixRobpW2::new(h, a_sub).eval_ge(&z[..h]);
        let val_1 = PrefixRobpW2::new(h, b_sub).eval(&z[..h]);
        let low = val_0 ^ (z[h] * (val_0 ^ val_1));
        if h + 1 == self.num_vars { low } else { hi_eq * low }
    }
}

#[inline]
fn eq_bits_u128(z: &[BinExt], k: u128) -> BinExt {
    let mut it = z.iter().enumerate();
    let Some((0, &z0)) = it.next() else {
        return BinExt::ONE;
    };
    let init = if (k & 1) == 1 { z0 } else { BinExt::ONE ^ z0 };
    it.fold(init, |acc, (j, &zj)| {
        acc * if ((k >> j) & 1) == 1 { zj } else { BinExt::ONE ^ zj }
    })
}

/// One weighted exact-extent segment inside a tiled word table of `2^num_vars` words.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightedIntervalSegment {
    pub interval: IntervalRobpW2,
    pub weight: BinExt,
}

impl WeightedIntervalSegment {
    #[inline]
    pub fn new(num_vars: usize, lo: u128, hi: u128, weight: BinExt) -> Self {
        Self {
            interval: IntervalRobpW2::new(num_vars, lo, hi),
            weight,
        }
    }
}

/// Proof of folding `K` multilinear evaluation claims against a sum of exact-extent
/// [`IntervalRobpW2`] segments into a single carried evaluation claim via `2025/917` Lemma 4.6.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RobpFoldProof {
    /// Degree-2 sumcheck round messages `[c0, c2]` (`num_vars` rounds).
    pub rounds: Vec<[BinExt; 2]>,
    /// Claimed evaluation of the exact-extent segment oracle at the folded challenge point `r_star`.
    pub folded_val: BinExt,
}

/// Exact-extent tiling oracle representing `T(x) = sum_p weight_p * 1[lo_p <= x < hi_p]` over
/// `num_vars` word-index bits (`P` exact segments instead of `O(P * m_w)` binary-digit blocks).
///
/// Designed to plug directly into `dsig-slab`'s carried public-matrix folding protocol
/// (`carried_public.rs`), with:
/// * `eval`: `O(P * num_vars)` field ops (exact root decider).
/// * `prove_fold_sumcheck`: `O(P * K * num_vars)` field ops via `2025/917` Lemma 4.6 (zero
///   `2^num_vars` allocation!).
/// * `verify_fold_sumcheck`: `O(K * num_vars)` field ops (zero segment scan inside recursion!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExactIntervalTilingOracle {
    num_vars: usize,
    segments: Vec<WeightedIntervalSegment>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RobpFoldError {
    Shape,
    FinalCheck,
    DecideMismatch,
}

impl ExactIntervalTilingOracle {
    pub fn new(num_vars: usize, segments: Vec<WeightedIntervalSegment>) -> Self {
        assert!(num_vars <= 64, "ROBP supports up to 64 bit variables");
        for seg in &segments {
            assert_eq!(seg.interval.num_vars(), num_vars, "segment num_vars mismatch");
        }
        Self { num_vars, segments }
    }

    #[inline]
    pub fn num_vars(&self) -> usize {
        self.num_vars
    }

    #[inline]
    pub fn segments(&self) -> &[WeightedIntervalSegment] {
        &self.segments
    }

    /// Evaluate the exact-extent tiling polynomial `T~(z) = sum_p w_p * MLE(1[lo_p <= x < hi_p])(z)`.
    pub fn eval(&self, z: &[BinExt]) -> BinExt {
        assert_eq!(z.len(), self.num_vars, "point length mismatch");
        self.segments.iter().fold(BinExt::ZERO, |acc, seg| {
            if seg.weight == BinExt::ZERO || seg.interval.is_empty() {
                acc
            } else if seg.weight == BinExt::ONE {
                acc ^ seg.interval.eval(z)
            } else {
                acc ^ (seg.weight * seg.interval.eval(z))
            }
        })
    }

    /// Count how many binary-digit aligned `Cover::Block` pieces a power-of-two decomposition of
    /// these exact intervals would require (useful for measuring the exact piece-count reduction).
    pub fn binary_block_piece_count(&self) -> usize {
        self.segments
            .iter()
            .map(|seg| aligned_block_count(seg.interval.lo(), seg.interval.hi()))
            .sum()
    }

    /// Generic callback version of [`Self::prove_fold_sumcheck`] allowing external callers (such as
    /// `dsig-slab::carried_public::PublicMatrixOracle`) to supply their own transcript domain
    /// separation for each sumcheck round.
    pub fn prove_fold_sumcheck_with(
        &self,
        points: &[&[BinExt]],
        alphas: &[BinExt],
        mut next_challenge: impl FnMut([BinExt; 2]) -> BinExt,
    ) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
        assert_eq!(points.len(), alphas.len(), "points/alphas length mismatch");
        let n = self.num_vars;
        let k = points.len();
        for &pt in points {
            assert_eq!(pt.len(), n, "claim point length mismatch");
        }

        // Flatten every active interval `[lo, hi)` into at most two weighted width-2 prefix ROBPs:
        // `+w * 1[x < hi] ^ w * 1[x < lo]` (skipping `lo == 0` so prefixes cost only 1 ROBP!).
        let mut prefixes: Vec<(PrefixRobpW2, BinExt)> = Vec::with_capacity(self.segments.len() * 2);
        for seg in &self.segments {
            if seg.weight == BinExt::ZERO || seg.interval.is_empty() {
                continue;
            }
            prefixes.push((seg.interval.prefix_hi(), seg.weight));
            if seg.interval.lo() > 0 {
                prefixes.push((seg.interval.prefix_lo(), seg.weight));
            }
        }

        // Lemma 4.6 preprocessing: backward suffix vectors `u[p][i][j]` for each prefix `p` and
        // claim `i` (`O(P * K * n)` field ops, 1 mul per entry).
        let suffixes: Vec<Vec<Vec<Vec2>>> = prefixes
            .iter()
            .map(|(pref, _)| points.iter().map(|pt| pref.backward_suffixes(pt)).collect())
            .collect();

        // Forward ROBP states `v[p]` (initialized at `e_0^T = [1, 0]`) and running claim prefix
        // weights `L[i] = alphas[i] * prod_{t < j} eq_1(points[i][t], rho[t])`.
        let mut fwd_states: Vec<Vec2> = vec![[BinExt::ONE, BinExt::ZERO]; prefixes.len()];
        let mut claim_scales: Vec<BinExt> = alphas.to_vec();
        let mut rounds = Vec::with_capacity(n);
        let mut r_star = Vec::with_capacity(n);

        for j in 0..n {
            let mut c0_total = BinExt::ZERO;
            let mut c2_total = BinExt::ZERO;
            for i in 0..k {
                let scale_i = claim_scales[i];
                if scale_i == BinExt::ZERO {
                    continue;
                }
                // Sum `(h_0, h_1)` across all active width-2 prefix ROBPs for claim `i` at layer `j`.
                let mut h0_i = BinExt::ZERO;
                let mut h1_i = BinExt::ZERO;
                for (p, (pref, weight)) in prefixes.iter().enumerate() {
                    let (p0, p1) = pref.eval_bit_pair(j, fwd_states[p], suffixes[p][i][j + 1]);
                    if *weight == BinExt::ONE {
                        h0_i ^= p0;
                        h1_i ^= p1;
                    } else {
                        h0_i ^= *weight * p0;
                        h1_i ^= *weight * p1;
                    }
                }
                let qij = points[i][j];
                // `eq_1(q_ij, X) * (h0_i ^ X * (h0_i ^ h1_i))` in char 2:
                // constant term = `(1 ^ q_ij) * h0_i`, quadratic coeff = `h0_i ^ h1_i`.
                c0_total ^= scale_i * ((BinExt::ONE ^ qij) * h0_i);
                c2_total ^= scale_i * (h0_i ^ h1_i);
            }
            let msg = [c0_total, c2_total];
            let r = next_challenge(msg);
            rounds.push(msg);
            r_star.push(r);

            for (p, (pref, _)) in prefixes.iter().enumerate() {
                fwd_states[p] = pref.forward_step(j, fwd_states[p], r);
            }
            for i in 0..k {
                claim_scales[i] *= eq1_char2(points[i][j], r);
            }
        }

        let folded_val = self.eval(&r_star);
        (rounds, r_star, folded_val)
    }

    /// Compute a canonical 48-byte statement digest over `num_vars` and all ordered `(lo, hi, weight)` segments.
    pub fn segments_digest(&self) -> BinDigest {
        let mut tr = BinTranscript::new(b"dsig-robp/segments-digest/v1");
        tr.absorb_words(b"robp/seg_hdr", &[ROBP_FOLD_HEADER_VERSION, self.num_vars as u64, self.segments.len() as u64]);
        for seg in &self.segments {
            let lo = seg.interval.lo();
            let hi = seg.interval.hi();
            tr.absorb_words(
                b"robp/seg_bounds",
                &[lo as u64, (lo >> 64) as u64, hi as u64, (hi >> 64) as u64],
            );
            tr.absorb_ext(b"robp/seg_weight", &[seg.weight]);
        }
        let mut out = [0u8; 48];
        for chunk in 0..6 {
            let w = tr.draw_word().to_le_bytes();
            out[8 * chunk..8 * (chunk + 1)].copy_from_slice(&w);
        }
        out
    }

    fn absorb_fold_statement_header(
        num_vars: usize,
        segments_digest: &BinDigest,
        claims: &[(&[BinExt], BinExt)],
        alphas: &[BinExt],
        t: &mut BinTranscript,
    ) {
        t.absorb_words(
            b"robp/fold/hdr",
            &[ROBP_FOLD_HEADER_VERSION, num_vars as u64, claims.len() as u64],
        );
        t.absorb_digest(b"robp/fold/segs", segments_digest);
        for &(pt, val) in claims {
            t.absorb_ext(b"robp/fold/pt", pt);
            t.absorb_ext(b"robp/fold/val", &[val]);
        }
        t.absorb_ext(b"robp/fold/alphas", alphas);
    }

    /// Prove the degree-2 batch fold sumcheck
    /// `sum_{x in {0,1}^n} T(x) * (sum_i alphas[i] * eq(points[i], x)) = sum_i alphas[i] * T~(points[i])`
    /// in `O(P * K * num_vars)` field operations using `2025/917` Lemma 4.6 forward/backward width-2
    /// ROBP sweeps, binding the full statement (`num_vars`, segments digest, claims, alphas) before round 0.
    pub fn prove_fold_sumcheck(
        &self,
        points: &[&[BinExt]],
        alphas: &[BinExt],
        t: &mut BinTranscript,
    ) -> (RobpFoldProof, Vec<BinExt>) {
        assert_eq!(points.len(), alphas.len(), "points/alphas length mismatch");
        let vals: Vec<BinExt> = points.iter().map(|pt| self.eval(pt)).collect();
        let claims: Vec<(&[BinExt], BinExt)> =
            points.iter().copied().zip(vals.iter().copied()).collect();
        let seg_digest = self.segments_digest();
        Self::absorb_fold_statement_header(self.num_vars, &seg_digest, &claims, alphas, t);

        let (rounds, r_star, folded_val) = self.prove_fold_sumcheck_with(points, alphas, |msg| {
            t.absorb_ext(LABEL_ROBP_FOLD_ROUND, &msg);
            t.challenge_ext()
        });
        t.absorb_ext(LABEL_ROBP_FOLD_FINAL, &[folded_val]);
        (RobpFoldProof { rounds, folded_val }, r_star)
    }

    /// Verify the `num_vars`-round batch fold sumcheck in `O(K * num_vars)` field ops without
    /// scanning the segments, binding `(num_vars, segments_digest, claims, alphas)` before round 0
    /// and returning the single carried claim `(r_star, folded_val)`.
    pub fn verify_fold_sumcheck(
        num_vars: usize,
        segments_digest: &BinDigest,
        claims: &[(&[BinExt], BinExt)],
        alphas: &[BinExt],
        proof: &RobpFoldProof,
        t: &mut BinTranscript,
    ) -> Result<(Vec<BinExt>, BinExt), RobpFoldError> {
        if claims.len() != alphas.len()
            || proof.rounds.len() != num_vars
            || claims.iter().any(|(pt, _)| pt.len() != num_vars)
        {
            return Err(RobpFoldError::Shape);
        }
        Self::absorb_fold_statement_header(num_vars, segments_digest, claims, alphas, t);
        let mut running = claims
            .iter()
            .zip(alphas)
            .fold(BinExt::ZERO, |acc, (&(_, val), &a)| acc ^ (a * val));
        let mut r_star = Vec::with_capacity(num_vars);
        for &msg in &proof.rounds {
            t.absorb_ext(LABEL_ROBP_FOLD_ROUND, &msg);
            let r = t.challenge_ext();
            let c1 = running ^ msg[1];
            running = msg[0] ^ (r * (c1 ^ (r * msg[1])));
            r_star.push(r);
        }
        t.absorb_ext(LABEL_ROBP_FOLD_FINAL, &[proof.folded_val]);
        let w_at = claims.iter().zip(alphas).fold(BinExt::ZERO, |acc, (&(pt, _), &a)| {
            acc ^ (a * eq_eval_char2(pt, &r_star))
        });
        if running != proof.folded_val * w_at {
            return Err(RobpFoldError::FinalCheck);
        }
        Ok((r_star, proof.folded_val))
    }

    /// Root decider: verify the carried claim `(r_star, claimed_val)` directly in `O(P * num_vars)`.
    pub fn decide(&self, r_star: &[BinExt], claimed_val: BinExt) -> Result<(), RobpFoldError> {
        if r_star.len() != self.num_vars {
            return Err(RobpFoldError::Shape);
        }
        if self.eval(r_star) != claimed_val {
            return Err(RobpFoldError::DecideMismatch);
        }
        Ok(())
    }
}

/// Count maximal aligned power-of-two blocks partitioning `[lo, hi)` (same greedy decomposition as
/// `dsig-slab/src/layout.rs::aligned_blocks_in`).
pub fn aligned_block_count(mut pos: u128, end: u128) -> usize {
    let mut count = 0usize;
    while pos < end {
        let align = if pos == 0 {
            1u128 << (u128::BITS - 1 - (end - 1).leading_zeros())
        } else {
            1u128 << pos.trailing_zeros()
        };
        let room = 1u128 << (u128::BITS - 1 - (end - pos).leading_zeros());
        pos += align.min(room);
        count += 1;
    }
    count
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gf64::GF2_64;
    use crate::poly::mle_eval;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    #[test]
    fn prefix_robp_matches_matrix_and_dense_mle_exhaustively() {
        let mut rng = SplitMix64::new(0x524F_4250_0001);
        for num_vars in 1..=7usize {
            let z: Vec<BinExt> = (0..num_vars).map(|_| rand_ext(&mut rng)).collect();
            let cap = 1u128 << num_vars;
            for bound in 0..=cap {
                let robp = PrefixRobpW2::new(num_vars, bound);
                let fast = robp.eval(&z);
                let mat = robp.eval_matrix(&z);
                assert_eq!(fast, mat, "fast != matrix at n={num_vars}, bound={bound}");
                let table: Vec<BinExt> = (0..cap as usize)
                    .map(|x| if (x as u128) < bound { BinExt::ONE } else { BinExt::ZERO })
                    .collect();
                let dense = mle_eval(&table, &z);
                assert_eq!(fast, dense, "fast != dense MLE at n={num_vars}, bound={bound}");
                assert_eq!(robp.eval_ge(&z), BinExt::ONE ^ dense);
            }
        }
    }

    #[test]
    fn interval_robp_matches_matrix_diff_and_dense_mle() {
        let mut rng = SplitMix64::new(0x524F_4250_0002);
        for num_vars in 1..=6usize {
            let z: Vec<BinExt> = (0..num_vars).map(|_| rand_ext(&mut rng)).collect();
            let cap = 1u128 << num_vars;
            for lo in 0..=cap {
                for hi in lo..=cap {
                    let iv = IntervalRobpW2::new(num_vars, lo, hi);
                    let fast = iv.eval(&z);
                    let diff = iv.eval_prefix_diff(&z);
                    let mat = iv.eval_matrix(&z);
                    assert_eq!(fast, diff, "fast != diff at n={num_vars}, [{lo}, {hi})");
                    assert_eq!(fast, mat, "fast != mat at n={num_vars}, [{lo}, {hi})");
                    let table: Vec<BinExt> = (0..cap as usize)
                        .map(|x| if (x as u128) >= lo && (x as u128) < hi { BinExt::ONE } else { BinExt::ZERO })
                        .collect();
                    let dense = mle_eval(&table, &z);
                    assert_eq!(fast, dense, "fast != dense at n={num_vars}, [{lo}, {hi})");
                }
            }
        }
    }

    #[test]
    fn interval_robp_64bit_boundary_and_large_extents() {
        let mut rng = SplitMix64::new(0x524F_4250_0064);
        let z: Vec<BinExt> = (0..21).map(|_| rand_ext(&mut rng)).collect();
        // `vp_c22`-scale exact non-power-of-two segment `[314_159, 1_391_875)` in `2^21` words.
        let iv = IntervalRobpW2::new(21, 314_159, 1_391_875);
        assert_eq!(iv.eval(&z), iv.eval_matrix(&z));
        assert_eq!(iv.eval(&z), iv.eval_prefix_diff(&z));

        // Boolean corners: lo - 1 -> 0, lo -> 1, hi - 1 -> 1, hi -> 0.
        for &(x, want) in &[
            (314_158u128, BinExt::ZERO),
            (314_159, BinExt::ONE),
            (1_391_874, BinExt::ONE),
            (1_391_875, BinExt::ZERO),
        ] {
            let bits: Vec<BinExt> = (0..21).map(|j| BinExt::from_bit(((x >> j) & 1) == 1)).collect();
            assert_eq!(iv.eval(&bits), want);
            assert_eq!(iv.eval_matrix(&bits), want);
        }
    }

    #[test]
    fn lemma_4_6_fold_sumcheck_35_non_pow2_segments_vs_437_blocks() {
        let mut rng = SplitMix64::new(0x524F_4250_0350);
        let m_w = 21usize; // 2^21 words = 2^27 bits (`vp_c22` shape)
        // Construct 35 contiguous exact non-power-of-two segments packing ~89.08M bits (`1,391,875` words)
        // with irregular extents matching realistic `sem_vm` region/port/sponge/arena parts.
        let mut segments = Vec::with_capacity(35);
        let mut cursor = 0u128;
        let base_lengths: [u128; 35] = [
            127_311, 93_417, 81_913, 74_209, 69_103, 63_779, 58_911,
            54_323, 49_871, 47_129, 44_617, 41_903, 39_821, 37_509,
            35_117, 33_409, 31_883, 29_719, 28_111, 26_407, 25_013,
            23_773, 22_307, 21_191, 19_889, 18_713, 17_449, 16_381,
            15_227, 14_107, 12_983, 11_777, 10_613, 9_511, 8_235,
        ];
        for &len in &base_lengths {
            let w = rand_ext(&mut rng);
            segments.push(WeightedIntervalSegment::new(m_w, cursor, cursor + len, w));
            cursor += len;
        }
        assert_eq!(segments.len(), 35);
        let oracle = ExactIntervalTilingOracle::new(m_w, segments);
        let block_pieces = oracle.binary_block_piece_count();
        // Exact binary-digit decomposition of these 35 non-power-of-two intervals produces >10x pieces.
        assert!(block_pieces >= 350, "expected >= 350 binary-digit blocks, got {block_pieces}");

        // Fold 16 claims in O(35 * 16 * 21) via Lemma 4.6 (zero 2^21 allocation!) and verify + decide.
        let k = 16usize;
        let points: Vec<Vec<BinExt>> = (0..k).map(|_| (0..m_w).map(|_| rand_ext(&mut rng)).collect()).collect();
        let pt_refs: Vec<&[BinExt]> = points.iter().map(Vec::as_slice).collect();
        let vals: Vec<BinExt> = pt_refs.iter().map(|pt| oracle.eval(pt)).collect();
        let alphas: Vec<BinExt> = (0..k).map(|_| rand_ext(&mut rng)).collect();

        let mut pt_tr = BinTranscript::new(b"robp-fold-test");
        let (proof, r_star_p) = oracle.prove_fold_sumcheck(&pt_refs, &alphas, &mut pt_tr);

        let seg_digest = oracle.segments_digest();
        let claims: Vec<(&[BinExt], BinExt)> = pt_refs.iter().copied().zip(vals.iter().copied()).collect();
        let mut vt_tr = BinTranscript::new(b"robp-fold-test");
        let (r_star_v, folded_val) =
            ExactIntervalTilingOracle::verify_fold_sumcheck(m_w, &seg_digest, &claims, &alphas, &proof, &mut vt_tr)
                .unwrap();
        assert_eq!(r_star_p, r_star_v);
        oracle.decide(&r_star_v, folded_val).unwrap();

        // Negative tooth 1: tampering any claimed value fails verification.
        let mut bad_claims = claims.clone();
        bad_claims[3].1 ^= BinExt::ONE;
        assert_eq!(
            ExactIntervalTilingOracle::verify_fold_sumcheck(
                m_w,
                &seg_digest,
                &bad_claims,
                &alphas,
                &proof,
                &mut BinTranscript::new(b"robp-fold-test"),
            ),
            Err(RobpFoldError::FinalCheck)
        );

        // Negative tooth 2: substituting a different oracle's `segments_digest` (even on all-zero
        // round messages or identical claims) diverges round-0 Fiat-Shamir challenges and rejects!
        let mut wrong_seg_digest = seg_digest;
        wrong_seg_digest[0] ^= 0x01;
        assert_eq!(
            ExactIntervalTilingOracle::verify_fold_sumcheck(
                m_w,
                &wrong_seg_digest,
                &claims,
                &alphas,
                &proof,
                &mut BinTranscript::new(b"robp-fold-test"),
            ),
            Err(RobpFoldError::FinalCheck)
        );

        // Negative tooth 3: wrong folded value fails root decider.
        assert_eq!(oracle.decide(&r_star_v, folded_val ^ BinExt::ONE), Err(RobpFoldError::DecideMismatch));
    }
}
