//! The exact-l2 tail of the [`crate::lab`] commit-and-fold: the last `folds` folds keep the folded
//! witness undecomposed, and the norm is checked in l2 instead of worst-case l_inf.
//!
//! # Protocol
//!
//! A plan ([`plan`]) fixes, for every round `i`, the block width, the arity, the commitment rank
//! and what happens to the fold output `z_i = sum_b x^(a-1-b) u_b`:
//!
//! * **decomposed** (every round before the tail): as in [`crate::lab::prove`], `u_(i+1)` is the
//!   balanced base-`2^DIGIT_BITS` digits of `z_i`, recommitted;
//! * **raw** (inside the tail): `u_(i+1) = z_i` itself, recommitted;
//! * every tail round opens with a 256-row JL projection `p = Pi u` of its committed input
//!   ([`JlProof`]): the last decomposed witness (or the input witness) for the first tail fold,
//!   the previous raw output for the later ones. The verifier checks `||p||_2^2 <= 256 B^2` over
//!   the integers, where `B` is the honest l2 bound of `u` (the digit bound, or the previous fold's
//!   output bound), and binds
//!   `p` to the witness by [`JL_COPIES`] trace identities `Tr(v_t) = <beta_t, p>`, each batched into
//!   every lane, so a projection other than `Pi u (mod p)` passes with probability below `2^-182`;
//! * **final, l2**: the prover sends `z_K` and the verifier checks `||z_K||_2^2 <= B_K^2` over the
//!   integers, every lane, and the commitment at the round's rank.
//!
//! Every tail fold has arity [`Tail::arity`] (2 by default), because the extraction loss grows with
//! `sum_k ||x||_1^k` over the arity.
//!
//! # Extraction loss of a JL-bounded fold
//!
//! Every tail fold's input `u` is bound by its JL projection, so the modular JL lemma
//! ([BS23, Lemma 2.2], from [GHL21]) gives `||u||_2 <= 16 B_in / sqrt(30)` except with
//! probability `2^-128`. Two openings of the folded commitment, the accepted `z` and
//! `sum_b x^(a-1-b) u_b`, then differ by a vector `w` with `A w = 0` and
//! `||w||_2 <= B_out + (sum_(k<a) ||x||_1^k) * 16 B_in / sqrt(30)` in the coefficient lift
//! (`X^64 + 1`, or `X^71 - 1` for `Phi_71`): the challenge enters only through `||x||_1`, never
//! through `(x - x')^-1`. `Dsig.Crypto.TailExtraction.fold_residual_bound` proves that inequality;
//! [`sis_bound_sq`] computes it, and each JL-bounded round's commitment rank is the least rank at
//! which Module-SIS at that norm meets `params.rs`'s root-Hermite criterion `delta_0 <= 1.0045`.
//!
//! For `Phi_71` the norm is that of coefficient lifts in `Z[X] / (X^71 - 1)`: the lift of a reduced
//! element has the same l2 norm, so the verifier's and the projection's norms are lift norms, and
//! the residual is bounded in the lift, i.e. in the canonical-embedding geometry (which differs from
//! the reduced-coefficient one by up to `1 + sqrt 70`). `sis_rank`'s root-Hermite criterion is
//! applied in that geometry: its lattice volume per dimension is `71^(-1/140)` times the coefficient
//! lattice's, so the coefficient criterion is evaluated at `71^(1/140) beta`
//! ([`TailRing::SIS_GEOMETRY_SQ`]; `phi71_products_are_reductions_of_cyclic_lift_products` checks the
//! lift).
//!
//! The JL lemma itself is cited, not proved here. The rounds before the tail keep the shipped
//! protocol's Vandermonde-relaxed extraction, which is not computed anywhere; the first tail fold's
//! projection gives their last output's digits a proven bound.

use dsig_field::fp::Fp;
use dsig_field::keccak::{DOMAIN_RNG, State, keccak_p12_batch};
use dsig_field::par;
use dsig_field::rng::XofRng;
use dsig_field::transcript::Transcript;

use crate::lab::{Commit, Crs, LabRing, LabradorError, final_width, pack_final, unpack_final};
use crate::ring71::{digit_pow2, fp_from_signed};

/// Rows of every JL projection.
pub const JL_ROWS: usize = 256;
/// Independent batches binding a projection to its witness. Each batch is one `F_p` equation
/// `<beta_t, Pi u - p> = 0` with `beta_t` drawn after `p`; a projection that is not `Pi u (mod p)`
/// passes all of them with probability `p^-JL_COPIES < 2^-182`.
pub const JL_COPIES: usize = 3;
/// Most rounds a plan may have.
const MAX_ROUNDS: usize = 16;
/// Widest signed field of a projection or an l2-checked final coefficient on the wire.
pub const WIDE_MAX_BITS: u32 = 64;

/// What the tail needs from a ring beyond [`LabRing`].
pub trait TailRing: LabRing {
    /// Largest l1 norm of a fold challenge.
    const CHAL_L1: u64;
    /// `(num, den)` with `num / den >= g^2`, where the extraction bound is a norm in a geometry whose
    /// lattice volume per dimension is `1 / g` times the coefficient lattice's: the coefficient
    /// criterion is then applied at `g beta`. `(1, 1)` for `X^64 + 1` (coefficient lifts are the
    /// coefficients). For `Phi_71` the bound is on lifts in `Z[X] / (X^71 - 1)`, i.e. the projection
    /// of the canonical embedding onto the trace-zero hyperplane, where `Z[zeta_71]` has volume
    /// `71^(-1/2)` per element: `g = 71^(1/140)`, `g^2 = 71^(1/70) < 1.0629`.
    const SIS_GEOMETRY_SQ: (u128, u128);
    /// Honest growth of one fold of the given arity: the prover's `||z||_2^2` is at most this
    /// times the input's, with margin over the measured `max_k E ||x^k||^2`. Only completeness
    /// depends on it; `None` for arities the ring does not support in the tail.
    fn growth_sq(arity: usize) -> Option<u128>;
    /// `Tr_{R / F_p}(self)`.
    fn trace(&self) -> Fp;
    /// The element `c` with `Tr(c s) = sum_k w_k s_k` for every `s` (`s_k` its coefficients).
    fn coeff_dual(w: &[Fp]) -> Self;
}

/// The tail of a plan. `folds = 0` is the shipped protocol of [`crate::lab`], unchanged.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tail {
    /// Folds whose output is not decomposed (the last of them is sent and checked in l2).
    pub folds: usize,
    /// Arity of every tail fold.
    pub arity: usize,
}

impl Tail {
    pub const SHIPPED: Self = Self { folds: 0, arity: 0 };

    pub const fn l2(folds: usize) -> Self {
        Self { folds, arity: 2 }
    }
}

/// What becomes of a round's fold output.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Output {
    /// Balanced digits, recommitted.
    Decompose,
    /// Recommitted as is; the next round carries a JL projection.
    Raw,
    /// Sent; `||z||_inf <= FINAL_MAX_ABS` (the shipped check).
    FinalInf,
    /// Sent; `||z||_2^2 <= bound_sq`.
    FinalL2 { bound_sq: u128 },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RoundPlan {
    /// Block width.
    pub bw: usize,
    pub arity: usize,
    /// Rank of this round's input block commitments.
    pub rank: usize,
    /// `Some(B^2)` if the input is a raw fold output bound by a JL projection against `B`.
    pub jl_bound_sq: Option<u128>,
    pub out: Output,
    /// Honest l2 bound (squared) on the fold output, for raw and l2-final outputs.
    pub out_bound_sq: Option<u128>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TailError {
    Shape,
    LinearLane,
    AjtaiCommitment,
    /// The shipped final check: some `|z| > FINAL_MAX_ABS`.
    NormBound,
    /// `||z_final||_2^2` above the plan's bound.
    FinalL2Bound,
    /// `||p||_2^2 > 256 B^2` for a JL projection.
    JlProjectionBound,
    /// `Tr(v) != sum_j beta_j p_j`: the sent trace element does not match the projection.
    JlTraceMismatch,
}

/// The honest prover exceeded a bound of the plan: a completeness failure, reported rather than
/// sent as a proof that would be rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProveError {
    JlProjection { round: usize },
    FinalL2 { norm_sq: u128, bound_sq: u128 },
    FinalWidth,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct JlProof<R: LabRing> {
    /// `Pi u` over the integers, one width byte then [`JL_ROWS`] signed fields.
    pub projection: Vec<u8>,
    /// `v_t = <l_JL,t, u>` for each of the [`JL_COPIES`] batches, whose traces the verifier checks
    /// against `sum_j beta_(t,j) p_j`.
    pub trace_elems: Vec<R>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TailRound<R: LabRing> {
    pub jl: Option<JlProof<R>>,
    /// `[lane][d]`, `d` over `-(a-1)..=(a-1)` without `0`.
    pub cross: Vec<Vec<R>>,
    pub next_blocks: Option<Vec<Commit<R>>>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TailProof<R: LabRing> {
    pub initial_blocks: Vec<Commit<R>>,
    pub rounds: Vec<TailRound<R>>,
    /// Width byte, then every coefficient of the final witness.
    pub final_witness: Vec<u8>,
}

impl<R: LabRing> TailProof<R> {
    pub fn wire_bytes(&self) -> usize {
        let commit_rings: usize = self.initial_blocks.iter().map(Vec::len).sum::<usize>()
            + self.rounds.iter().filter_map(|r| r.next_blocks.as_ref()).flatten().map(Vec::len).sum::<usize>();
        let cross: usize = self.rounds.iter().map(|r| r.cross.iter().map(Vec::len).sum::<usize>()).sum();
        let jl: usize = self.rounds.iter().filter_map(|r| r.jl.as_ref()).map(|j| j.projection.len() + j.trace_elems.len() * R::WIRE_BYTES).sum();
        (commit_rings + cross) * R::WIRE_BYTES + jl + self.final_witness.len()
    }
}

// ---------------------------------------------------------------------------------------------
// Integer bounds.

/// `ceil(sqrt(x))`.
pub fn ceil_sqrt(x: u128) -> u128 {
    let r = x.isqrt();
    if r * r == x { r } else { r + 1 }
}

/// `ceil(log2(x))` for `x >= 1`.
fn ceil_log2(x: u128) -> u32 {
    if x <= 1 { 0 } else { 128 - (x - 1).leading_zeros() }
}

/// `sum_(k < arity) L^k`: the l1 weight of the fold's challenge powers.
pub fn chal_weight(l1: u64, arity: usize) -> Option<u128> {
    let mut acc = 0u128;
    let mut pow = 1u128;
    for _ in 0..arity {
        acc = acc.checked_add(pow)?;
        pow = pow.checked_mul(l1 as u128)?;
    }
    Some(acc)
}

/// `ceil(256 b_sq / 30)`: the squared norm the modular JL lemma concludes for a witness whose
/// projection passed `||p||^2 <= 256 b_sq`.
pub fn jl_proven_sq(b_sq: u128) -> Option<u128> {
    Some(b_sq.checked_mul(256)?.div_ceil(30))
}

/// Squared Module-SIS norm the extractor needs for a JL-bounded fold: an upper bound on
/// `(Z + chal_weight * 16 B_in / sqrt(30))^2`, where `Z^2 = z_sq` is what the verifier proves about
/// the accepted fold output (the final l2 bound, or [`jl_proven_sq`] of the next projection's bound
/// for a raw output) and `B_in^2 = in_sq` is this round's projection bound.
pub fn sis_bound_sq(z_sq: u128, in_sq: u128, weight: u128) -> Option<u128> {
    let b_out = ceil_sqrt(z_sq);
    let b_in = ceil_sqrt(jl_proven_sq(in_sq)?);
    let beta = b_out.checked_add(weight.checked_mul(b_in)?)?;
    beta.checked_mul(beta)
}

/// Least rank `k >= base` at which Module-SIS of norm `sqrt(beta_sq)` over degree `deg` meets
/// `2^((log2 beta)^2 / (4 k deg log2 q)) <= 1.0045`, with `log2 q >= 60.98` and
/// `log2 1.0045 >= 0.0064775`, and `log2 beta` rounded up to a half bit: never below the rank the
/// real-valued criterion asks for.
pub fn sis_rank(beta_sq: u128, deg: usize, base: usize) -> usize {
    let lb2 = ceil_log2(beta_sq.max(1)) as u128;
    let num = lb2 * lb2 * 100 * 10_000_000;
    let den = 16 * deg as u128 * 6098 * 64_775;
    (num.div_ceil(den) as usize).max(base)
}

/// `beta_sq` times [`TailRing::SIS_GEOMETRY_SQ`], rounded up: the norm at which `sis_rank`'s
/// coefficient-lattice criterion is applied.
pub fn geometry_scaled<R: TailRing>(beta_sq: u128) -> Option<u128> {
    let (num, den) = R::SIS_GEOMETRY_SQ;
    Some(beta_sq.checked_mul(num)?.div_ceil(den))
}

/// `(2^(DIGIT_BITS-1))^2 * DEG * len`: the l2 bound of `len` elements of balanced digits.
fn digit_bound_sq<R: LabRing>(len: usize) -> u128 {
    let half = 1u128 << (R::DIGIT_BITS - 1);
    half * half * R::DEG as u128 * len as u128
}

// ---------------------------------------------------------------------------------------------
// Plans.

fn shipped_plan<R: LabRing>(n0: usize) -> Vec<RoundPlan> {
    let widths = crate::lab::schedule::<R>(n0);
    let last = widths.len() - 1;
    widths
        .iter()
        .enumerate()
        .map(|(i, &bw)| RoundPlan {
            bw,
            arity: R::ARITY,
            rank: R::RANK,
            jl_bound_sq: None,
            out: if i == last { Output::FinalInf } else { Output::Decompose },
            out_bound_sq: None,
        })
        .collect()
}

/// The plan with `k` rounds, or `None` if a bound overflows the encodings.
fn plan_with_rounds<R: TailRing>(n0: usize, tail: Tail, k: usize) -> Option<Vec<RoundPlan>> {
    let first_tail = k.saturating_sub(tail.folds);
    let mut out = Vec::with_capacity(k);
    let mut n = n0.max(1);
    let mut prev_out: Option<u128> = None;
    for i in 0..k {
        let is_tail = i >= first_tail;
        let arity = if is_tail { tail.arity } else { R::ARITY };
        let bw = n.div_ceil(arity);
        let (rank, jl_bound_sq, out_bound_sq) = if is_tail {
            // Every tail fold's input carries a projection: the first against the digit bound its
            // decomposed (or input) witness meets honestly, the later ones against the previous
            // fold's output bound.
            let in_sq = match prev_out {
                Some(b) => b,
                None => digit_bound_sq::<R>(arity * bw),
            };
            let out_sq = in_sq.checked_mul(R::growth_sq(arity)?)?;
            // Every proven bound (16 B / sqrt 30 < 2^59.55) stays below p / 2 (2^59.99, a margin of
            // 0.44 bits; 2^117 would not), so a bounded vector has one centered lift, and every
            // honest coefficient fits the wire.
            if out_sq >= 1u128 << 116 || in_sq >= 1u128 << 116 {
                return None;
            }
            // What the verifier proves about this fold's output: its l2 bound if it is sent,
            // otherwise the JL conclusion of the next round's projection.
            let z_sq = if i + 1 == k { out_sq } else { jl_proven_sq(out_sq)? };
            let beta_sq = sis_bound_sq(z_sq, in_sq, chal_weight(R::CHAL_L1, arity)?)?;
            let rank = sis_rank(geometry_scaled::<R>(beta_sq)?, R::DEG, R::RANK);
            (rank, Some(in_sq), Some(out_sq))
        } else {
            (R::RANK, None, None)
        };
        let output = match (i + 1 == k, is_tail) {
            (true, true) => Output::FinalL2 { bound_sq: out_bound_sq.expect("tail rounds carry a bound") },
            (true, false) => Output::FinalInf,
            (false, true) => Output::Raw,
            (false, false) => Output::Decompose,
        };
        out.push(RoundPlan { bw, arity, rank, jl_bound_sq, out: output, out_bound_sq });
        prev_out = out_bound_sq;
        n = if is_tail { bw } else { R::LIMBS * bw };
    }
    Some(out)
}

/// Estimated proof bytes of a plan, for choosing the round count: the exact commitment, cross-term
/// and projection counts, and the final witness priced at `log2(B_K / sqrt(coefficients)) + 2` bits.
fn estimate_bytes<R: TailRing>(plan: &[RoundPlan]) -> u128 {
    let mut rings = 0u128;
    let mut bytes = 0u128;
    for (i, rp) in plan.iter().enumerate() {
        if i == 0 {
            rings += (rp.arity * rp.rank) as u128;
        }
        if let Some(next) = plan.get(i + 1) {
            rings += (next.arity * next.rank) as u128;
        }
        rings += (R::LANES * (2 * rp.arity - 2)) as u128;
        if let Some(b) = rp.jl_bound_sq {
            let bits = ceil_log2(256 * b).div_ceil(2) + 1;
            bytes += 1 + (JL_ROWS as u128 * bits as u128).div_ceil(8) + (JL_COPIES * R::WIRE_BYTES) as u128;
        }
    }
    let last = plan.last().expect("plans are never empty");
    let coeffs = (last.bw * R::DEG) as u128;
    let bits = match last.out {
        Output::FinalL2 { bound_sq } => ceil_log2(bound_sq / coeffs).div_ceil(2) + 2,
        _ => final_width(R::FINAL_MAX_ABS as u64),
    };
    rings * R::WIRE_BYTES as u128 + bytes + (coeffs * bits as u128).div_ceil(8)
}

/// The round plan for an input witness of `n0` elements: the shipped schedule for
/// [`Tail::SHIPPED`]; otherwise the round count with the fewest estimated bytes. `None` if no
/// round count keeps every bound inside the encodings, or the tail arity is unsupported.
pub fn plan<R: TailRing>(n0: usize, tail: Tail) -> Option<Vec<RoundPlan>> {
    if tail.folds == 0 {
        return Some(shipped_plan::<R>(n0));
    }
    if tail.arity < 2 {
        return None;
    }
    (1..=MAX_ROUNDS)
        .filter_map(|k| plan_with_rounds::<R>(n0, tail, k))
        .min_by_key(|p| (estimate_bytes::<R>(p), p.len()))
}

/// Commitment rows a CRS must have for the plan of `n0` elements.
pub fn crs_rows<R: TailRing>(n0: usize, tail: Tail) -> usize {
    plan::<R>(n0, tail).map_or(R::RANK, |p| p.iter().map(|r| r.rank).max().unwrap_or(R::RANK))
}

/// Block width a CRS must cover for the plan of `n0` elements (tail folds of arity 2 have wider
/// blocks than the ring's arity gives).
pub fn crs_width<R: TailRing>(n0: usize, tail: Tail) -> usize {
    plan::<R>(n0, tail).map_or(n0.div_ceil(R::ARITY), |p| p.iter().map(|r| r.bw).max().unwrap_or(1))
}

/// A CRS with `rows` commitment rows; its first `R::RANK` rows are [`Crs::setup`]'s.
pub fn setup_crs<R: LabRing>(max_block_width: usize, rows: usize, seed: [u8; 32]) -> Crs<R> {
    let mut rng = XofRng::from_seed(seed);
    Crs { mats: (0..rows.max(R::RANK)).map(|_| (0..max_block_width).map(|_| R::random(&mut rng)).collect()).collect() }
}

fn commit_rank<R: LabRing>(crs: &Crs<R>, v: &[R], rank: usize) -> Commit<R> {
    par::map_range(rank, 1, |r| R::dot(&crs.mats[r][..v.len()], v))
}

// ---------------------------------------------------------------------------------------------
// Wide signed packing (up to 62-bit fields).

pub(crate) fn pack_wide(z: &[i64]) -> Option<Vec<u8>> {
    let max_abs = z.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    let width = final_width(max_abs);
    if width > WIDE_MAX_BITS {
        return None;
    }
    let mask = (1u128 << width) - 1;
    let mut out = vec![width as u8];
    let (mut acc, mut n) = (0u128, 0u32);
    for &v in z {
        acc |= ((v as i128 as u128) & mask) << n;
        n += width;
        while n >= 8 {
            out.push(acc as u8);
            acc >>= 8;
            n -= 8;
        }
    }
    if n > 0 {
        out.push(acc as u8);
    }
    Some(out)
}

/// Inverse of [`pack_wide`]: `None` on a wrong length, a nonzero pad bit, a width outside
/// `2..=WIDE_MAX_BITS`, or a width other than the minimal one for the decoded values.
pub(crate) fn unpack_wide(bytes: &[u8], count: usize) -> Option<Vec<i64>> {
    let (&width, body) = bytes.split_first()?;
    let width = width as u32;
    if !(2..=WIDE_MAX_BITS).contains(&width) || body.len() != count.checked_mul(width as usize)?.div_ceil(8) {
        return None;
    }
    let mask = (1u128 << width) - 1;
    let shift = 128 - width;
    let mut out = Vec::with_capacity(count);
    let mut src = body.iter();
    let (mut acc, mut n) = (0u128, 0u32);
    for _ in 0..count {
        while n < width {
            acc |= (*src.next()? as u128) << n;
            n += 8;
        }
        out.push((((acc & mask) << shift) as i128 >> shift) as i64);
        acc >>= width;
        n -= width;
    }
    if acc != 0 || src.next().is_some() {
        return None;
    }
    let max_abs = out.iter().map(|v| v.unsigned_abs()).max().unwrap_or(0);
    (final_width(max_abs) == width).then_some(out)
}

// ---------------------------------------------------------------------------------------------
// Shared steps of prover and verifier.

fn round_label(rnd: usize, lane: usize) -> [u8; 8] {
    let mut out = [0u8; 8];
    out[..4].copy_from_slice(&(rnd as u32).to_le_bytes());
    out[4..].copy_from_slice(&(lane as u32).to_le_bytes());
    out
}

fn absorb_blocks<R: LabRing>(tr: &mut Transcript, blocks: &[Commit<R>]) {
    for c in blocks {
        for e in c {
            tr.absorb(b"lab/blocks", &e.to_wire());
        }
    }
}

fn absorb_cross<R: LabRing>(tr: &mut Transcript, cross: &[Vec<R>]) {
    for lane in cross {
        for e in lane {
            tr.absorb(b"lab/laurent", &e.to_wire());
        }
    }
}

fn absorb_tail(tr: &mut Transcript, tail: Tail) {
    if tail.folds > 0 {
        let mut b = [0u8; 16];
        b[..8].copy_from_slice(&(tail.folds as u64).to_le_bytes());
        b[8..].copy_from_slice(&(tail.arity as u64).to_le_bytes());
        tr.absorb(b"lab/tail", &b);
    }
}

fn powers<R: LabRing>(x: &R, arity: usize) -> Vec<R> {
    let mut p = vec![R::one(); 2 * arity - 1];
    for k in 1..p.len() {
        p[k] = p[k - 1].mul(x);
    }
    p
}

fn fold_linear<R: LabRing>(l: &[R], bw: usize, arity: usize, x_pow: &[R]) -> Vec<R> {
    par::map_range(bw, 64, |k| {
        let col: Vec<R> = (0..arity).map(|a| l[a * bw + k]).collect();
        R::dot(&col, &x_pow[..arity])
    })
}

fn fold_rhs<R: LabRing>(rhs: &R, cross: &[R], arity: usize, x_pow: &[R]) -> R {
    let a = arity as isize;
    let mut out = rhs.mul(&x_pow[arity - 1]);
    let mut idx = 0;
    for d in -(a - 1)..=(a - 1) {
        if d == 0 {
            continue;
        }
        out = out.add(&cross[idx].mul(&x_pow[(a - 1 + d) as usize]));
        idx += 1;
    }
    out
}

fn fold_commitments<R: LabRing>(blocks: &[Commit<R>], arity: usize, rank: usize, x_pow: &[R]) -> Commit<R> {
    let pows: Vec<R> = (0..arity).map(|b| x_pow[arity - 1 - b]).collect();
    (0..rank)
        .map(|r| {
            let col: Vec<R> = blocks.iter().map(|t| t[r]).collect();
            R::dot(&col, &pows)
        })
        .collect()
}

/// Lane over the next witness: position `p * limbs + m` gets
/// `2^(DIGIT_BITS m) (lf[p] + sum_(r < rank) alpha^(r+1) A[r][p])`, with `limbs = 1` for a raw
/// output.
fn batch_into_lane<R: LabRing>(crs: &Crs<R>, lf: &[R], rhs_f: R, t_z: &Commit<R>, alpha: &R, limbs: usize) -> (Vec<R>, R) {
    let rank = t_z.len();
    let mut a_pows = Vec::with_capacity(rank);
    let mut cur = *alpha;
    let mut rhs = rhs_f;
    for t in t_z {
        a_pows.push(cur);
        rhs = rhs.add(&t.mul(&cur));
        cur = cur.mul(alpha);
    }
    let base: Vec<R> = par::map_range(lf.len(), 64, |p| {
        let col: Vec<R> = (0..rank).map(|r| crs.mats[r][p]).collect();
        lf[p].add(&R::dot(&col, &a_pows))
    });
    if limbs == 1 {
        return (base, rhs);
    }
    let radix: Vec<Fp> = (0..limbs).map(|m| Fp::new(1u64 << (R::DIGIT_BITS as usize * m))).collect();
    let mut out = Vec::with_capacity(lf.len() * limbs);
    for b in &base {
        for r in &radix {
            out.push(b.scale_fp(*r));
        }
    }
    (out, rhs)
}

fn decompose<R: LabRing>(e: &R) -> Vec<R> {
    let mut digits = vec![vec![0i64; R::DEG]; R::LIMBS];
    for (k, mut cur) in e.centered().into_iter().enumerate() {
        for d in digits.iter_mut() {
            let (dig, next) = digit_pow2(cur, R::DIGIT_BITS);
            d[k] = dig;
            cur = next;
        }
        assert_eq!(cur, 0, "coefficient exceeds {} digits of 2^{}", R::LIMBS, R::DIGIT_BITS);
    }
    digits.iter().map(|d| R::from_signed(d)).collect()
}

fn cross_terms<R: LabRing>(lane: &[R], u: &[R], bw: usize, arity: usize) -> Vec<R> {
    let a = arity as isize;
    let mut out = Vec::with_capacity(2 * arity - 2);
    for d in -(a - 1)..=(a - 1) {
        if d == 0 {
            continue;
        }
        let mut coeff = R::zero();
        for i in 0..arity {
            let j = i as isize - d;
            if (0..a).contains(&j) {
                let j = j as usize;
                coeff = coeff.add(&R::dot(&lane[i * bw..(i + 1) * bw], &u[j * bw..(j + 1) * bw]));
            }
        }
        out.push(coeff);
    }
    out
}

// ---------------------------------------------------------------------------------------------
// The JL projection.

/// Rate of TurboSHAKE256 in bytes (`17 * 8 = 136`): each `(blk, quad)` permutation directly yields
/// `136` bytes where byte `k` encodes the 4 rows `4*quad .. 4*quad + 4` for coefficient
/// `136 * blk + k` as four packed 2-bit codes (`0 -> +1`, `1 -> -1`, `2, 3 -> 0`).
///
/// Packing 4 rows per byte lets [`JlMatrix::combine_all`] index a 256-entry 4-row LUT directly by
/// `bytes[k]` with zero bit-shifts or masks, while keeping all L1D working buffers under `16 KiB`
/// and using zero heap allocation for the matrix itself.
const JL_BLOCK_WORDS: usize = 17;
const JL_BLOCK_COEFFS: usize = JL_BLOCK_WORDS * 8; // 136 bytes = 136 coefficients per 4-row quad
const JL_QUADS: usize = JL_ROWS / 4; // 64 quads covering all 256 rows

/// Initial TurboSHAKE256 sponge state for `(seed, blk, quad)` (`seed || blk_le32 || quad_le32`,
/// domain `DOMAIN_RNG`, padded to the 136-byte rate).
#[inline]
fn jl_quad_state(seed: &[u64; 4], blk: usize, quad: usize) -> State {
    let mut st = [0u64; 25];
    st[0] = seed[0];
    st[1] = seed[1];
    st[2] = seed[2];
    st[3] = seed[3];
    st[4] = (blk as u64) | ((quad as u64) << 32);
    st[5] = DOMAIN_RNG as u64;
    st[16] = 1u64 << 63;
    st
}

/// Extract the `136` rate bytes of a permuted Keccak state in little-endian lane order.
#[inline(always)]
fn state_rate_bytes(st: &State) -> [u8; JL_BLOCK_COEFFS] {
    let mut out = [0u8; JL_BLOCK_COEFFS];
    for w in 0..JL_BLOCK_WORDS {
        out[8 * w..8 * w + 8].copy_from_slice(&st[w].to_le_bytes());
    }
    out
}

#[repr(align(32))]
#[derive(Clone, Copy)]
struct JlLane4([u64; 4]);

#[cfg(target_arch = "x86_64")]
#[target_feature(enable = "avx2")]
unsafe fn jl_accum_block_avx2(sub: &mut [JlLane4; JL_BLOCK_COEFFS], st: &State, table: &[JlLane4; 256]) {
    use core::arch::x86_64::*;
    let tbl_ptr = table.as_ptr() as *const __m256i;
    let sub_ptr = sub.as_mut_ptr() as *mut __m256i;
    for wi in 0..JL_BLOCK_WORDS {
        let mut word = st[wi];
        let base = wi * 8;
        for bi in 0..8 {
            let idx = (word & 0xff) as usize;
            word >>= 8;
            unsafe {
                let dst = sub_ptr.add(base + bi);
                let cur = _mm256_load_si256(dst);
                let add = _mm256_load_si256(tbl_ptr.add(idx));
                _mm256_store_si256(dst, _mm256_add_epi64(cur, add));
            }
        }
    }
}

#[inline]
fn jl_accum_block_scalar(sub: &mut [JlLane4; JL_BLOCK_COEFFS], st: &State, table: &[JlLane4; 256], n_coeffs: usize) {
    let bytes = state_rate_bytes(st);
    for k in 0..n_coeffs {
        let e = &table[bytes[k] as usize].0;
        let d = &mut sub[k].0;
        d[0] += e[0];
        d[1] += e[1];
        d[2] += e[2];
    }
}

/// `Pi` in `{-1, 0, 1}^(JL_ROWS x coeffs)`, entries `+1` and `-1` with probability `1/4` each,
/// streamed on the fly in `136`-coefficient x `4`-row TurboSHAKE256 tiles using multi-way SIMD
/// [`keccak_p12_batch`].
pub struct JlMatrix {
    coeffs: usize,
    seed: [u64; 4],
}

impl JlMatrix {
    pub fn sample(tr: &mut Transcript, rnd: usize, coeffs: usize) -> Self {
        tr.absorb(b"lab/jl", &round_label(rnd, 0));
        let seed = [tr.next_u64(), tr.next_u64(), tr.next_u64(), tr.next_u64()];
        Self { coeffs, seed }
    }

    /// `Pi[row][t]`.
    pub fn entry(&self, row: usize, t: usize) -> i64 {
        let blk = t / JL_BLOCK_COEFFS;
        let k = t % JL_BLOCK_COEFFS;
        let quad = row / 4;
        let sub = row % 4;
        let mut st = [jl_quad_state(&self.seed, blk, quad)];
        keccak_p12_batch(&mut st);
        let byte = (st[0][k / 8] >> (8 * (k % 8))) as u8;
        match (byte >> (2 * sub)) & 3 {
            0 => 1,
            1 => -1,
            _ => 0,
        }
    }

    /// `Pi s` over the integers, streaming `136`-coefficient tiles in parallel with 8-way SIMD Keccak.
    pub fn project(&self, s: &[i64]) -> Vec<i128> {
        assert_eq!(s.len(), self.coeffs);
        let n_blocks = self.coeffs.div_ceil(JL_BLOCK_COEFFS);
        if n_blocks == 0 {
            return vec![0; JL_ROWS];
        }
        let grain = (n_blocks / (par::threads() * 8)).max(1);
        let totals = par::fold_range(
            n_blocks,
            grain,
            || [0i128; JL_ROWS],
            |mut acc, blk| {
                let c_start = blk * JL_BLOCK_COEFFS;
                let n_coeffs = JL_BLOCK_COEFFS.min(self.coeffs - c_start);
                let s_blk = &s[c_start..c_start + n_coeffs];
                for g in 0..(JL_QUADS / 8) {
                    let q0 = 8 * g;
                    let mut states: [State; 8] =
                        core::array::from_fn(|r| jl_quad_state(&self.seed, blk, q0 + r));
                    keccak_p12_batch(&mut states);
                    for r in 0..8 {
                        let bytes = state_rate_bytes(&states[r]);
                        let row0 = 4 * (q0 + r);
                        let mut p = [0i128; 4];
                        let mut m = [0i128; 4];
                        for k in 0..n_coeffs {
                            let v = s_blk[k] as i128;
                            let b = bytes[k];
                            match b & 3 {
                                0 => p[0] += v,
                                1 => m[0] += v,
                                _ => {}
                            }
                            match (b >> 2) & 3 {
                                0 => p[1] += v,
                                1 => m[1] += v,
                                _ => {}
                            }
                            match (b >> 4) & 3 {
                                0 => p[2] += v,
                                1 => m[2] += v,
                                _ => {}
                            }
                            match (b >> 6) & 3 {
                                0 => p[3] += v,
                                1 => m[3] += v,
                                _ => {}
                            }
                        }
                        for j in 0..4 {
                            acc[row0 + j] += p[j] - m[j];
                        }
                    }
                }
                acc
            },
            |mut a, b| {
                for j in 0..JL_ROWS {
                    a[j] += b[j];
                }
                a
            },
        );
        totals.to_vec()
    }

    /// `w_(c, t) = sum_j beta_(c, j) Pi[j][t]` in `F_p` for every batching vector `c`, streaming
    /// `136`-coefficient tiles in parallel with 8-way SIMD Keccak, 4-row 256-entry byte-indexed
    /// LUTs (`6 KiB`/quad in L1D), and overflow-free `u64` inner accumulators (flushed once per
    /// 8-quad batch since `8 * (p61 - 1) < u64::MAX`).
    pub fn combine_all(&self, betas: &[Vec<Fp>]) -> Vec<Vec<Fp>> {
        assert!(betas.iter().all(|b| b.len() == JL_ROWS));
        let nb = betas.len();
        let n_blocks = self.coeffs.div_ceil(JL_BLOCK_COEFFS);
        if n_blocks == 0 {
            return vec![Vec::new(); nb];
        }
        let grain = (n_blocks / (par::threads() * 8)).max(1);
        if nb == JL_COPIES {
            #[cfg(target_arch = "x86_64")]
            let use_avx2 = std::arch::is_x86_feature_detected!("avx2");

            let sgn = |code: usize, v: Fp| match code {
                0 => v,
                1 => -v,
                _ => Fp::ZERO,
            };
            let lut: Vec<[JlLane4; 256]> = (0..JL_QUADS)
                .map(|q| {
                    let mut tbl = [JlLane4([0u64; 4]); 256];
                    // Precompute the 16 low-pair and 16 high-pair sums, then combine into 256.
                    let mut lo = [[Fp::ZERO; JL_COPIES]; 16];
                    let mut hi = [[Fp::ZERO; JL_COPIES]; 16];
                    for b1 in 0..4 {
                        for b0 in 0..4 {
                            let idx = b0 | (b1 << 2);
                            for c in 0..JL_COPIES {
                                lo[idx][c] = sgn(b0, betas[c][4 * q]) + sgn(b1, betas[c][4 * q + 1]);
                                hi[idx][c] = sgn(b0, betas[c][4 * q + 2]) + sgn(b1, betas[c][4 * q + 3]);
                            }
                        }
                    }
                    for h in 0..16 {
                        for l in 0..16 {
                            let idx = l | (h << 4);
                            for c in 0..JL_COPIES {
                                tbl[idx].0[c] = (lo[l][c] + hi[h][c]).value();
                            }
                        }
                    }
                    tbl
                })
                .collect();

            // `sub (4.3 KiB) + acc (6.5 KiB) + lut[q] (8 KiB) = 18.8 KiB` fits 100% in L1D.
            let blocks: Vec<[[Fp; JL_BLOCK_COEFFS]; JL_COPIES]> = par::map_range(n_blocks, grain, |blk| {
                let c_start = blk * JL_BLOCK_COEFFS;
                let n_coeffs = JL_BLOCK_COEFFS.min(self.coeffs - c_start);
                let mut acc = [[0u128; JL_COPIES]; JL_BLOCK_COEFFS];
                for g in 0..(JL_QUADS / 8) {
                    let q0 = 8 * g;
                    let mut states: [State; 8] =
                        core::array::from_fn(|r| jl_quad_state(&self.seed, blk, q0 + r));
                    keccak_p12_batch(&mut states);
                    // 8 quads per batch: max sum `8 * (p61 - 1) < u64::MAX`, zero overflow.
                    let mut sub = [JlLane4([0u64; 4]); JL_BLOCK_COEFFS];
                    #[cfg(target_arch = "x86_64")]
                    if use_avx2 && n_coeffs == JL_BLOCK_COEFFS {
                        for r in 0..8 {
                            // SAFETY: AVX2 was detected above.
                            unsafe { jl_accum_block_avx2(&mut sub, &states[r], &lut[q0 + r]) };
                        }
                    } else {
                        for r in 0..8 {
                            jl_accum_block_scalar(&mut sub, &states[r], &lut[q0 + r], n_coeffs);
                        }
                    }
                    #[cfg(not(target_arch = "x86_64"))]
                    for r in 0..8 {
                        jl_accum_block_scalar(&mut sub, &states[r], &lut[q0 + r], n_coeffs);
                    }
                    for k in 0..n_coeffs {
                        let s = &sub[k].0;
                        acc[k][0] += s[0] as u128;
                        acc[k][1] += s[1] as u128;
                        acc[k][2] += s[2] as u128;
                    }
                }
                let mut out = [[Fp::ZERO; JL_BLOCK_COEFFS]; JL_COPIES];
                for k in 0..n_coeffs {
                    out[0][k] = Fp::from_u128(acc[k][0]);
                    out[1][k] = Fp::from_u128(acc[k][1]);
                    out[2][k] = Fp::from_u128(acc[k][2]);
                }
                out
            });
            return (0..JL_COPIES)
                .map(|c| {
                    let mut out = Vec::with_capacity(self.coeffs);
                    for (blk, chunk) in blocks.iter().enumerate() {
                        let n = JL_BLOCK_COEFFS.min(self.coeffs - blk * JL_BLOCK_COEFFS);
                        out.extend_from_slice(&chunk[c][..n]);
                    }
                    out
                })
                .collect();
        }
        let blocks: Vec<Vec<Fp>> = par::map_range(n_blocks, grain, |blk| {
            let c_start = blk * JL_BLOCK_COEFFS;
            let n_coeffs = JL_BLOCK_COEFFS.min(self.coeffs - c_start);
            let mut pos = vec![0u128; n_coeffs * nb];
            let mut neg = vec![0u128; n_coeffs * nb];
            for g in 0..(JL_QUADS / 8) {
                let q0 = 8 * g;
                let mut states: [State; 8] =
                    core::array::from_fn(|r| jl_quad_state(&self.seed, blk, q0 + r));
                keccak_p12_batch(&mut states);
                for r in 0..8 {
                    let bytes = state_rate_bytes(&states[r]);
                    let row0 = 4 * (q0 + r);
                    for k in 0..n_coeffs {
                        let b = bytes[k];
                        for sub in 0..4 {
                            let acc = match (b >> (2 * sub)) & 3 {
                                0 => &mut pos,
                                1 => &mut neg,
                                _ => continue,
                            };
                            let j = row0 + sub;
                            for (c, beta) in betas.iter().enumerate() {
                                acc[c * n_coeffs + k] += beta[j].value() as u128;
                            }
                        }
                    }
                }
            }
            (0..n_coeffs * nb).map(|i| Fp::from_u128(pos[i]) - Fp::from_u128(neg[i])).collect()
        });
        (0..nb)
            .map(|c| {
                let mut out = Vec::with_capacity(self.coeffs);
                for (blk, chunk) in blocks.iter().enumerate() {
                    let n = JL_BLOCK_COEFFS.min(self.coeffs - blk * JL_BLOCK_COEFFS);
                    out.extend_from_slice(&chunk[c * n..(c + 1) * n]);
                }
                out
            })
            .collect()
    }

    /// [`JlMatrix::combine_all`] for one batching vector.
    pub fn combine(&self, beta: &[Fp]) -> Vec<Fp> {
        self.combine_all(core::slice::from_ref(&beta.to_vec())).remove(0)
    }
}

fn lane_of_functional<R: TailRing>(w: &[Fp]) -> Vec<R> {
    w.chunks(R::DEG).map(R::coeff_dual).collect()
}

pub(crate) fn norm_sq_i128(p: &[i128]) -> u128 {
    p.iter().fold(0u128, |acc, v| acc.saturating_add(v.unsigned_abs().saturating_mul(v.unsigned_abs())))
}

/// The [`JL_COPIES`] batching vectors, drawn after the projection is absorbed.
fn jl_betas(tr: &mut Transcript, projection: &[u8]) -> Vec<Vec<Fp>> {
    tr.absorb(b"lab/jl-projection", projection);
    (0..JL_COPIES).map(|_| (0..JL_ROWS).map(|_| tr.challenge_fp()).collect()).collect()
}

fn jl_gamma_label(rnd: usize, copy: usize, lane: usize) -> [u8; 8] {
    round_label(rnd, 0x4a4c_0000 + 256 * copy + lane)
}

/// Add `gamma_k l_JL` to lane `k` and `gamma_k v` to its right-hand side, for batch `copy`.
fn fold_jl_into_lanes<R: TailRing>(tr: &mut Transcript, rnd: usize, copy: usize, l_jl: &[R], v: &R, lanes: &mut [Vec<R>], rhs: &mut [R]) {
    tr.absorb(b"lab/jl-trace", &v.to_wire());
    for k in 0..lanes.len() {
        let gamma = R::uniform(tr, &jl_gamma_label(rnd, copy, k));
        for (l, j) in lanes[k].iter_mut().zip(l_jl) {
            *l = l.add(&j.mul(&gamma));
        }
        rhs[k] = rhs[k].add(&v.mul(&gamma));
    }
}

// ---------------------------------------------------------------------------------------------
// Prover and verifier.

/// Prover state after the input witness is committed.
pub struct Committed<R: LabRing> {
    n0: usize,
    tail: Tail,
    u: Vec<R>,
    blocks: Vec<Commit<R>>,
}

impl<R: LabRing> Committed<R> {
    pub fn blocks(&self) -> &[Commit<R>] {
        &self.blocks
    }
}

/// Commit the input witness (every coefficient at most `2^(DIGIT_BITS - 1)`) for the plan of
/// `tail`. With [`Tail::SHIPPED`] this is [`crate::lab::commit`], byte for byte.
pub fn commit<R: TailRing>(crs: &Crs<R>, tr: &mut Transcript, witness: &[R], tail: Tail) -> Committed<R> {
    let n0 = witness.len();
    let p0 = plan::<R>(n0, tail).expect("the tail admits a plan for this witness length")[0];
    let mut u = witness.to_vec();
    u.resize(p0.arity * p0.bw, R::zero());
    let blocks: Vec<Commit<R>> = (0..p0.arity).map(|b| commit_rank(crs, &u[b * p0.bw..(b + 1) * p0.bw], p0.rank)).collect();
    absorb_tail(tr, tail);
    tr.absorb(b"lab/n0", &(n0 as u64).to_le_bytes());
    absorb_blocks(tr, &blocks);
    Committed { n0, tail, u, blocks }
}

/// Verifier counterpart of [`commit`].
pub fn absorb_commit<R: TailRing>(tr: &mut Transcript, n0: usize, tail: Tail, proof: &TailProof<R>) -> Result<(), TailError> {
    let p0 = plan::<R>(n0, tail).ok_or(TailError::Shape)?[0];
    if proof.initial_blocks.len() != p0.arity || proof.initial_blocks.iter().any(|c| c.len() != p0.rank) {
        return Err(TailError::Shape);
    }
    absorb_tail(tr, tail);
    tr.absorb(b"lab/n0", &(n0 as u64).to_le_bytes());
    absorb_blocks(tr, &proof.initial_blocks);
    Ok(())
}

fn centered_flat<R: LabRing>(u: &[R]) -> Vec<i64> {
    u.iter().flat_map(R::centered).collect()
}

pub fn prove<R: TailRing>(
    crs: &Crs<R>,
    tr: &mut Transcript,
    committed: Committed<R>,
    lanes: Vec<Vec<R>>,
    rhs: Vec<R>,
) -> Result<TailProof<R>, ProveError> {
    prove_inner(crs, tr, committed, lanes, rhs, None)
}

/// A cheating prover's JL step in round `round`, for the tests. Each mode passes every trace
/// check and leaves the identity it breaks out of its own lanes, so only the verifier's batching
/// of that identity into the lanes can catch it.
#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(test), allow(dead_code))]
enum JlForgeMode {
    /// Send `p` with `p_0 + shift`, and every trace element shifted to match.
    ShiftProjection { shift: i64 },
    /// Send the true `p`, and batch `copy`'s trace element plus a nonzero trace-zero element.
    TraceZeroOffset { copy: usize },
}

#[derive(Clone, Copy, Debug)]
#[cfg_attr(not(test), allow(dead_code))]
struct JlForge {
    round: usize,
    mode: JlForgeMode,
}

/// `X - X^2`: nonzero, trace zero in both rings (`Tr` reads `c_0` and `sum_k c_k`).
fn trace_zero_offset<R: LabRing>() -> R {
    let mut c = vec![0i64; R::DEG];
    c[1] = 1;
    c[2] = -1;
    R::from_signed(&c)
}

fn prove_inner<R: TailRing>(
    crs: &Crs<R>,
    tr: &mut Transcript,
    committed: Committed<R>,
    mut lanes: Vec<Vec<R>>,
    mut rhs: Vec<R>,
    forge: Option<JlForge>,
) -> Result<TailProof<R>, ProveError> {
    let Committed { n0, tail, mut u, blocks } = committed;
    assert!(lanes.len() == R::LANES && rhs.len() == R::LANES && lanes.iter().all(|l| l.len() == n0));
    let plan = plan::<R>(n0, tail).expect("the tail admits a plan for this witness length");
    let initial_blocks = blocks.clone();
    let mut blocks = blocks;
    let mut rounds = Vec::with_capacity(plan.len());
    for (rnd, rp) in plan.iter().enumerate() {
        let (bw, a) = (rp.bw, rp.arity);
        debug_assert_eq!(u.len(), a * bw);
        for l in lanes.iter_mut() {
            l.resize(a * bw, R::zero());
        }
        let jl = match rp.jl_bound_sq {
            None => None,
            Some(b_sq) => {
                let s = centered_flat(&u);
                let pi = JlMatrix::sample(tr, rnd, s.len());
                let p = pi.project(&s);
                if norm_sq_i128(&p) > b_sq.saturating_mul(256) {
                    return Err(ProveError::JlProjection { round: rnd });
                }
                let mut p64: Vec<i64> = p
                    .iter()
                    .map(|&v| i64::try_from(v).map_err(|_| ProveError::JlProjection { round: rnd }))
                    .collect::<Result<_, _>>()?;
                let forged = forge.filter(|f| f.round == rnd);
                if let Some(JlForge { mode: JlForgeMode::ShiftProjection { shift }, .. }) = forged {
                    p64[0] += shift;
                }
                let projection = pack_wide(&p64).ok_or(ProveError::JlProjection { round: rnd })?;
                let betas = jl_betas(tr, &projection);
                let mut trace_elems = Vec::with_capacity(JL_COPIES);
                // The forging prover leaves the identities out of its own lanes (see `JlForge`).
                let (mut own_lanes, mut own_rhs) = if forged.is_some() { (lanes.clone(), rhs.clone()) } else { (Vec::new(), Vec::new()) };
                let ws = pi.combine_all(&betas);
                for (t, (beta, w)) in betas.iter().zip(&ws).enumerate() {
                    let l_jl = lane_of_functional::<R>(w);
                    let mut v = R::dot(&l_jl, &u);
                    match forged.map(|f| f.mode) {
                        Some(JlForgeMode::ShiftProjection { shift }) => {
                            // Tr(v + c) = Tr(v) + shift beta_0 for the constant c = shift beta_0 / Tr(1).
                            let c = fp_from_signed(shift) * beta[0] * R::one().trace().inverse();
                            v = v.add(&R::one().scale_fp(c));
                            fold_jl_into_lanes(tr, rnd, t, &l_jl, &v, &mut own_lanes, &mut own_rhs);
                        }
                        Some(JlForgeMode::TraceZeroOffset { copy }) if copy == t => {
                            v = v.add(&trace_zero_offset::<R>());
                            fold_jl_into_lanes(tr, rnd, t, &l_jl, &v, &mut own_lanes, &mut own_rhs);
                        }
                        _ => fold_jl_into_lanes(tr, rnd, t, &l_jl, &v, &mut lanes, &mut rhs),
                    }
                    trace_elems.push(v);
                }
                Some(JlProof { projection, trace_elems })
            }
        };
        let cross: Vec<Vec<R>> = lanes.iter().map(|l| cross_terms(l, &u, bw, a)).collect();
        absorb_cross(tr, &cross);
        let x = R::fold_challenge(tr, &round_label(rnd, 0));
        let x_pow = powers(&x, a);
        let z_pows: Vec<R> = (0..a).map(|b| x_pow[a - 1 - b]).collect();
        let z: Vec<R> = par::map_range(bw, 64, |j| {
            let col: Vec<R> = (0..a).map(|b| u[b * bw + j]).collect();
            R::dot(&col, &z_pows)
        });
        let lf: Vec<Vec<R>> = lanes.iter().map(|l| fold_linear(l, bw, a, &x_pow)).collect();
        let rhs_f: Vec<R> = rhs.iter().zip(&cross).map(|(r, c)| fold_rhs(r, c, a, &x_pow)).collect();
        let t_z = fold_commitments(&blocks, a, rp.rank, &x_pow);
        let final_witness = match rp.out {
            Output::FinalInf => Some(pack_final::<R>(&centered_flat(&z)).expect("honest ||z||_inf <= FINAL_MAX_ABS")),
            Output::FinalL2 { bound_sq } => {
                let flat = centered_flat(&z);
                let norm_sq = flat
                    .iter()
                    .fold(0u128, |acc, &v| acc.saturating_add((v as i128 * v as i128) as u128));
                if norm_sq > bound_sq {
                    return Err(ProveError::FinalL2 { norm_sq, bound_sq });
                }
                Some(pack_wide(&flat).ok_or(ProveError::FinalWidth)?)
            }
            Output::Decompose | Output::Raw => None,
        };
        if let Some(final_witness) = final_witness {
            rounds.push(TailRound { jl, cross, next_blocks: None });
            return Ok(TailProof { initial_blocks, rounds, final_witness });
        }
        let next_rp = plan[rnd + 1];
        let (mut next, limbs) = match rp.out {
            Output::Decompose => (z.iter().flat_map(decompose).collect::<Vec<R>>(), R::LIMBS),
            _ => (z, 1),
        };
        next.resize(next_rp.arity * next_rp.bw, R::zero());
        let nbw = next_rp.bw;
        let next_blocks: Vec<Commit<R>> =
            (0..next_rp.arity).map(|b| commit_rank(crs, &next[b * nbw..(b + 1) * nbw], next_rp.rank)).collect();
        absorb_blocks(tr, &next_blocks);
        for k in 0..R::LANES {
            let alpha = R::uniform(tr, &round_label(rnd, k + 1));
            let (l_next, r_next) = batch_into_lane(crs, &lf[k], rhs_f[k], &t_z, &alpha, limbs);
            lanes[k] = l_next;
            rhs[k] = r_next;
        }
        rounds.push(TailRound { jl, cross, next_blocks: Some(next_blocks.clone()) });
        blocks = next_blocks;
        u = next;
    }
    unreachable!("a plan ends in a final round")
}

/// Check the JL projection of round `rnd`'s input and fold its trace identity into the lanes.
fn verify_jl<R: TailRing>(
    tr: &mut Transcript,
    rnd: usize,
    b_sq: u128,
    jl: &JlProof<R>,
    lanes: &mut [Vec<R>],
    rhs: &mut [R],
) -> Result<(), TailError> {
    let coeffs = lanes[0].len() * R::DEG;
    let pi = JlMatrix::sample(tr, rnd, coeffs);
    let p = unpack_wide(&jl.projection, JL_ROWS).ok_or(TailError::Shape)?;
    let p128: Vec<i128> = p.iter().map(|&v| v as i128).collect();
    if norm_sq_i128(&p128) > b_sq.saturating_mul(256) {
        return Err(TailError::JlProjectionBound);
    }
    if jl.trace_elems.len() != JL_COPIES {
        return Err(TailError::Shape);
    }
    let betas = jl_betas(tr, &jl.projection);
    for (beta, v) in betas.iter().zip(&jl.trace_elems) {
        let claimed = p.iter().zip(beta).fold(Fp::ZERO, |acc, (&pj, &bj)| acc + fp_from_signed(pj) * bj);
        if v.trace() != claimed {
            return Err(TailError::JlTraceMismatch);
        }
    }
    let ws = pi.combine_all(&betas);
    for (t, (w, v)) in ws.iter().zip(&jl.trace_elems).enumerate() {
        let l_jl = lane_of_functional::<R>(w);
        fold_jl_into_lanes(tr, rnd, t, &l_jl, v, lanes, rhs);
    }
    Ok(())
}

/// The final round's checks: the norm (l_inf for the shipped check, l2 over the integers for the
/// tail), every lane, and the commitment at the round's rank.
pub fn check_final<R: TailRing>(
    crs: &Crs<R>,
    out: Output,
    lf: &[Vec<R>],
    rhs_f: &[R],
    t_z: &Commit<R>,
    final_witness: &[u8],
) -> Result<(), TailError> {
    let bw = lf[0].len();
    let flat = match out {
        Output::FinalInf => unpack_final::<R>(final_witness, bw).map_err(|e| match e {
            LabradorError::NormBound => TailError::NormBound,
            _ => TailError::Shape,
        })?,
        Output::FinalL2 { bound_sq } => {
            let count = bw.checked_mul(R::DEG).ok_or(TailError::Shape)?;
            let flat = unpack_wide(final_witness, count).ok_or(TailError::Shape)?;
            let norm_sq = flat.iter().fold(0u128, |acc, &v| acc.saturating_add((v as i128 * v as i128) as u128));
            if norm_sq > bound_sq {
                return Err(TailError::FinalL2Bound);
            }
            flat
        }
        Output::Decompose | Output::Raw => return Err(TailError::Shape),
    };
    let z: Vec<R> = flat.chunks(R::DEG).map(R::from_signed).collect();
    for (l, r) in lf.iter().zip(rhs_f) {
        if R::dot(l, &z) != *r {
            return Err(TailError::LinearLane);
        }
    }
    if commit_rank(crs, &z, t_z.len()) != *t_z {
        return Err(TailError::AjtaiCommitment);
    }
    Ok(())
}

/// Verify `proof` after [`absorb_commit`] on the same transcript, with the lanes and right-hand
/// sides bound by the caller (as for [`crate::lab::verify`]).
pub fn verify<R: TailRing>(
    crs: &Crs<R>,
    tr: &mut Transcript,
    tail: Tail,
    mut lanes: Vec<Vec<R>>,
    mut rhs: Vec<R>,
    proof: &TailProof<R>,
) -> Result<(), TailError> {
    if lanes.len() != R::LANES || rhs.len() != R::LANES {
        return Err(TailError::Shape);
    }
    let n0 = lanes[0].len();
    if lanes.iter().any(|l| l.len() != n0) {
        return Err(TailError::Shape);
    }
    let plan = plan::<R>(n0, tail).ok_or(TailError::Shape)?;
    let p0 = plan[0];
    if proof.rounds.len() != plan.len()
        || proof.initial_blocks.len() != p0.arity
        || proof.initial_blocks.iter().any(|c| c.len() != p0.rank)
        || plan.iter().any(|r| r.bw > crs.max_block_width() || r.rank > crs.mats.len())
    {
        return Err(TailError::Shape);
    }
    let mut blocks: &[Commit<R>] = &proof.initial_blocks;
    for (rnd, (step, rp)) in proof.rounds.iter().zip(&plan).enumerate() {
        let (bw, a) = (rp.bw, rp.arity);
        let is_final = rnd + 1 == plan.len();
        let next_shape_ok = match (&step.next_blocks, plan.get(rnd + 1)) {
            (None, None) => true,
            (Some(nb), Some(np)) => nb.len() == np.arity && nb.iter().all(|c| c.len() == np.rank),
            _ => false,
        };
        if step.cross.len() != R::LANES
            || step.cross.iter().any(|c| c.len() != 2 * a - 2)
            || !next_shape_ok
            || step.jl.is_some() != rp.jl_bound_sq.is_some()
        {
            return Err(TailError::Shape);
        }
        for l in lanes.iter_mut() {
            l.resize(a * bw, R::zero());
        }
        if let (Some(jl), Some(b_sq)) = (&step.jl, rp.jl_bound_sq) {
            verify_jl(tr, rnd, b_sq, jl, &mut lanes, &mut rhs)?;
        }
        absorb_cross(tr, &step.cross);
        let x = R::fold_challenge(tr, &round_label(rnd, 0));
        let x_pow = powers(&x, a);
        let lf: Vec<Vec<R>> = lanes.iter().map(|l| fold_linear(l, bw, a, &x_pow)).collect();
        let rhs_f: Vec<R> = rhs.iter().zip(&step.cross).map(|(r, c)| fold_rhs(r, c, a, &x_pow)).collect();
        let t_z = fold_commitments(blocks, a, rp.rank, &x_pow);
        if is_final {
            return check_final(crs, rp.out, &lf, &rhs_f, &t_z, &proof.final_witness);
        }
        let next_blocks = step.next_blocks.as_ref().expect("checked above");
        absorb_blocks(tr, next_blocks);
        let limbs = if rp.out == Output::Decompose { R::LIMBS } else { 1 };
        for k in 0..R::LANES {
            let alpha = R::uniform(tr, &round_label(rnd, k + 1));
            let (l_next, r_next) = batch_into_lane(crs, &lf[k], rhs_f[k], &t_z, &alpha, limbs);
            lanes[k] = l_next;
            rhs[k] = r_next;
        }
        blocks = next_blocks;
    }
    Err(TailError::Shape)
}

// ---------------------------------------------------------------------------------------------
// The two rings.

impl TailRing for crate::lab::Ring71 {
    const CHAL_L1: u64 = 2 * crate::ring71::FOLD_WEIGHT71 as u64;
    const SIS_GEOMETRY_SQ: (u128, u128) = (10_629, 10_000);
    fn growth_sq(arity: usize) -> Option<u128> {
        // Measured max_k E||x^k||^2 (reduced coefficients): 85, 27,560, 6.9e6.
        match arity {
            2 => Some(1 << 8),
            3 => Some(1 << 16),
            4 => Some(1 << 24),
            _ => None,
        }
    }
    /// `Tr(X^0) = 70` and `Tr(X^k) = -1` for `1 <= k <= 69`.
    fn trace(&self) -> Fp {
        let c = self.coeff().0;
        let sum = c.iter().fold(Fp::ZERO, |a, &v| a + v);
        c[0] * Fp::new(71) - sum
    }
    /// The trace dual of `X^i` is `(X^-i - X) / 71`, with `X^-i = X^(71 - i)` and
    /// `X^70 = -(1 + X + .. + X^69)`.
    fn coeff_dual(w: &[Fp]) -> Self {
        use crate::ring71::{DEG71, Ring71Coeff};
        assert_eq!(w.len(), DEG71);
        // Coefficients modulo X^71 - 1 (index 70 is X^70), then reduce X^70.
        let mut lift = [Fp::ZERO; DEG71 + 1];
        let mut total = Fp::ZERO;
        for (i, &wi) in w.iter().enumerate() {
            lift[(71 - i) % 71] += wi;
            total += wi;
        }
        lift[1] -= total;
        let inv71 = Fp::new(71).inverse();
        let top = lift[DEG71];
        let c: [Fp; DEG71] = core::array::from_fn(|k| (lift[k] - top) * inv71);
        crate::lab::Ring71::from_ntt(Ring71Coeff(c).to_ntt()).expect("a reduced element")
    }
}

#[cfg(test)]
impl TailRing for crate::lab_ring64::Ring64 {
    const CHAL_L1: u64 = crate::challenge::FOLD_CHALLENGE_L1 as u64;
    const SIS_GEOMETRY_SQ: (u128, u128) = (1, 1);
    fn growth_sq(arity: usize) -> Option<u128> {
        // E||x^k||^2 = 1, 16, 491, 21,701 (measured; 16 is exact).
        match arity {
            2 => Some(1 << 5),
            3 => Some(1 << 10),
            4 => Some(1 << 16),
            _ => None,
        }
    }
    /// `Tr(X^k) = 64 [k = 0]`.
    fn trace(&self) -> Fp {
        self.coeff().0[0] * Fp::new(64)
    }
    /// The trace dual of `X^i` is `X^-i / 64 = -X^(64 - i) / 64` for `i >= 1`.
    fn coeff_dual(w: &[Fp]) -> Self {
        use crate::ring64::{RING_DIM, Ring64Coeff};
        assert_eq!(w.len(), RING_DIM);
        let inv64 = Fp::new(64).inverse();
        let mut c = [Fp::ZERO; RING_DIM];
        c[0] = w[0] * inv64;
        for i in 1..RING_DIM {
            c[RING_DIM - i] = -(w[i] * inv64);
        }
        Self(Ring64Coeff(c).to_ntt())
    }
}

#[cfg(test)]
mod tests {
    use dsig_field::rng::SplitMix64;

    use super::*;
    use crate::lab::{self, Ring71};
    use crate::lab_ring64::Ring64;

    struct Instance<R: LabRing> {
        crs: Crs<R>,
        witness: Vec<R>,
        lanes: Vec<Vec<R>>,
        rhs: Vec<R>,
    }

    fn short<R: LabRing>(rng: &mut SplitMix64, bound: i64) -> R {
        let c: Vec<i64> = (0..R::DEG).map(|_| (rng.next_u64() % (2 * bound as u64 + 1)) as i64 - bound).collect();
        R::from_signed(&c)
    }

    fn instance<R: TailRing>(n0: usize, tail: Tail, seed: u64, witness: Option<Vec<R>>) -> Instance<R> {
        let mut rng = SplitMix64::new(seed);
        let bound = 1i64 << (R::DIGIT_BITS - 1);
        let witness = witness.unwrap_or_else(|| (0..n0).map(|_| short(&mut rng, bound)).collect());
        let crs = setup_crs(crs_width::<R>(n0, tail).max(1), crs_rows::<R>(n0, tail), [seed as u8; 32]);
        let mut xrng = XofRng::from_seed([seed as u8 ^ 0x5a; 32]);
        let lanes: Vec<Vec<R>> = (0..R::LANES).map(|_| (0..n0).map(|_| R::random(&mut xrng)).collect()).collect();
        let rhs = lanes.iter().map(|l| R::dot(l, &witness)).collect();
        Instance { crs, witness, lanes, rhs }
    }

    fn run<R: TailRing>(inst: &Instance<R>, tail: Tail, forge: Option<JlForge>) -> TailProof<R> {
        let mut tr = Transcript::new(b"tail-test");
        let c = commit(&inst.crs, &mut tr, &inst.witness, tail);
        prove_inner(&inst.crs, &mut tr, c, inst.lanes.clone(), inst.rhs.clone(), forge).expect("honest prover within the plan")
    }

    fn check<R: TailRing>(inst: &Instance<R>, tail: Tail, rhs: &[R], proof: &TailProof<R>) -> Result<(), TailError> {
        let mut tr = Transcript::new(b"tail-test");
        absorb_commit(&mut tr, inst.lanes[0].len(), tail, proof)?;
        verify(&inst.crs, &mut tr, tail, inst.lanes.clone(), rhs.to_vec(), proof)
    }

    /// `Tail::SHIPPED` runs `lab.rs`'s protocol: the same transcript and the same proof, byte for
    /// byte, so the shipped path is the tail engine with zero folds.
    #[test]
    fn shipped_tail_is_the_lab_proof_byte_for_byte() {
        for n0 in [5usize, 400, 1300] {
            let inst = instance::<Ring71>(n0, Tail::SHIPPED, n0 as u64, None);
            let ours = run(&inst, Tail::SHIPPED, None);
            let mut tr = Transcript::new(b"tail-test");
            let c = lab::commit(&inst.crs, &mut tr, &inst.witness);
            let theirs = lab::prove(&inst.crs, &mut tr, c, inst.lanes.clone(), inst.rhs.clone());
            assert_eq!(ours.initial_blocks, theirs.initial_blocks);
            assert_eq!(ours.rounds.len(), theirs.rounds.len());
            for (a, b) in ours.rounds.iter().zip(&theirs.rounds) {
                assert!(a.jl.is_none());
                assert_eq!(a.cross, b.cross);
                assert_eq!(a.next_blocks, b.next_blocks);
            }
            assert_eq!(ours.final_witness, theirs.final_witness);
            assert_eq!(ours.wire_bytes(), theirs.wire_bytes());
            check(&inst, Tail::SHIPPED, &inst.rhs, &ours).unwrap();
        }
    }

    fn honest_roundtrip<R: TailRing>(n0: usize, tail: Tail, seed: u64) {
        let inst = instance::<R>(n0, tail, seed, None);
        let proof = run(&inst, tail, None);
        let plan = plan::<R>(n0, tail).unwrap();
        assert_eq!(proof.rounds.len(), plan.len());
        assert!(matches!(plan.last().unwrap().out, Output::FinalL2 { .. }));
        assert_eq!(proof.rounds.iter().filter(|r| r.jl.is_some()).count(), tail.folds.min(plan.len()));
        check(&inst, tail, &inst.rhs, &proof).unwrap();
        let mut bad = inst.rhs.clone();
        bad[0] = bad[0].add(&R::one());
        assert_eq!(check(&inst, tail, &bad, &proof), Err(TailError::LinearLane));
    }

    #[test]
    fn honest_l2_tails_verify_over_phi71() {
        for (n0, folds) in [(5usize, 2usize), (400, 1), (400, 2), (1300, 2), (1300, 3)] {
            honest_roundtrip::<Ring71>(n0, Tail::l2(folds), 11 + n0 as u64);
        }
    }

    #[test]
    fn honest_l2_tails_verify_over_x64() {
        for (n0, folds) in [(7usize, 2usize), (600, 1), (600, 2), (1500, 3), (1500, 4)] {
            honest_roundtrip::<Ring64>(n0, Tail::l2(folds), 21 + n0 as u64);
        }
    }

    /// Witnesses at the edge of the input bound with structure (every coefficient at `+2^(b-1)`;
    /// one element at the bound, the rest zero) stay under every bound of the plan.
    #[test]
    fn structured_witnesses_stay_under_the_plan_bounds() {
        fn go<R: TailRing>(n0: usize, folds: usize) {
            let half = 1i64 << (R::DIGIT_BITS - 1);
            let flat = vec![R::from_signed(&vec![half; R::DEG]); n0];
            let mut one_hot = vec![R::zero(); n0];
            one_hot[n0 / 2] = R::from_signed(&vec![-half; R::DEG]);
            for w in [flat, one_hot] {
                let inst = instance::<R>(n0, Tail::l2(folds), 5, Some(w));
                let proof = run(&inst, Tail::l2(folds), None);
                check(&inst, Tail::l2(folds), &inst.rhs, &proof).unwrap();
            }
        }
        go::<Ring71>(900, 3);
        go::<Ring64>(1200, 4);
    }

    /// The cheating prover of [`JlForge`] sends a projection that is not `Pi u` with a trace element
    /// that passes the trace check, and proves the rest honestly without the JL identity in its
    /// lanes. A verifier that only checked `Tr(v) = <beta, p>` would accept; the identity batched
    /// into the lanes makes the final lane check fail.
    #[test]
    fn rejects_penultimate_jl_projection_mismatch() {
        fn go<R: TailRing>(n0: usize, folds: usize) {
            let tail = Tail::l2(folds);
            let inst = instance::<R>(n0, tail, 3, None);
            let plan = plan::<R>(n0, tail).unwrap();
            let jl_rounds: Vec<usize> = (0..plan.len()).filter(|&r| plan[r].jl_bound_sq.is_some()).collect();
            assert!(jl_rounds.len() >= 2, "the instance exercises more than one projected round");
            for &round in &jl_rounds {
                let forged = run(&inst, tail, Some(JlForge { round, mode: JlForgeMode::ShiftProjection { shift: 1 } }));
                assert_eq!(check(&inst, tail, &inst.rhs, &forged), Err(TailError::LinearLane), "round {round}");
                // Each batch on its own: a trace element off by a trace-zero element in batch `copy`
                // only, the other batches honest and folded. Only that batch's lane fold catches it.
                for copy in 0..JL_COPIES {
                    let forged = run(&inst, tail, Some(JlForge { round, mode: JlForgeMode::TraceZeroOffset { copy } }));
                    assert_eq!(check(&inst, tail, &inst.rhs, &forged), Err(TailError::LinearLane), "round {round} batch {copy}");
                }
            }
            let round = *jl_rounds.last().unwrap();
            // The same projection without the adjusted trace element fails the trace check.
            let honest = run(&inst, tail, None);
            let mut bad = honest.clone();
            let jl = bad.rounds[round].jl.as_mut().unwrap();
            let mut p = unpack_wide(&jl.projection, JL_ROWS).unwrap();
            p[0] += 1;
            jl.projection = pack_wide(&p).unwrap();
            assert_eq!(check(&inst, tail, &inst.rhs, &bad), Err(TailError::JlTraceMismatch));
        }
        go::<Ring71>(1300, 3);
        go::<Ring64>(1500, 3);
    }

    /// `||p||^2 <= 256 B^2` is the only check standing between a long committed witness and the
    /// lanes: a witness above the bound, with its true projection and true trace element, passes
    /// the trace check and is refused by the norm check alone.
    #[test]
    fn rejects_jl_projection_of_a_long_witness() {
        let mut rng = SplitMix64::new(9);
        let n = 6;
        let s: Vec<Ring71> = (0..n).map(|_| short(&mut rng, 1 << 20)).collect();
        let norm_sq: u128 = s.iter().flat_map(|e| e.centered()).map(|v| (v * v) as u128).sum();
        let run_jl = |b_sq: u128| {
            let mut tr = Transcript::new(b"jl");
            let pi = JlMatrix::sample(&mut tr, 0, n * DEG);
            let p: Vec<i64> = pi.project(&s.iter().flat_map(|e| e.centered()).collect::<Vec<_>>()).iter().map(|&v| v as i64).collect();
            let projection = pack_wide(&p).unwrap();
            let trace_elems =
                jl_betas(&mut tr, &projection).iter().map(|beta| Ring71::dot(&lane_of_functional::<Ring71>(&pi.combine(beta)), &s)).collect();
            let proof = JlProof { projection, trace_elems };
            let mut vtr = Transcript::new(b"jl");
            let mut lanes = vec![vec![Ring71::zero(); n]];
            let mut rhs = vec![Ring71::zero()];
            verify_jl(&mut vtr, 0, b_sq, &proof, &mut lanes, &mut rhs)
        };
        const DEG: usize = crate::ring71::DEG71;
        // Honest bound: the projection passes (||Pi s||^2 ~ 128 ||s||^2).
        assert_eq!(run_jl(norm_sq), Ok(()));
        // A bound 2^-4 of the norm: refused, though the trace element is the true one.
        assert_eq!(run_jl(norm_sq / 16), Err(TailError::JlProjectionBound));
    }

    /// The final l2 check is the only one a commitment-consistent, lane-consistent long witness
    /// meets: with zero lanes and `t_z` its own commitment, `z` passes at its exact norm and is
    /// refused one below.
    #[test]
    fn rejects_final_z_over_l2_bound() {
        fn go<R: TailRing>() {
            let crs = setup_crs::<R>(3, R::RANK, [4; 32]);
            let mut rng = SplitMix64::new(4);
            let z: Vec<R> = (0..3).map(|_| short(&mut rng, 1 << 30)).collect();
            let flat: Vec<i64> = z.iter().flat_map(R::centered).collect();
            let norm_sq: u128 = flat.iter().map(|&v| (v as i128 * v as i128) as u128).sum();
            let t_z = commit_rank(&crs, &z, R::RANK);
            let lf = vec![vec![R::zero(); 3]; R::LANES];
            let rhs_f = vec![R::zero(); R::LANES];
            let bytes = pack_wide(&flat).unwrap();
            assert_eq!(check_final(&crs, Output::FinalL2 { bound_sq: norm_sq }, &lf, &rhs_f, &t_z, &bytes), Ok(()));
            assert_eq!(
                check_final(&crs, Output::FinalL2 { bound_sq: norm_sq - 1 }, &lf, &rhs_f, &t_z, &bytes),
                Err(TailError::FinalL2Bound)
            );
        }
        go::<Ring71>();
        go::<Ring64>();
    }

    /// Through the verifier: an honest proof whose final witness is replaced by one above the plan's
    /// bound (still a valid encoding) is refused by the l2 check.
    #[test]
    fn rejects_final_z_over_l2_bound_in_a_proof() {
        let tail = Tail::l2(2);
        let inst = instance::<Ring71>(400, tail, 8, None);
        let proof = run(&inst, tail, None);
        let plan = plan::<Ring71>(400, tail).unwrap();
        let Output::FinalL2 { bound_sq } = plan.last().unwrap().out else { panic!("an l2 final round") };
        let count = plan.last().unwrap().bw * crate::ring71::DEG71;
        let mut z = unpack_wide(&proof.final_witness, count).unwrap();
        z[0] = ceil_sqrt(bound_sq) as i64 + 1;
        let mut bad = proof.clone();
        bad.final_witness = pack_wide(&z).unwrap();
        assert_eq!(check(&inst, tail, &inst.rhs, &bad), Err(TailError::FinalL2Bound));
    }

    /// `Tr(coeff_dual(w) s) = <w, coeffs(s)>`, and the JL lane computes `<beta, Pi s>`.
    #[test]
    fn coefficient_functionals_are_trace_duals() {
        fn go<R: TailRing>() {
            let mut rng = XofRng::from_seed([7; 32]);
            let mut srng = SplitMix64::new(7);
            for _ in 0..4 {
                let w: Vec<Fp> = (0..R::DEG).map(|_| rng.fp()).collect();
                let s: R = short(&mut srng, 1 << 20);
                let want = w.iter().zip(s.centered()).fold(Fp::ZERO, |a, (&wi, si)| a + wi * fp_from_signed(si));
                assert_eq!(R::coeff_dual(&w).mul(&s).trace(), want);
            }
            let s: Vec<R> = (0..3).map(|_| short(&mut srng, 1 << 20)).collect();
            let flat: Vec<i64> = s.iter().flat_map(R::centered).collect();
            let mut tr = Transcript::new(b"dual");
            let pi = JlMatrix::sample(&mut tr, 0, flat.len());
            let p = pi.project(&flat);
            let beta: Vec<Fp> = (0..JL_ROWS).map(|_| rng.fp()).collect();
            let want = p.iter().zip(&beta).fold(Fp::ZERO, |a, (&pj, &bj)| a + fp_from_signed(pj as i64) * bj);
            let l = lane_of_functional::<R>(&pi.combine(&beta));
            assert_eq!(R::dot(&l, &s).trace(), want);
        }
        go::<Ring71>();
        go::<Ring64>();
    }

    /// Every JL-bounded round's rank meets the root-Hermite criterion at its extraction norm under
    /// a floating-point evaluation independent of `sis_rank`'s integer rounding, and one rank fewer
    /// does not (unless the rank is the ring's base rank).
    #[test]
    fn jl_round_ranks_meet_the_root_hermite_criterion() {
        fn go<R: TailRing>(n0: usize, folds: usize) {
            let plan = plan::<R>(n0, Tail::l2(folds)).unwrap();
            for (i, rp) in plan.iter().enumerate() {
                let Some(out_sq) = rp.out_bound_sq else { continue };
                // The verifier's bound on the accepted output: sent and l2-checked, or the JL
                // conclusion 16 B / sqrt 30 of the next round's projection.
                let z = if i + 1 == plan.len() { (out_sq as f64).sqrt() } else { 16.0 * (out_sq as f64 / 30.0).sqrt() };
                let beta = match rp.jl_bound_sq {
                    Some(in_sq) => z + chal_weight(R::CHAL_L1, rp.arity).unwrap() as f64 * 16.0 * (in_sq as f64 / 30.0).sqrt(),
                    None => z,
                };
                let (gn, gd) = R::SIS_GEOMETRY_SQ;
                let beta = beta * (gn as f64 / gd as f64).sqrt();
                let delta = |k: usize| 2f64.powf(beta.log2().powi(2) / (4.0 * k as f64 * R::DEG as f64 * (dsig_field::fp::P as f64).log2()));
                assert!(delta(rp.rank) <= 1.0045, "round {i} rank {} delta {}", rp.rank, delta(rp.rank));
                if rp.rank > R::RANK {
                    assert!(delta(rp.rank - 1) > 1.0045 * 0.99995, "round {i} rank {} is not the least", rp.rank);
                }
            }
        }
        go::<Ring71>(2425, 3);
        go::<Ring64>(6444, 4);
    }

    /// The link from `TailExtraction.lean` to `Phi_71`: the extraction bound is proved for products
    /// of coefficient lifts in `Z[X] / (X^71 - 1)` (a lift puts a 0 at `X^70`, so its l2 norm is the
    /// reduced element's, which is what the verifier and the projection measure). Reducing that
    /// cyclic product (`w_i - w_70`) gives `Ring71`'s product, so the bounded residual lift is a lift of
    /// the Module-SIS solution over `Phi_71`. A wrong lift or reduction convention fails here.
    #[test]
    fn phi71_products_are_reductions_of_cyclic_lift_products() {
        const DEG: usize = crate::ring71::DEG71;
        let mut rng = SplitMix64::new(71);
        for bound in [1i64, 2, 1 << 10, 1 << 20] {
            let x: Ring71 = short(&mut rng, bound);
            let v: Ring71 = short(&mut rng, 1 << 20);
            let (xc, vc) = (x.centered(), v.centered());
            let mut w = [0i128; DEG + 1];
            for i in 0..DEG {
                for j in 0..DEG {
                    w[(i + j) % (DEG + 1)] += xc[i] as i128 * vc[j] as i128;
                }
            }
            let reduced: Vec<i64> = (0..DEG).map(|i| (w[i] - w[DEG]) as i64).collect();
            assert_eq!(Ring71::from_signed(&reduced), x.mul(&v), "bound {bound}");
        }
    }

    /// The word-wise `project` and `combine_all` agree with the entry-by-entry definition, on a
    /// width that is not a multiple of 32, and the entries have the JL distribution's shape
    /// (zero about half the time, `+1` and `-1` about a quarter each).
    #[test]
    fn jl_matrix_fast_paths_match_the_entrywise_definition() {
        let mut tr = Transcript::new(b"jl-ref");
        let coeffs = 32 * 7 + 13;
        let pi = JlMatrix::sample(&mut tr, 3, coeffs);
        let mut rng = SplitMix64::new(13);
        let s: Vec<i64> = (0..coeffs).map(|_| (rng.next_u64() % (1 << 41)) as i64 - (1 << 40)).collect();
        let naive: Vec<i128> = (0..JL_ROWS).map(|j| (0..coeffs).map(|t| pi.entry(j, t) as i128 * s[t] as i128).sum()).collect();
        assert_eq!(pi.project(&s), naive);
        let mut xr = XofRng::from_seed([13; 32]);
        let betas: Vec<Vec<Fp>> = (0..JL_COPIES).map(|_| (0..JL_ROWS).map(|_| xr.fp()).collect()).collect();
        let fast = pi.combine_all(&betas);
        for (c, beta) in betas.iter().enumerate() {
            let want: Vec<Fp> = (0..coeffs)
                .map(|t| (0..JL_ROWS).fold(Fp::ZERO, |a, j| a + fp_from_signed(pi.entry(j, t)) * beta[j]))
                .collect();
            assert_eq!(fast[c], want, "batch {c}");
        }
        let counts = (0..JL_ROWS).flat_map(|j| (0..coeffs).map(move |t| (j, t))).fold([0usize; 3], |mut c, (j, t)| {
            c[(pi.entry(j, t) + 1) as usize] += 1;
            c
        });
        let total = (JL_ROWS * coeffs) as f64;
        assert!((counts[1] as f64 / total - 0.5).abs() < 0.01 && (counts[0] as f64 / total - 0.25).abs() < 0.01, "{counts:?}");
    }

    #[test]
    fn wide_codec_roundtrips_and_rejects_non_minimal_widths() {
        let z = vec![0i64, -1, 5, (1i64 << 50) - 3, -(1i64 << 50)];
        let b = pack_wide(&z).unwrap();
        assert_eq!(unpack_wide(&b, z.len()).unwrap(), z);
        assert!(unpack_wide(&b[..b.len() - 1], z.len()).is_none());
        let small = vec![3i64, -4, 0];
        let mut wide = vec![9u8];
        let mut acc = 0u128;
        for (i, &v) in small.iter().enumerate() {
            acc |= ((v as i128 as u128) & 0x1ff) << (9 * i);
        }
        wide.extend((0..4).map(|i| (acc >> (8 * i)) as u8));
        assert!(unpack_wide(&wide, 3).is_none());
        // 64-bit fields carry i64::MAX; i64::MIN would need 65 bits as a magnitude and is refused.
        assert_eq!(unpack_wide(&pack_wide(&[i64::MAX, -i64::MAX]).unwrap(), 2).unwrap(), vec![i64::MAX, -i64::MAX]);
        assert!(pack_wide(&[i64::MIN]).is_none());
    }
}
