//! Opening sumcheck over `Ext5` (`sumcheck.rs`):
//!
//! Binds variables MSB-first (`x_{m-1}, ..., x_0`, returning little-endian `z* = [z_0, ..., z_{m-1}]`)
//! so every `u`-slice of top bits is a contiguous array of packed 64-bit machine words:
//!
//! * **`ColumnKind::Bit` (`ZeroCheck::FastBool`)**: runs `FastBool` (`ePrint 2026/3264`) unweighted
//!   Booleanity `w(w - 1) = 0` batched with `c_sq w^2 + c_eval W w + w_lambda w` in a **degree-2**
//!   sumcheck (`2` `Ext5`s/round, zero `eq_tau`). Keeps early rounds `0..k` (`k = 8..9` for
//!   `PointEq`, `k = 5..6` for factored/dense linear forms) 100% on packed `u64` words via Gram
//!   popcount matrices, 8-bit LUTs, and `O(S)` `FastBoolSumcheckTrack` contractions before
//!   materializing `w` at length `N / 2^k` (`16x-256x` smaller than `N/2`).
//! * **`ColumnKind::Ternary` (`ZeroCheck::Trit`)**: proves `w(w - 1)(w + 1) = 0` weighted by
//!   `eq(tau, x)` (degree 4, zero wraparound over `Fp61` at all `N`), keeping rounds `0..3` on
//!   packed `(pos_words, neg_words)` via a `3,280`-bucket odd-symmetry 8-trit histogram + packed
//!   trit Gram matrix, fusing round `3` from pairs of patterns, and using Gruen `eq` factoring
//!   with zero-mul MSB halving (`eq[i] += eq[half + i]`) from round `4` onward.
//! * **`ColumnKind::GeneralFp` (`ZeroCheck::None`)**: degree-2 linear-form opening `W(x) w(x)`
//!   with Gruen `PointEq` factoring when opening at a point.

use alloc::boxed::Box;
use alloc::vec;
use alloc::vec::Vec;

use dsig_field::ext5::{EXT_BYTES, Ext5};
use dsig_field::fp::{Fp, reduce122};
use dsig_field::par;
use dsig_field::poly::eq_table;
use dsig_field::sumcheck::reduce_round;
use dsig_field::transcript::WordChannel;

use crate::commit::PackedWitness;
use crate::fastbool::{FASTBOOL_OUT_LEN, FastBoolForward, FastBoolSumcheckTrack};

/// Opening sumcheck round messages:
/// - `Deg2`: `[p(0), p(2)]` per round (`ColumnKind::Bit` via `FastBool`, `ColumnKind::GeneralFp`).
/// - `Deg4`: `[p(0), p(2), p(3), p(4)]` per round (`ColumnKind::Ternary` via `ZeroCheck::Trit`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OpeningSumcheckMsgs {
    Deg2(Vec<[Ext5; 2]>),
    Deg4(Vec<[Ext5; 4]>),
}

impl OpeningSumcheckMsgs {
    pub fn num_rounds(&self) -> usize {
        match self {
            Self::Deg2(v) => v.len(),
            Self::Deg4(v) => v.len(),
        }
    }

    pub fn degree(&self) -> usize {
        match self {
            Self::Deg2(_) => 2,
            Self::Deg4(_) => 4,
        }
    }

    pub fn wire_bytes(&self) -> usize {
        match self {
            Self::Deg2(v) => v.len() * 2 * EXT_BYTES,
            Self::Deg4(v) => v.len() * 4 * EXT_BYTES,
        }
    }
}

/// Range check mode attached to the opened column.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ZeroCheck {
    None,
    /// `FastBool` (`ePrint 2026/3264`) unweighted `w(w - 1) = 0` + 5-layer ternary projection `T`.
    FastBool,
    /// `w(w - 1)(w + 1) = 0` weighted by `eq(tau, x)` (degree 4).
    Trit,
}

/// Batching coefficients of the opening sumcheck:
/// - `ZeroCheck::None`: `c_eval * W(x) * w(x)`
/// - `ZeroCheck::FastBool`: `c_sq * w(x)^2 + (c_eval * W(x) + w_lambda(x)) * w(x) + c_zero * w(x)(w(x) - 1)`
/// - `ZeroCheck::Trit`: `c_sq * w(x)^2 + c_eval * W(x) * w(x) + c_zero * eq(tau, x) * w(x)(w(x) - 1)(w(x) + 1)`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpeningTerms {
    pub c_sq: Ext5,
    pub c_eval: Ext5,
    pub c_zero: Ext5,
    pub zero: ZeroCheck,
}

impl OpeningTerms {
    /// Evaluate the combined summand at `(w, w_eval = W(z*), aux)` where `aux` is `0` for `None`,
    /// `w_lambda(z*)` for `FastBool`, and `eq(tau, z*)` for `Trit`.
    #[inline]
    pub fn summand(&self, w: Ext5, w_eval: Ext5, aux: Ext5) -> Ext5 {
        match self.zero {
            ZeroCheck::None => self.c_eval * w_eval * w,
            ZeroCheck::FastBool => {
                let w2 = w.square();
                (self.c_sq + self.c_zero) * w2 + (self.c_eval * w_eval + aux - self.c_zero) * w
            }
            ZeroCheck::Trit => {
                let w2 = w.square();
                self.c_sq * w2 + self.c_eval * w_eval * w + self.c_zero * aux * w * (w2 - Ext5::ONE)
            }
        }
    }
}

/// Public linear-form weight representation supplied to the opening sumcheck.
pub enum OpeningWeights<'a> {
    /// Point evaluation `W(x) = eq(point, x)` (`point` little-endian, length `num_vars`).
    PointEq(&'a [Ext5]),
    /// Pre-evaluated factored point opening (`lo = eq(point[..m-k])`, `hi = eq(point[m-k..])`,
    /// `slice_sums[u] = sum_z lo[z] * w(u, z)`), avoiding a second pass over `w` in `prove_open`.
    PreparedPointEq {
        point: &'a [Ext5],
        k: usize,
        lo: Vec<Ext5>,
        hi: Vec<Ext5>,
        slice_sums: Vec<Ext5>,
    },
    /// Factored linear form `W(x_lo, x_hi) = Σ_j hi_j[x_hi] * lo_j[x_lo]`, every term split at
    /// the same bit (one term for `BridgeClaim`, three for a Dovetail form).
    Factored(Vec<FactoredTerm>),
    /// Arbitrary dense weight table `W[0..N]`.
    Dense(Vec<Ext5>),
    /// Weights made a block at a time, never a table of `N`. The rounds that bind the top `k` bits read
    /// `cross[u * 2^k + v] = Σ_z W(u, z) w(v, z)` alone, and only what they leave of `W` is written down.
    Blocks { k: usize, cross: Vec<Ext5>, fill: WeightBlocks<'a> },
}

/// `fill(at, out)` writes `W[at..at + out.len()]`; `at` and `out.len()` are multiples of 64.
pub type WeightBlocks<'a> = Box<dyn Fn(usize, &mut [Ext5]) + Sync + 'a>;

/// Weights made at a time by the passes over [`OpeningWeights::Blocks`].
const WEIGHT_TILE: usize = 1024;

/// The dense table of weights made in blocks.
pub fn fill_weights(n: usize, fill: &(dyn Fn(usize, &mut [Ext5]) + Sync)) -> Vec<Ext5> {
    par::fill_vec_aligned(n, Ext5::ZERO, 64, 64, fill)
}

/// One rank-one term `hi[x_hi] * lo[x_lo]` of [`OpeningWeights::Factored`], with its slice sums
/// `S[u] = Σ_z lo[z] w(u, z)` when the prover already has them.
pub struct FactoredTerm {
    pub lo: Vec<Ext5>,
    pub hi: Vec<Ext5>,
    pub slice_sums: Option<Vec<Ext5>>,
}

/// `W[x_hi · |lo| + x_lo] = Σ_j hi_j[x_hi] lo_j[x_lo]`, the dense table of factored terms.
pub(crate) fn expand_factored<'a>(terms: impl IntoIterator<Item = (&'a [Ext5], &'a [Ext5])>) -> Vec<Ext5> {
    let mut full: Vec<Ext5> = Vec::new();
    for (lo, hi) in terms {
        if full.is_empty() {
            full = vec![Ext5::ZERO; lo.len() * hi.len()];
        }
        assert_eq!(full.len(), lo.len() * hi.len(), "factored terms split at one bit");
        par::for_each_aligned_chunk_mut(&mut full, lo.len(), (4096 / lo.len()).max(1), |off, part| {
            for (b, row) in part.chunks_exact_mut(lo.len()).enumerate() {
                let h = hi[off / lo.len() + b];
                if h != Ext5::ZERO {
                    for (o, &l) in row.iter_mut().zip(lo) {
                        *o += h * l;
                    }
                }
            }
        });
    }
    full
}

/// [`expand_factored`] of terms that are done with. Terms of one slice are tables of the whole length already (a parity
/// bridge of one slice has such a one), so the first is scaled and the others added where it lies, without a second table.
fn into_dense(mut terms: Vec<FactoredTerm>) -> Vec<Ext5> {
    if terms.iter().any(|t| t.hi.len() != 1) {
        return expand_factored(terms.iter().map(|t| (&t.lo[..], &t.hi[..])));
    }
    let rest = terms.split_off(1);
    let first = terms.pop().expect("a term");
    let (mut full, h) = (first.lo, first.hi[0]);
    if h != Ext5::ONE {
        par::for_each_aligned_chunk_mut(&mut full, 1, 4096, |_, part| part.iter_mut().for_each(|x| *x *= h));
    }
    for t in rest {
        assert_eq!(full.len(), t.lo.len(), "factored terms split at one bit");
        let h = t.hi[0];
        par::for_each_aligned_chunk_mut(&mut full, 1, 4096, |off, part| part.iter_mut().zip(&t.lo[off..]).for_each(|(o, &l)| *o += h * l));
    }
    full
}

/// Choose the packed-word early-round depth `k` for `PointEq` `FastBool` bit columns.
#[inline]
pub fn fastbool_point_eq_k(num_vars: usize, upper_vars: usize) -> usize {
    let target = if num_vars >= 24 {
        9
    } else if num_vars >= 16 {
        8
    } else {
        upper_vars
    };
    target.min(upper_vars).min(num_vars.saturating_sub(6))
}

/// Evaluate `v_claim = sum_x eq(point, x) * w(x)` on a packed bit column AND return reusable
/// `PreparedPointEq` tables (`lo` of length `N / 2^k`, `hi` of length `2^k`, `slice_sums`) so
/// `prove_open` never allocates an `N`-sized `eq_table(point)` or calls single-threaded `mle_eval_base`!
pub fn prepare_point_eq_bits<'a>(
    words: &[u64],
    point: &'a [Ext5],
    k: usize,
) -> (Ext5, OpeningWeights<'a>) {
    let m = point.len();
    debug_assert_eq!(words.len(), 1usize << (m - 6));
    debug_assert!(k <= m - 6);
    let lo = eq_table(&point[..m - k]);
    let hi = eq_table(&point[m - k..]);
    let slice_sums = dot_lo_bits(words, &lo, k);
    let v_claim: Ext5 = hi.iter().zip(&slice_sums).map(|(&h, &s)| h * s).sum();
    (v_claim, OpeningWeights::PreparedPointEq { point, k, lo, hi, slice_sums })
}

/// Evaluate `v_claim = sum_x eq(point, x) * w(x)` on a packed ternary column AND return reusable
/// `PreparedPointEq` tables with `k = 4` (`lo` of length `N / 16`, `hi` of length `16`).
pub fn prepare_point_eq_ternary<'a>(
    pos: &[u64],
    neg: &[u64],
    point: &'a [Ext5],
) -> (Ext5, OpeningWeights<'a>) {
    let m = point.len();
    let k = 4usize.min(m - 6);
    let lo = eq_table(&point[..m - k]);
    let hi = eq_table(&point[m - k..]);
    let slice_sums = dot_lo_ternary(pos, neg, &lo, k);
    let v_claim: Ext5 = hi.iter().zip(&slice_sums).map(|(&h, &s)| h * s).sum();
    (v_claim, OpeningWeights::PreparedPointEq { point, k, lo, hi, slice_sums })
}

/// Evaluate `v_claim = Σ_j Σ_{u, z} hi_j[u] * lo_j[z] * w(u, z)` on a packed bit column and
/// return reusable `OpeningWeights::Factored` with precomputed `slice_sums`.
pub fn prepare_factored_bits<'a>(words: &[u64], terms: Vec<(Vec<Ext5>, Vec<Ext5>)>) -> (Ext5, OpeningWeights<'a>) {
    prepare_factored(terms, |lo, k_hi| dot_lo_bits(words, lo, k_hi))
}

/// Evaluate `v_claim = Σ_j Σ_{u, z} hi_j[u] * lo_j[z] * w(u, z)` on a packed ternary column.
pub fn prepare_factored_ternary<'a>(
    pos: &[u64],
    neg: &[u64],
    terms: Vec<(Vec<Ext5>, Vec<Ext5>)>,
) -> (Ext5, OpeningWeights<'a>) {
    prepare_factored(terms, |lo, k_hi| dot_lo_ternary(pos, neg, lo, k_hi))
}

/// Rounds a packed bit column of `m` variables stays packed for under weights that do not factor.
fn dense_k(m: usize, upper: usize) -> usize {
    upper.min(5).min(m - 6)
}

/// Evaluate `v_claim = Σ_x W(x) w(x)` on a packed bit column in the one pass that also gives the early
/// rounds of the opening sumcheck, for weights made in blocks.
pub fn prepare_block_bits<'a>(words: &[u64], upper_vars: usize, fill: WeightBlocks<'a>) -> (Ext5, OpeningWeights<'a>) {
    let k = dense_k((64 * words.len()).trailing_zeros() as usize, upper_vars);
    let cross = cross_gram(words, k, &fill);
    let v_claim = cross.iter().step_by((1 << k) + 1).copied().sum();
    (v_claim, OpeningWeights::Blocks { k, cross, fill })
}

/// `C[u * M + v] = Σ_z W(u, z) w(v, z)` (`M = 2^k`): the bits of eight slices `v` at one `z` are a byte, every weight
/// is added to the bucket of its byte, and the buckets are summed at the end.
fn cross_gram(words: &[u64], k: usize, fill: &(dyn Fn(usize, &mut [Ext5]) + Sync)) -> Vec<Ext5> {
    let m = 1usize << k;
    let groups = m.div_ceil(8);
    let sw = words.len() >> k;
    let tile_words = sw.min(WEIGHT_TILE / 64);
    let tiles = sw / tile_words;
    let (_, _, buckets) = par::fold_range(
        tiles,
        (tiles / (par::threads() * 2)).max(1),
        || (vec![Ext5::ZERO; 64 * tile_words], vec![[0u8; 64]; groups * tile_words], vec![[0u128; 5]; m * groups * 256]),
        |(mut weights, mut codes, mut buckets), tile| {
            let first = tile * tile_words;
            for g in 0..groups {
                for (i, dst) in codes[g * tile_words..(g + 1) * tile_words].iter_mut().enumerate() {
                    *dst = transpose_8x64_to_bytes(core::array::from_fn(|b| {
                        let v = 8 * g + b;
                        if v < m { words[v * sw + first + i] } else { 0 }
                    }));
                }
            }
            for u in 0..m {
                fill(64 * (u * sw + first), &mut weights);
                for g in 0..groups {
                    let into = &mut buckets[(u * groups + g) * 256..][..256];
                    let bytes = codes[g * tile_words..(g + 1) * tile_words].as_flattened();
                    for (w, &byte) in weights.iter().zip(bytes) {
                        add_raw_u128(&mut into[byte as usize], &w.to_raw_u64s());
                    }
                }
            }
            (weights, codes, buckets)
        },
        |(weights, codes, mut a), (_, _, b)| {
            for (dst, src) in a.iter_mut().zip(b) {
                for l in 0..5 {
                    dst[l] += src[l];
                }
            }
            (weights, codes, a)
        },
    );
    (0..m * m)
        .map(|at| {
            let (u, v) = (at / m, at % m);
            let mut sum = [0u128; 5];
            for (byte, bucket) in buckets[(u * groups + v / 8) * 256..][..256].iter().enumerate() {
                if (byte >> (v % 8)) & 1 == 1 {
                    for l in 0..5 {
                        sum[l] += bucket[l];
                    }
                }
            }
            reduce_u128_ext5(sum)
        })
        .collect()
}

/// `W_cur[z] = Σ_u eq_bound[u] W(u, z)`, what binding the top bits leaves of weights made in blocks.
fn fold_blocks(n: usize, eq_bound: &[Ext5], fill: &(dyn Fn(usize, &mut [Ext5]) + Sync)) -> Vec<Ext5> {
    let len = n / eq_bound.len();
    let tile = len.min(WEIGHT_TILE);
    par::fill_vec_aligned(len, Ext5::ZERO, tile, 1, |off, part| {
        let mut weights = vec![Ext5::ZERO; tile];
        for (t, dst) in part.chunks_exact_mut(tile).enumerate() {
            for (u, &e) in eq_bound.iter().enumerate() {
                fill(u * len + off + t * tile, &mut weights);
                for (d, &w) in dst.iter_mut().zip(&weights) {
                    *d += e * w;
                }
            }
        }
    })
}

fn prepare_factored<'a>(
    terms: Vec<(Vec<Ext5>, Vec<Ext5>)>,
    dot_lo: impl Fn(&[Ext5], usize) -> Vec<Ext5>,
) -> (Ext5, OpeningWeights<'a>) {
    let mut v_claim = Ext5::ZERO;
    let terms = terms
        .into_iter()
        .map(|(lo, hi)| {
            let slice_sums = dot_lo(&lo, hi.len().trailing_zeros() as usize);
            v_claim += hi.iter().zip(&slice_sums).map(|(&h, &s)| h * s).sum::<Ext5>();
            FactoredTerm { lo, hi, slice_sums: Some(slice_sums) }
        })
        .collect();
    (v_claim, OpeningWeights::Factored(terms))
}

// ---------------------------------------------------------------------------------------------
// Low-level packed-word, SWAR transpose, 8-bit LUT, and MSB-first fold kernels

/// Transpose an `8 x 8` bit matrix stored in a `u64` (`row b, col c` at bit `8*b + c` -> `8*c + b`).
#[inline(always)]
fn transpose_8x8(mut x: u64) -> u64 {
    let t = (x ^ (x >> 7)) & 0x00AA_00AA_00AA_00AA;
    x ^= t ^ (t << 7);
    let t = (x ^ (x >> 14)) & 0x0000_CCCC_0000_CCCC;
    x ^= t ^ (t << 14);
    let t = (x ^ (x >> 28)) & 0x0000_0000_F0F0_F0F0;
    x ^= t ^ (t << 28);
    x
}

/// Bit-transpose 8 `u64` words into 64 bytes where bit `b` of `out[i]` equals `(ws[b] >> i) & 1`.
#[inline(always)]
fn transpose_8x64_to_bytes(ws: [u64; 8]) -> [u8; 64] {
    let mut out = [0u8; 64];
    for lane in 0..8usize {
        let sh = lane * 8;
        let packed = ((ws[0] >> sh) & 0xff)
            | (((ws[1] >> sh) & 0xff) << 8)
            | (((ws[2] >> sh) & 0xff) << 16)
            | (((ws[3] >> sh) & 0xff) << 24)
            | (((ws[4] >> sh) & 0xff) << 32)
            | (((ws[5] >> sh) & 0xff) << 40)
            | (((ws[6] >> sh) & 0xff) << 48)
            | (((ws[7] >> sh) & 0xff) << 56);
        let tr = transpose_8x8(packed);
        out[sh..sh + 8].copy_from_slice(&tr.to_le_bytes());
    }
    out
}

/// Build a 256-entry L1-resident subset-sum LUT for 8 `Ext5` elements (`0` multiplications).
#[inline]
fn build_byte_subset_lut(vals: &[Ext5]) -> [[u64; 5]; 256] {
    debug_assert_eq!(vals.len(), 8);
    let mut lut = [[0u64; 5]; 256];
    let raw: [[u64; 5]; 8] = core::array::from_fn(|i| vals[i].to_raw_u64s());
    for mask in 1usize..256 {
        let lsb = mask.trailing_zeros() as usize;
        let prev = lut[mask & (mask - 1)];
        let add = raw[lsb];
        let mut dst = [0u64; 5];
        for l in 0..5 {
            dst[l] = (Fp::from_canonical(prev[l]).unwrap() + Fp::from_canonical(add[l]).unwrap()).value();
        }
        lut[mask] = dst;
    }
    lut
}

#[inline(always)]
fn add_raw_u128(acc: &mut [u128; 5], v: &[u64; 5]) {
    acc[0] += v[0] as u128;
    acc[1] += v[1] as u128;
    acc[2] += v[2] as u128;
    acc[3] += v[3] as u128;
    acc[4] += v[4] as u128;
}

#[inline(always)]
fn reduce_u128_ext5(acc: [u128; 5]) -> Ext5 {
    Ext5(acc.map(|x| Fp::from_canonical(reduce122(x)).unwrap()))
}

/// Compute `S[u] = sum_{z < L} lo[z] * w(u, z)` for `u in 0..2^k` on packed bit words (`0` muls!).
/// Uses 8-bit subset-sum LUTs when `2^k >= 64` (8x fewer additions!) and sparse bit scans otherwise.
fn dot_lo_bits(words: &[u64], lo: &[Ext5], k: usize) -> Vec<Ext5> {
    let n_slices = 1usize << k;
    let slice_words = words.len() >> k;
    debug_assert_eq!(lo.len(), slice_words * 64);

    if n_slices >= 64 {
        let n_bytes = slice_words * 8;
        let grain = (n_bytes / (par::threads() * 8)).max(16);
        let totals = par::fold_range(
            n_bytes,
            grain,
            || vec![[0u128; 5]; n_slices],
            |mut acc, bi| {
                let lut = build_byte_subset_lut(&lo[8 * bi..8 * bi + 8]);
                let wi = bi >> 3;
                let sh = (bi & 7) * 8;
                for u in 0..n_slices {
                    let byte = ((words[u * slice_words + wi] >> sh) & 0xff) as usize;
                    if byte != 0 {
                        add_raw_u128(&mut acc[u], &lut[byte]);
                    }
                }
                acc
            },
            |mut a, b| {
                for (dst, src) in a.iter_mut().zip(b) {
                    for l in 0..5 {
                        dst[l] += src[l];
                    }
                }
                a
            },
        );
        totals.into_iter().map(reduce_u128_ext5).collect()
    } else {
        // Small `n_slices` (`1..32`, e.g. `BridgeClaim` with `l2 = 2`): parallel across word chunks.
        let grain = (slice_words / (par::threads() * 8)).max(64);
        let totals = par::fold_range(
            slice_words,
            grain,
            || vec![[0u128; 5]; n_slices],
            |mut acc, wi| {
                let base = wi * 64;
                for u in 0..n_slices {
                    let mut w = words[u * slice_words + wi];
                    let dst = &mut acc[u];
                    while w != 0 {
                        let b = w.trailing_zeros() as usize;
                        w &= w - 1;
                        let r = lo[base + b].to_raw_u64s();
                        add_raw_u128(dst, &r);
                    }
                }
                acc
            },
            |mut a, b| {
                for (dst, src) in a.iter_mut().zip(b) {
                    for l in 0..5 {
                        dst[l] += src[l];
                    }
                }
                a
            },
        );
        totals.into_iter().map(reduce_u128_ext5).collect()
    }
}

/// Compute `S[u] = sum_{z < L} lo[z] * w(u, z)` for `u in 0..2^k` on packed ternary `(pos, neg)`
/// (`0` muls; skips all zero trits!).
fn dot_lo_ternary(pos: &[u64], neg: &[u64], lo: &[Ext5], k: usize) -> Vec<Ext5> {
    let n_slices = 1usize << k;
    let slice_words = pos.len() >> k;
    debug_assert_eq!(lo.len(), slice_words * 64);

    let grain = (slice_words / (par::threads() * 8)).max(64);
    let (pos_tot, neg_tot) = par::fold_range(
        slice_words,
        grain,
        || (vec![[0u128; 5]; n_slices], vec![[0u128; 5]; n_slices]),
        |(mut p_acc, mut n_acc), wi| {
            let base = wi * 64;
            for u in 0..n_slices {
                let mut pw = pos[u * slice_words + wi];
                let pd = &mut p_acc[u];
                while pw != 0 {
                    let b = pw.trailing_zeros() as usize;
                    pw &= pw - 1;
                    let r = lo[base + b].to_raw_u64s();
                    add_raw_u128(pd, &r);
                }
                let mut nw = neg[u * slice_words + wi];
                let nd = &mut n_acc[u];
                while nw != 0 {
                    let b = nw.trailing_zeros() as usize;
                    nw &= nw - 1;
                    let r = lo[base + b].to_raw_u64s();
                    add_raw_u128(nd, &r);
                }
            }
            (p_acc, n_acc)
        },
        |(mut pa, mut na), (pb, nb)| {
            for (d, s) in pa.iter_mut().zip(pb) {
                for l in 0..5 {
                    d[l] += s[l];
                }
            }
            for (d, s) in na.iter_mut().zip(nb) {
                for l in 0..5 {
                    d[l] += s[l];
                }
            }
            (pa, na)
        },
    );
    pos_tot
        .into_iter()
        .zip(neg_tot)
        .map(|(p, n)| reduce_u128_ext5(p) - reduce_u128_ext5(n))
        .collect()
}

/// Materialize `w_cur[z] = sum_{u < 2^k} eq_bound[u] * w(u, z)` (`0` `Ext5` muls!) via SWAR
/// `8 x 64` bit transpose + 256-entry L1 subset-sum LUTs!
fn materialize_bits_folded(words: &[u64], eq_bound: &[Ext5], k: usize) -> Vec<Ext5> {
    let n_slices = 1usize << k;
    debug_assert_eq!(eq_bound.len(), n_slices);
    let slice_words = words.len() >> k;
    let out_len = slice_words * 64;
    let mut out = vec![Ext5::ZERO; out_len];

    if n_slices >= 8 {
        let n_groups = n_slices / 8;
        let luts: Vec<[[u64; 5]; 256]> = (0..n_groups)
            .map(|g| build_byte_subset_lut(&eq_bound[8 * g..8 * g + 8]))
            .collect();
        let grain_words = (slice_words / (par::threads() * 4)).max(4);
        par::for_each_aligned_chunk_mut(&mut out, 64, grain_words, |off, chunk| {
            let start_wi = off / 64;
            let n_w = chunk.len() / 64;
            for dw in 0..n_w {
                let wi = start_wi + dw;
                let mut acc = [[0u128; 5]; 64];
                for g in 0..n_groups {
                    let gbase = 8 * g;
                    let ws: [u64; 8] = core::array::from_fn(|b| words[(gbase + b) * slice_words + wi]);
                    if (ws[0] | ws[1] | ws[2] | ws[3] | ws[4] | ws[5] | ws[6] | ws[7]) == 0 {
                        continue;
                    }
                    let codes = transpose_8x64_to_bytes(ws);
                    let lut = &luts[g];
                    for bit in 0..64 {
                        let c = codes[bit] as usize;
                        if c != 0 {
                            add_raw_u128(&mut acc[bit], &lut[c]);
                        }
                    }
                }
                let dst = &mut chunk[dw * 64..(dw + 1) * 64];
                for bit in 0..64 {
                    dst[bit] = reduce_u128_ext5(acc[bit]);
                }
            }
        });
    } else {
        // Small `k < 3` (`n_slices in 1, 2, 4`): single small LUT.
        let mut padded = [Ext5::ZERO; 8];
        padded[..n_slices].copy_from_slice(eq_bound);
        let lut = build_byte_subset_lut(&padded);
        let grain_words = (slice_words / (par::threads() * 4)).max(16);
        par::for_each_aligned_chunk_mut(&mut out, 64, grain_words, |off, chunk| {
            let start_wi = off / 64;
            let n_w = chunk.len() / 64;
            for dw in 0..n_w {
                let wi = start_wi + dw;
                let mut ws = [0u64; 8];
                for b in 0..n_slices {
                    ws[b] = words[b * slice_words + wi];
                }
                let codes = transpose_8x64_to_bytes(ws);
                let dst = &mut chunk[dw * 64..(dw + 1) * 64];
                for bit in 0..64 {
                    let raw = lut[codes[bit] as usize];
                    dst[bit] = Ext5::from_raw_u64s(raw).unwrap();
                }
            }
        });
    }
    out
}

/// Compute the symmetric `M x M` Gram matrix `G[u * M + v] = popcount(slice_u & slice_v)`
/// (`M = 2^k`) on packed bit-words in parallel (`FastBool` §4.2 packed-word early kernel).
fn bit_gram_matrix(words: &[u64], k: usize) -> Vec<u64> {
    let m = 1usize << k;
    let sw = words.len() >> k;
    // Upper triangle pairs `(u, v)` with `u <= v`, flattened per row `u` for load balance.
    let rows: Vec<Vec<u64>> = par::map_range(m, 1, |u| {
        let su = &words[u * sw..(u + 1) * sw];
        let mut row = vec![0u64; m - u];
        for v in u..m {
            let sv = &words[v * sw..(v + 1) * sw];
            let mut c0 = 0u64;
            let mut c1 = 0u64;
            let mut c2 = 0u64;
            let mut c3 = 0u64;
            let mut w = 0usize;
            while w + 4 <= sw {
                c0 += (su[w] & sv[w]).count_ones() as u64;
                c1 += (su[w + 1] & sv[w + 1]).count_ones() as u64;
                c2 += (su[w + 2] & sv[w + 2]).count_ones() as u64;
                c3 += (su[w + 3] & sv[w + 3]).count_ones() as u64;
                w += 4;
            }
            let mut acc = c0 + c1 + c2 + c3;
            while w < sw {
                acc += (su[w] & sv[w]).count_ones() as u64;
                w += 1;
            }
            row[v - u] = acc;
        }
        row
    });
    let mut g = vec![0u64; m * m];
    for (u, row) in rows.into_iter().enumerate() {
        for (dv, val) in row.into_iter().enumerate() {
            let v = u + dv;
            g[u * m + v] = val;
            g[v * m + u] = val;
        }
    }
    g
}

/// Compute the symmetric `M x M` Gram matrix `G[u * M + v] = sum_z w(u, z) * w(v, z)` on packed
/// disjoint ternary bitmasks `(pos, neg)`:
/// `popcount((p_u & p_v) | (n_u & n_v)) - popcount((p_u & n_v) | (n_u & p_v))` (`2` popcnts/word!).
fn trit_gram_matrix(pos: &[u64], neg: &[u64], k: usize) -> Vec<i64> {
    let m = 1usize << k;
    let sw = pos.len() >> k;
    let rows: Vec<Vec<i64>> = par::map_range(m, 1, |u| {
        let pu = &pos[u * sw..(u + 1) * sw];
        let nu = &neg[u * sw..(u + 1) * sw];
        let mut row = vec![0i64; m - u];
        for v in u..m {
            let pv = &pos[v * sw..(v + 1) * sw];
            let nv = &neg[v * sw..(v + 1) * sw];
            let mut same = 0u64;
            let mut diff = 0u64;
            for w in 0..sw {
                same += ((pu[w] & pv[w]) | (nu[w] & nv[w])).count_ones() as u64;
                diff += ((pu[w] & nv[w]) | (nu[w] & pv[w])).count_ones() as u64;
            }
            row[v - u] = same as i64 - diff as i64;
        }
        row
    });
    let mut g = vec![0i64; m * m];
    for (u, row) in rows.into_iter().enumerate() {
        for (dv, val) in row.into_iter().enumerate() {
            let v = u + dv;
            g[u * m + v] = val;
            g[v * m + u] = val;
        }
    }
    g
}

/// Fold an `M x M` Gram matrix (`Ext5`) MSB-first along both axes at `r`, producing `(M/2) x (M/2)`.
fn fold_gram_ext5(g: &[Ext5], m: usize, r: Ext5) -> Vec<Ext5> {
    let half = m / 2;
    // Row fold: `T[a][b] = G[a][b] + r * (G[half + a][b] - G[a][b])` (`half x m`).
    let mut tmp = vec![Ext5::ZERO; half * m];
    for a in 0..half {
        let r0 = &g[a * m..(a + 1) * m];
        let r1 = &g[(half + a) * m..(half + a + 1) * m];
        let dst = &mut tmp[a * m..(a + 1) * m];
        for b in 0..m {
            dst[b] = r0[b] + r * (r1[b] - r0[b]);
        }
    }
    // Col fold: `G'[a][b] = T[a][b] + r * (T[a][half + b] - T[a][b])` (`half x half`).
    let mut out = vec![Ext5::ZERO; half * half];
    for a in 0..half {
        let src = &tmp[a * m..(a + 1) * m];
        let dst = &mut out[a * half..(a + 1) * half];
        for b in 0..half {
            dst[b] = src[b] + r * (src[half + b] - src[b]);
        }
    }
    out
}

/// First-round Gram fold directly from `u64` entries into `Ext5` (`mul_base` on row fold!).
fn fold_gram_u64(g: &[u64], m: usize, r: Ext5) -> Vec<Ext5> {
    let half = m / 2;
    let mut tmp = vec![Ext5::ZERO; half * m];
    for a in 0..half {
        let r0 = &g[a * m..(a + 1) * m];
        let r1 = &g[(half + a) * m..(half + a + 1) * m];
        let dst = &mut tmp[a * m..(a + 1) * m];
        for b in 0..m {
            let a0 = Fp::new(r0[b]);
            let a1 = Fp::new(r1[b]);
            dst[b] = Ext5::from_base(a0) + r.mul_base(a1 - a0);
        }
    }
    let mut out = vec![Ext5::ZERO; half * half];
    for a in 0..half {
        let src = &tmp[a * m..(a + 1) * m];
        let dst = &mut out[a * half..(a + 1) * half];
        for b in 0..half {
            dst[b] = src[b] + r * (src[half + b] - src[b]);
        }
    }
    out
}

#[inline(always)]
fn fp_from_i64(v: i64) -> Fp {
    if v >= 0 { Fp::new(v as u64) } else { -Fp::new(v.unsigned_abs()) }
}

fn fold_gram_i64(g: &[i64], m: usize, r: Ext5) -> Vec<Ext5> {
    let half = m / 2;
    let mut tmp = vec![Ext5::ZERO; half * m];
    for a in 0..half {
        let r0 = &g[a * m..(a + 1) * m];
        let r1 = &g[(half + a) * m..(half + a + 1) * m];
        let dst = &mut tmp[a * m..(a + 1) * m];
        for b in 0..m {
            let a0 = fp_from_i64(r0[b]);
            let a1 = fp_from_i64(r1[b]);
            dst[b] = Ext5::from_base(a0) + r.mul_base(a1 - a0);
        }
    }
    let mut out = vec![Ext5::ZERO; half * half];
    for a in 0..half {
        let src = &tmp[a * m..(a + 1) * m];
        let dst = &mut out[a * half..(a + 1) * half];
        for b in 0..half {
            dst[b] = src[b] + r * (src[half + b] - src[b]);
        }
    }
    out
}

/// Fold a table MSB-first in place: `v[i] = v[i] + r * (v[half + i] - v[i])`, truncating to `half`.
fn fold_msb_in_place(v: &mut Vec<Ext5>, r: Ext5) {
    let half = v.len() / 2;
    if half == 0 {
        return;
    }
    let (lo, hi) = v.split_at_mut(half);
    if half >= 4096 {
        let grain = (half / (par::threads() * 4)).max(1024);
        par::for_each_chunk_mut(lo, grain, |off, chunk| {
            let h = &hi[off..off + chunk.len()];
            for (a, &b) in chunk.iter_mut().zip(h) {
                *a = *a + r * (b - *a);
            }
        });
    } else {
        for (a, &b) in lo.iter_mut().zip(hi.iter()) {
            *a = *a + r * (b - *a);
        }
    }
    v.truncate(half);
}

/// Zero-multiplication MSB halving of an `eq_table(&pt[..r])`: since
/// `eq(pt[..r], i) + eq(pt[..r], half + i) == ((1 - pt[r-1]) + pt[r-1]) * eq(pt[..r-1], i) = eq(pt[..r-1], i)`,
/// adding the two halves recovers `eq_table(&pt[..r-1])` with **0 multiplications**!
fn halve_eq_msb_in_place(e: &mut Vec<Ext5>) {
    let half = e.len() / 2;
    let (lo, hi) = e.split_at_mut(half);
    if half >= 8192 {
        let grain = (half / (par::threads() * 4)).max(2048);
        par::for_each_chunk_mut(lo, grain, |off, chunk| {
            let h = &hi[off..off + chunk.len()];
            for (a, &b) in chunk.iter_mut().zip(h) {
                *a += b;
            }
        });
    } else {
        for (a, &b) in lo.iter_mut().zip(hi.iter()) {
            *a += b;
        }
    }
    e.truncate(half);
}

/// Evaluate `eq_bit(a, X) = (1 - a)(1 - X) + a X` at `X = r`.
#[inline(always)]
fn eq_bit(a: Ext5, r: Ext5) -> Ext5 {
    let one_minus_a = Ext5::ONE - a;
    one_minus_a + (a - one_minus_a) * r
}

/// Evaluate `eq_bit(a, X)` at `X in {0, 1, 2, 3, 4}` (only additions/subtractions!).
#[inline(always)]
fn eq_bit_nodes(a: Ext5) -> [Ext5; 5] {
    let e0 = Ext5::ONE - a;
    let step = a - e0; // `2a - 1`
    let e1 = a;
    let e2 = e1 + step;
    let e3 = e2 + step;
    let e4 = e3 + step;
    [e0, e1, e2, e3, e4]
}

// ---------------------------------------------------------------------------------------------
// Public entry points

/// Run the MSB-first opening sumcheck on `(w_base, packed)` with `weights`, optional `FastBool`
/// forward state (`Some` iff `terms.zero == ZeroCheck::FastBool`), and optional `tau` (`non-empty`
/// iff `terms.zero == ZeroCheck::Trit`).
///
/// Returns `(round_msgs, z_star_little_endian, w(z_star))`.
#[allow(clippy::too_many_arguments)]
pub fn prove_opening_sumcheck<T: WordChannel>(
    tr: &mut T,
    w_base: &[Fp],
    packed: &PackedWitness,
    weights: OpeningWeights<'_>,
    terms: &OpeningTerms,
    fastbool: Option<(&FastBoolForward, &[Ext5; FASTBOOL_OUT_LEN])>,
    tau: &[Ext5],
) -> (OpeningSumcheckMsgs, Vec<Ext5>, Ext5) {
    // A packed column is as long as its words say; `w_base` is read for one that is not packed, or shorter than its kernel takes.
    let len = match packed {
        PackedWitness::Bits(words) | PackedWitness::Ternary { pos: words, .. } => 64 * words.len(),
        PackedWitness::None => w_base.len(),
    };
    let num_vars = len.trailing_zeros() as usize;
    assert!(num_vars >= 1 && len == (1usize << num_vars));

    match (terms.zero, packed) {
        (ZeroCheck::FastBool, PackedWitness::Bits(words)) if num_vars >= 12 => {
            let (fwd, lambda) = fastbool.expect("FastBool forward state required");
            prove_fastbool_bits_packed(tr, words, weights, terms, fwd, lambda)
        }
        (ZeroCheck::Trit, PackedWitness::Ternary { pos, neg }) if num_vars >= 10 => {
            assert_eq!(tau.len(), num_vars);
            prove_ternary_packed(tr, pos, neg, weights, terms, tau)
        }
        _ => prove_opening_sumcheck_fp_fallback(tr, w_base, weights, terms, fastbool, tau),
    }
}

/// Replay the MSB-first opening sumcheck; returns `(final_claim, z_star_little_endian)`.
pub fn verify_opening_sumcheck<T: WordChannel>(
    tr: &mut T,
    initial_claim: Ext5,
    msgs: &OpeningSumcheckMsgs,
) -> (Ext5, Vec<Ext5>) {
    let mut claim = initial_claim;
    let n = msgs.num_rounds();
    let mut chals_msb = Vec::with_capacity(n);
    match msgs {
        OpeningSumcheckMsgs::Deg2(rounds) => {
            for msg in rounds {
                tr.absorb_field(b"outerlab/sc_round2", msg);
                let r = tr.challenge::<Ext5>();
                claim = reduce_round(claim, msg, 2, r).expect("degree-2 round message");
                chals_msb.push(r);
            }
        }
        OpeningSumcheckMsgs::Deg4(rounds) => {
            for msg in rounds {
                tr.absorb_field(b"outerlab/sc_round4", msg);
                let r = tr.challenge::<Ext5>();
                claim = reduce_round(claim, msg, 4, r).expect("degree-4 round message");
                chals_msb.push(r);
            }
        }
    }
    chals_msb.reverse();
    (claim, chals_msb)
}

// ---------------------------------------------------------------------------------------------
// Kernel 1: FastBool packed-word prover for `ColumnKind::Bit` (degree 2)

fn prove_fastbool_bits_packed<T: WordChannel>(
    tr: &mut T,
    words: &[u64],
    weights: OpeningWeights<'_>,
    terms: &OpeningTerms,
    fwd: &FastBoolForward,
    lambda: &[Ext5; FASTBOOL_OUT_LEN],
) -> (OpeningSumcheckMsgs, Vec<Ext5>, Ext5) {
    let m = fwd.cores.params.num_vars;
    let upper = fwd.cores.params.upper_vars();
    let alpha2 = terms.c_sq + terms.c_zero;

    // Resolve linear-form weight strategy and early-round depth `k_mat`.
    enum WState {
        /// Factored `Σ_j hi_j[u] * lo_j[z]` (`hi_j.len() == 2^{k_hi}`), terms `(hi, slice_sums, lo)`.
        /// For `PointEq`, `k_hi == k_mat` so `W` stays factored for the entire packed phase (`0`
        /// `N`-sized table!).
        Factored {
            k_hi: usize,
            terms: Vec<(Vec<Ext5>, Vec<Ext5>, Vec<Ext5>)>,
        },
        /// Dense `W_cur` active once `rnd >= k_hi`.
        Dense(Vec<Ext5>),
        /// The cross table of the weights and the column, folded along both sides.
        Cross(Vec<Ext5>),
    }
    let mut blocks: Option<WeightBlocks<'_>> = None;

    let (k_mat, mut w_state) = match weights {
        OpeningWeights::PreparedPointEq { point, k, lo, hi, slice_sums } => {
            if k <= upper {
                (k, WState::Factored { k_hi: k, terms: vec![(hi, slice_sums, lo)] })
            } else {
                // A prepared opening can be reused with a shallower projection
                // schedule. Its original slice sums are tied to the old split.
                let lo = eq_table(&point[..m - upper]);
                let hi = eq_table(&point[m - upper..]);
                let slice_sums = dot_lo_bits(words, &lo, upper);
                (upper, WState::Factored { k_hi: upper, terms: vec![(hi, slice_sums, lo)] })
            }
        }
        OpeningWeights::PointEq(pt) => {
            let k = fastbool_point_eq_k(m, upper);
            let lo = eq_table(&pt[..m - k]);
            let hi = eq_table(&pt[m - k..]);
            let slice_sums = dot_lo_bits(words, &lo, k);
            (k, WState::Factored { k_hi: k, terms: vec![(hi, slice_sums, lo)] })
        }
        OpeningWeights::Factored(terms) => {
            let k_hi = terms[0].hi.len().trailing_zeros() as usize;
            let k_mat = upper.min(5usize.max(k_hi)).min(m - 6);
            if k_hi == 0 || k_hi > k_mat {
                // A split above the packed phase cannot stay factored through it.
                (dense_k(m, upper), WState::Dense(into_dense(terms)))
            } else {
                let terms = terms
                    .into_iter()
                    .map(|t| {
                        let ss = t.slice_sums.unwrap_or_else(|| dot_lo_bits(words, &t.lo, k_hi));
                        (t.hi, ss, t.lo)
                    })
                    .collect();
                (k_mat, WState::Factored { k_hi, terms })
            }
        }
        OpeningWeights::Dense(w) => (dense_k(m, upper), WState::Dense(w)),
        OpeningWeights::Blocks { k, cross, fill } => {
            assert_eq!(k, dense_k(m, upper));
            blocks = Some(fill);
            (k, WState::Cross(cross))
        }
    };

    // Precompute exact packed-word `2^{k_mat} x 2^{k_mat}` Gram matrix (0 muls!).
    let mut gram_u64 = Some(bit_gram_matrix(words, k_mat));
    let mut gram_ext: Vec<Ext5> = Vec::new();
    let mut lin_ext: Vec<Ext5> = (0..(1usize << k_mat))
        .map(|u| Ext5::from_u64(gram_u64.as_ref().unwrap()[u * (1usize << k_mat) + u]))
        .collect();

    let mut proj_trk = FastBoolSumcheckTrack::new(fwd, lambda);
    let mut w_proj_1: Option<Vec<Ext5>> = None;

    let mut msgs = Vec::with_capacity(m);
    let mut chals_msb = Vec::with_capacity(m);

    // Phase A: Early rounds `0 .. k_mat` 100% on packed 64-bit bit-words!
    for rnd in 0..k_mat {
        let g_dim = 1usize << (k_mat - rnd);
        let g_half = g_dim / 2;

        // 1. Quadratic + Booleanity contribution from Gram matrix & popcount vector.
        let (sq0, sq1, sq01) = if let Some(ref g64) = gram_u64 {
            let (mut s0, mut s1, mut s01) = (0u128, 0u128, 0u128);
            for s in 0..g_half {
                s0 += g64[s * g_dim + s] as u128;
                s1 += g64[(g_half + s) * g_dim + (g_half + s)] as u128;
                s01 += g64[s * g_dim + (g_half + s)] as u128;
            }
            (Ext5::from_base(Fp::from_u128(s0)), Ext5::from_base(Fp::from_u128(s1)), Ext5::from_base(Fp::from_u128(s01)))
        } else {
            let (mut s0, mut s1, mut s01) = (Ext5::ZERO, Ext5::ZERO, Ext5::ZERO);
            for s in 0..g_half {
                s0 += gram_ext[s * g_dim + s];
                s1 += gram_ext[(g_half + s) * g_dim + (g_half + s)];
                s01 += gram_ext[s * g_dim + (g_half + s)];
            }
            (s0, s1, s01)
        };
        let mut lin0 = Ext5::ZERO;
        let mut lin2 = Ext5::ZERO;
        for s in 0..g_half {
            lin0 += lin_ext[s];
            lin2 += lin_ext[g_half + s] + lin_ext[g_half + s] - lin_ext[s];
        }
        let sq2 = (sq1 - sq01).mul_base(Fp::new(4)) + sq0;
        let q0 = alpha2 * sq0 - terms.c_zero * lin0;
        let q2 = alpha2 * sq2 - terms.c_zero * lin2;

        // 2. Linear-form `c_eval * W(x) * w(x)` contribution.
        let [e0, e2] = match &w_state {
            WState::Factored { terms, .. } => {
                let mut a0 = Ext5::ZERO;
                let mut a2 = Ext5::ZERO;
                for (hi, slice_sums, _) in terms.iter() {
                    let half = hi.len() / 2;
                    for i in 0..half {
                        let h0 = hi[i];
                        let h1 = hi[half + i];
                        let s0 = slice_sums[i];
                        let s1 = slice_sums[half + i];
                        a0 += h0 * s0;
                        a2 += (h1 + h1 - h0) * (s1 + s1 - s0);
                    }
                }
                [a0, a2]
            }
            WState::Dense(w_cur) => {
                // Packed-bit linear pass against `W_cur` (length `N / 2^rnd`), `0` muls on `w`!
                dense_w_dot_packed_bits(w_cur, words, &chals_msb)
            }
            WState::Cross(cross) => {
                let mut a0 = Ext5::ZERO;
                let mut a2 = Ext5::ZERO;
                for s in 0..g_half {
                    let t = g_half + s;
                    let c00 = cross[s * g_dim + s];
                    let mixed = cross[s * g_dim + t] + cross[t * g_dim + s];
                    a0 += c00;
                    a2 += cross[t * g_dim + t].mul_base(Fp::new(4)) - (mixed + mixed) + c00;
                }
                [a0, a2]
            }
        };

        // 3. Projection contribution from `FastBoolSumcheckTrack` (`O(S)`).
        let [p0, p2] = proj_trk.round_evals();

        let msg = [q0 + terms.c_eval * e0 + p0, q2 + terms.c_eval * e2 + p2];
        tr.absorb_field(b"outerlab/sc_round2", &msg);
        msgs.push(msg);
        let r = tr.challenge::<Ext5>();
        chals_msb.push(r);

        // Bind Gram & popcount vector.
        if let Some(g64) = gram_u64.take() {
            gram_ext = fold_gram_u64(&g64, g_dim, r);
        } else {
            gram_ext = fold_gram_ext5(&gram_ext, g_dim, r);
        }
        fold_msb_in_place(&mut lin_ext, r);

        // Bind `WState`.
        match &mut w_state {
            WState::Factored { k_hi, terms } => {
                for (hi, slice_sums, _) in terms.iter_mut() {
                    fold_msb_in_place(hi, r);
                    fold_msb_in_place(slice_sums, r);
                }
                if rnd + 1 == *k_hi {
                    // `W_cur = Σ_j hi_j(r) lo_j`, every `hi_j` now one entry.
                    let mut terms = core::mem::take(terms).into_iter();
                    let (hi, _, mut w_dense) = terms.next().expect("a factored form has a term");
                    let rest: Vec<(Ext5, Vec<Ext5>)> = terms.map(|(h, _, lo)| (h[0], lo)).collect();
                    let scale = hi[0];
                    let grain = (w_dense.len() / (par::threads() * 4)).max(1024);
                    par::for_each_chunk_mut(&mut w_dense, grain, |off, ch| {
                        for (i, x) in ch.iter_mut().enumerate() {
                            if scale != Ext5::ONE {
                                *x *= scale;
                            }
                            for (s, lo) in &rest {
                                *x += *s * lo[off + i];
                            }
                        }
                    });
                    w_state = WState::Dense(w_dense);
                }
            }
            WState::Dense(w_cur) => {
                fold_msb_in_place(w_cur, r);
            }
            WState::Cross(cross) => *cross = fold_gram_ext5(cross, g_dim, r),
        }

        // Bind `FastBoolSumcheckTrack`.
        if let Some(l1) = proj_trk.bind_round(r) {
            w_proj_1 = Some(l1);
        }
    }

    // Phase B: Materialize `w_cur` ONCE at length `N / 2^{k_mat}` (`16x-256x` smaller than `N/2`!).
    let chals_rev: Vec<Ext5> = chals_msb.iter().rev().copied().collect();
    let eq_bound = eq_table(&chals_rev);
    let mut w_cur = materialize_bits_folded(words, &eq_bound, k_mat);
    // `W_eff = c_eval * W_cur - c_zero` (plus `w_proj_1` once entering layer 1), made where `W_cur` lies.
    let mut w_eff = match w_state {
        WState::Dense(v) => v,
        WState::Cross(_) => fold_blocks(64 * words.len(), &eq_bound, &blocks.expect("a cross table comes with its weights")),
        WState::Factored { .. } => unreachable!("k_hi <= k_mat transitioned to Dense"),
    };
    debug_assert_eq!(w_cur.len(), w_eff.len());
    // A dense `W` was folded in place, in the memory of all `N`.
    w_eff.shrink_to_fit();
    par::for_each_chunk_mut(&mut w_eff, 2048, |_, part| {
        part.iter_mut().for_each(|w| *w = terms.c_eval * *w - terms.c_zero);
    });

    if let Some(l1) = w_proj_1.take() {
        debug_assert_eq!(l1.len(), w_eff.len());
        for (dst, src) in w_eff.iter_mut().zip(l1) {
            *dst += src;
        }
    }

    // Phase C: Remaining rounds `k_mat .. m` on tiny `Ext5` tables (`N / 2^{k_mat}` -> `1`).
    for rnd in k_mat..m {
        let half = w_cur.len() / 2;
        let [mut e0, mut e2] = if half >= 4096 {
            let grain = (half / (par::threads() * 4)).max(1024);
            par::fold_range(
                half,
                grain,
                || [Ext5::ZERO; 2],
                |[mut a0, mut a2], i| {
                    let w0 = w_cur[i];
                    let w1 = w_cur[half + i];
                    let f0 = w_eff[i];
                    let f1 = w_eff[half + i];
                    a0 += w0 * (alpha2 * w0 + f0);
                    let w2 = w1 + w1 - w0;
                    let f2 = f1 + f1 - f0;
                    a2 += w2 * (alpha2 * w2 + f2);
                    [a0, a2]
                },
                |[x0, x2], [y0, y2]| [x0 + y0, x2 + y2],
            )
        } else {
            let (mut a0, mut a2) = (Ext5::ZERO, Ext5::ZERO);
            for i in 0..half {
                let w0 = w_cur[i];
                let w1 = w_cur[half + i];
                let f0 = w_eff[i];
                let f1 = w_eff[half + i];
                a0 += w0 * (alpha2 * w0 + f0);
                let w2 = w1 + w1 - w0;
                let f2 = f1 + f1 - f0;
                a2 += w2 * (alpha2 * w2 + f2);
            }
            [a0, a2]
        };

        if rnd < upper {
            let [p0, p2] = proj_trk.round_evals();
            e0 += p0;
            e2 += p2;
        }

        let msg = [e0, e2];
        tr.absorb_field(b"outerlab/sc_round2", &msg);
        msgs.push(msg);
        let r = tr.challenge::<Ext5>();
        chals_msb.push(r);

        fold_msb_in_place(&mut w_cur, r);
        fold_msb_in_place(&mut w_eff, r);
        if rnd < upper {
            if let Some(l1) = proj_trk.bind_round(r) {
                debug_assert_eq!(l1.len(), w_eff.len());
                for (dst, src) in w_eff.iter_mut().zip(l1) {
                    *dst += src;
                }
            }
        }
    }

    chals_msb.reverse();
    (OpeningSumcheckMsgs::Deg2(msgs), chals_msb, w_cur[0])
}

/// Compute `[sum W_0(z) w(r_{<rnd}, 0, z), sum (2 W_1 - W_0)(z) w(r_{<rnd}, 2, z)]` directly from
/// packed `words` and dense `w_cur` (`0` `Ext5` multiplications on `w`!).
fn dense_w_dot_packed_bits(w_cur: &[Ext5], words: &[u64], chals_msb: &[Ext5]) -> [Ext5; 2] {
    let rnd = chals_msb.len();
    let n_p = 1usize << rnd;
    let half = w_cur.len() / 2;
    let sw = half / 64;
    debug_assert_eq!(words.len(), 2 * n_p * sw);
    let chals_rev: Vec<Ext5> = chals_msb.iter().rev().copied().collect();
    let alpha = eq_table(&chals_rev);
    let (w0_half, w1_half) = w_cur.split_at(half);

    let grain = (sw / (par::threads() * 4)).max(16);
    let (s00, s01, s10, s11) = par::fold_range(
        sw,
        grain,
        || {
            (
                vec![[0u128; 5]; n_p],
                vec![[0u128; 5]; n_p],
                vec![[0u128; 5]; n_p],
                vec![[0u128; 5]; n_p],
            )
        },
        |(mut a00, mut a01, mut a10, mut a11), wi| {
            let base = wi * 64;
            for p in 0..n_p {
                let mut m0 = words[(2 * p) * sw + wi];
                while m0 != 0 {
                    let b = m0.trailing_zeros() as usize;
                    m0 &= m0 - 1;
                    let r0 = w0_half[base + b].to_raw_u64s();
                    let r1 = w1_half[base + b].to_raw_u64s();
                    add_raw_u128(&mut a00[p], &r0);
                    add_raw_u128(&mut a01[p], &r1);
                }
                let mut m1 = words[(2 * p + 1) * sw + wi];
                while m1 != 0 {
                    let b = m1.trailing_zeros() as usize;
                    m1 &= m1 - 1;
                    let r0 = w0_half[base + b].to_raw_u64s();
                    let r1 = w1_half[base + b].to_raw_u64s();
                    add_raw_u128(&mut a10[p], &r0);
                    add_raw_u128(&mut a11[p], &r1);
                }
            }
            (a00, a01, a10, a11)
        },
        |(mut x00, mut x01, mut x10, mut x11), (y00, y01, y10, y11)| {
            for p in 0..n_p {
                for l in 0..5 {
                    x00[p][l] += y00[p][l];
                    x01[p][l] += y01[p][l];
                    x10[p][l] += y10[p][l];
                    x11[p][l] += y11[p][l];
                }
            }
            (x00, x01, x10, x11)
        },
    );

    let mut e0 = Ext5::ZERO;
    let mut e2 = Ext5::ZERO;
    let two = Fp::new(2);
    let four = Fp::new(4);
    for p in 0..n_p {
        let v00 = reduce_u128_ext5(s00[p]);
        let v01 = reduce_u128_ext5(s01[p]);
        let v10 = reduce_u128_ext5(s10[p]);
        let v11 = reduce_u128_ext5(s11[p]);
        e0 += alpha[p] * v00;
        let term2 = v11.mul_base(four) - (v10 + v01).mul_base(two) + v00;
        e2 += alpha[p] * term2;
    }
    [e0, e2]
}

// ---------------------------------------------------------------------------------------------
// Kernel 2: Packed-trit odd-symmetry histogram + pair round + Gruen `eq` for `ColumnKind::Ternary`

/// Number of positive half-patterns for `3^8 = 6,561` (`(3^8 - 1) / 2 = 3,280`, skipping `0`).
const TRIT_HIST_HALF: usize = 3_280;
const POW3_8: [u16; 8] = [1, 3, 9, 27, 81, 243, 729, 2187];

/// Extract the 64 base-3 pattern codes (`0..6561`) at word index `wi` across 8 packed trit slices.
#[inline]
fn extract_8trit_codes_word(pos: &[u64], neg: &[u64], sw: usize, wi: usize) -> [u16; 64] {
    let p_ws: [u64; 8] = core::array::from_fn(|u| pos[u * sw + wi]);
    let n_ws: [u64; 8] = core::array::from_fn(|u| neg[u * sw + wi]);
    let p_bytes = transpose_8x64_to_bytes(p_ws);
    let n_bytes = transpose_8x64_to_bytes(n_ws);
    let mut codes = [TRIT_HIST_HALF as u16; 64];
    for bit in 0..64 {
        let pb = p_bytes[bit];
        let nb = n_bytes[bit];
        if (pb | nb) == 0 {
            continue;
        }
        let mut c = TRIT_HIST_HALF as i32;
        let mut pm = pb;
        while pm != 0 {
            let u = pm.trailing_zeros() as usize;
            pm &= pm - 1;
            c += POW3_8[u] as i32;
        }
        let mut nm = nb;
        while nm != 0 {
            let u = nm.trailing_zeros() as usize;
            nm &= nm - 1;
            c -= POW3_8[u] as i32;
        }
        codes[bit] = c as u16;
    }
    codes
}

pub(crate) fn prove_ternary_packed<T: WordChannel>(
    tr: &mut T,
    pos: &[u64],
    neg: &[u64],
    weights: OpeningWeights<'_>,
    terms: &OpeningTerms,
    tau: &[Ext5],
) -> (OpeningSumcheckMsgs, Vec<Ext5>, Ext5) {
    let m = tau.len();
    debug_assert!(m >= 10);
    let k_hist = 3usize;
    let sw3 = pos.len() >> k_hist; // words per slice (`N / (8 * 64)`)

    // 1. Packed `8 x 8` ternary Gram matrix (`c_sq * w^2` for rounds 0..3).
    let mut gram_i64 = Some(trit_gram_matrix(pos, neg, k_hist));
    let mut gram_ext: Vec<Ext5> = Vec::new();

    // 2. Linear-form tracker (`PointEq` factored at `k = 4` -> `N / 16`!).
    enum WTernState {
        PointFactored {
            point: Vec<Ext5>,
            hi: Vec<Ext5>,
            slice_sums: Vec<Ext5>,
            lo: Vec<Ext5>,
            eval_scale: Ext5,
        },
        // Arbitrary low factors lose the point-EQ recurrence after four
        // high bits. Materialize the scaled low vector only at that boundary.
        Split { hi: Vec<Ext5>, slice_sums: Vec<Ext5>, lo: Vec<Ext5> },
        Dense(Vec<Ext5>),
    }

    let mut w_state = match weights {
        OpeningWeights::PreparedPointEq { point, k, lo, hi, slice_sums } if k == 4 => {
            WTernState::PointFactored {
                point: point.to_vec(),
                hi,
                slice_sums,
                lo,
                eval_scale: Ext5::ONE,
            }
        }
        OpeningWeights::PointEq(point) => {
            let lo = eq_table(&point[..m - 4]);
            let hi = eq_table(&point[m - 4..]);
            let slice_sums = dot_lo_ternary(pos, neg, &lo, 4);
            WTernState::PointFactored {
                point: point.to_vec(),
                hi,
                slice_sums,
                lo,
                eval_scale: Ext5::ONE,
            }
        }
        OpeningWeights::PreparedPointEq { point, .. } => {
            let lo = eq_table(&point[..m - 4]);
            let hi = eq_table(&point[m - 4..]);
            let slice_sums = dot_lo_ternary(pos, neg, &lo, 4);
            WTernState::PointFactored {
                point: point.to_vec(),
                hi,
                slice_sums,
                lo,
                eval_scale: Ext5::ONE,
            }
        }
        OpeningWeights::Factored(mut terms) if terms.len() == 1 && terms[0].hi.len() == 16 => {
            let FactoredTerm { lo, hi, slice_sums } = terms.pop().unwrap();
            let slice_sums = slice_sums.unwrap_or_else(|| dot_lo_ternary(pos, neg, &lo, 4));
            WTernState::Split { hi, slice_sums, lo }
        }
        OpeningWeights::Factored(terms) => {
            // Expand to dense (`Ternary` is opened via `PointEq` in production).
            WTernState::Dense(into_dense(terms))
        }
        OpeningWeights::Dense(v) => WTernState::Dense(v),
        OpeningWeights::Blocks { fill, .. } => WTernState::Dense(fill_weights(1 << m, &fill)),
    };

    // 3. Build `eq_tau_lo = eq_table(&tau[..m - 3])` (length `N / 8`) and accumulate the
    //    `3,280`-bucket odd-symmetry histogram `H[0..3280]` (`H[idx] += +/- eq_tau_lo[z]`).
    let mut eq_tau_lo = eq_table(&tau[..m - 3]);
    let grain = (sw3 / (par::threads() * 4)).max(16);
    let hist_u128 = par::fold_range(
        sw3,
        grain,
        || (vec![[0u128; 5]; TRIT_HIST_HALF], vec![[0u128; 5]; TRIT_HIST_HALF]),
        |(mut hp, mut hn), wi| {
            let codes = extract_8trit_codes_word(pos, neg, sw3, wi);
            let base = wi * 64;
            for bit in 0..64 {
                let c = codes[bit] as usize;
                if c == TRIT_HIST_HALF {
                    continue;
                }
                let raw = eq_tau_lo[base + bit].to_raw_u64s();
                if c > TRIT_HIST_HALF {
                    add_raw_u128(&mut hp[c - TRIT_HIST_HALF - 1], &raw);
                } else {
                    add_raw_u128(&mut hn[TRIT_HIST_HALF - 1 - c], &raw);
                }
            }
            (hp, hn)
        },
        |(mut ap, mut an), (bp, bn)| {
            for i in 0..TRIT_HIST_HALF {
                for l in 0..5 {
                    ap[i][l] += bp[i][l];
                    an[i][l] += bn[i][l];
                }
            }
            (ap, an)
        },
    );
    let hist: Vec<Ext5> = hist_u128
        .0
        .into_iter()
        .zip(hist_u128.1)
        .map(|(p, n)| reduce_u128_ext5(p) - reduce_u128_ext5(n))
        .collect();

    // Active folded values of each of the `3,280` positive half-patterns (`length 8 -> 4 -> 2 -> 1`).
    let mut pat_vals: Vec<Vec<Ext5>> = (0..TRIT_HIST_HALF)
        .map(|idx| {
            let mut code = idx + TRIT_HIST_HALF + 1;
            let mut v = Vec::with_capacity(8);
            for _ in 0..8 {
                let d = (code % 3) as i64 - 1;
                code /= 3;
                v.push(Ext5::from_base(fp_from_i64(d)));
            }
            v
        })
        .collect();

    let mut msgs = Vec::with_capacity(m);
    let mut chals_msb = Vec::with_capacity(m);
    let mut tau_scale = Ext5::ONE;
    let pts: [usize; 4] = [0, 2, 3, 4];

    // Phase A: Rounds `0, 1, 2` from the `3,280`-bucket histogram + `8x8` Gram matrix!
    for rnd in 0..k_hist {
        let g_dim = 1usize << (k_hist - rnd);
        let g_half = g_dim / 2;

        // 1. `c_sq * w^2` at `t in {0, 2, 3, 4}`.
        let (sq0, sq1, sq01) = if let Some(ref gi) = gram_i64 {
            let (mut s0, mut s1, mut s01) = (0i128, 0i128, 0i128);
            for s in 0..g_half {
                s0 += gi[s * g_dim + s] as i128;
                s1 += gi[(g_half + s) * g_dim + (g_half + s)] as i128;
                s01 += gi[s * g_dim + (g_half + s)] as i128;
            }
            (
                Ext5::from_base(fp_from_i64(s0 as i64)),
                Ext5::from_base(fp_from_i64(s1 as i64)),
                Ext5::from_base(fp_from_i64(s01 as i64)),
            )
        } else {
            let (mut s0, mut s1, mut s01) = (Ext5::ZERO, Ext5::ZERO, Ext5::ZERO);
            for s in 0..g_half {
                s0 += gram_ext[s * g_dim + s];
                s1 += gram_ext[(g_half + s) * g_dim + (g_half + s)];
                s01 += gram_ext[s * g_dim + (g_half + s)];
            }
            (s0, s1, s01)
        };
        let sq_at = |t: usize| -> Ext5 {
            let tf = Fp::new(t as u64);
            let om = Fp::ONE - tf;
            sq0.mul_base(om * om) + sq01.mul_base(Fp::new(2) * tf * om) + sq1.mul_base(tf * tf)
        };

        // 2. `c_eval * W * w` at `t in {0, 2, 3, 4}`.
        let eval_pts: [Ext5; 4] = match &w_state {
            WTernState::PointFactored { hi, slice_sums, .. } | WTernState::Split { hi, slice_sums, .. } => {
                let half = hi.len() / 2;
                let mut acc = [Ext5::ZERO; 4];
                for i in 0..half {
                    let (h0, dh) = (hi[i], hi[half + i] - hi[i]);
                    let (s0, ds) = (slice_sums[i], slice_sums[half + i] - slice_sums[i]);
                    for (pi, &t) in pts.iter().enumerate() {
                        let tf = Fp::new(t as u64);
                        acc[pi] += (h0 + dh.mul_base(tf)) * (s0 + ds.mul_base(tf));
                    }
                }
                acc
            }
            WTernState::Dense(w_cur) => dense_w_dot_packed_ternary_deg4(w_cur, pos, neg, &chals_msb),
        };

        // 3. `c_zero * eq(tau, x) * w(w^2 - 1)` from the `3,280`-bucket histogram!
        let rem_bits = k_hist - 1 - rnd;
        let eq_s = eq_table(&tau[m - k_hist..m - k_hist + rem_bits]);
        let tau_nodes = eq_bit_nodes(tau[m - 1 - rnd]);
        let mut z_acc = [Ext5::ZERO; 4];
        for idx in 0..TRIT_HIST_HALF {
            let h = hist[idx];
            if h == Ext5::ZERO {
                continue;
            }
            let pv = &pat_vals[idx];
            let mut loc = [Ext5::ZERO; 4];
            for s in 0..g_half {
                let w0 = pv[s];
                let w1 = pv[g_half + s];
                let dw = w1 - w0;
                let w2 = w1 + dw;
                let w3 = w2 + dw;
                let w4 = w3 + dw;
                let es = eq_s[s];
                loc[0] += es * (w0 * (w0.square() - Ext5::ONE));
                loc[1] += es * (w2 * (w2.square() - Ext5::ONE));
                loc[2] += es * (w3 * (w3.square() - Ext5::ONE));
                loc[3] += es * (w4 * (w4.square() - Ext5::ONE));
            }
            for pi in 0..4 {
                z_acc[pi] += h * loc[pi];
            }
        }

        let mut msg = [Ext5::ZERO; 4];
        for (pi, &t) in pts.iter().enumerate() {
            msg[pi] = terms.c_sq * sq_at(t)
                + terms.c_eval * eval_pts[pi]
                + terms.c_zero * tau_scale * tau_nodes[t] * z_acc[pi];
        }
        tr.absorb_field(b"outerlab/sc_round4", &msg);
        msgs.push(msg);
        let r = tr.challenge::<Ext5>();
        chals_msb.push(r);
        tau_scale *= eq_bit(tau[m - 1 - rnd], r);

        // Bind Gram matrix, pattern values, and `w_state`.
        if let Some(gi) = gram_i64.take() {
            gram_ext = fold_gram_i64(&gi, g_dim, r);
        } else {
            gram_ext = fold_gram_ext5(&gram_ext, g_dim, r);
        }
        for pv in &mut pat_vals {
            let half = pv.len() / 2;
            for i in 0..half {
                pv[i] = pv[i] + r * (pv[half + i] - pv[i]);
            }
            pv.truncate(half);
        }
        match &mut w_state {
            WTernState::PointFactored { hi, slice_sums, .. } | WTernState::Split { hi, slice_sums, .. } => {
                fold_msb_in_place(hi, r);
                fold_msb_in_place(slice_sums, r);
            }
            WTernState::Dense(w_cur) => {
                fold_msb_in_place(w_cur, r);
            }
        }
    }

    // `eval_pat[idx]` now holds the exact single `Ext5` value of pattern `idx + 3281` at `(r_0, r_1, r_2)`!
    let eval_pat: Vec<Ext5> = pat_vals.into_iter().map(|v| v[0]).collect();
    let pat_val = |code: u16| -> Ext5 {
        let c = code as usize;
        if c == TRIT_HIST_HALF {
            Ext5::ZERO
        } else if c > TRIT_HIST_HALF {
            eval_pat[c - TRIT_HIST_HALF - 1]
        } else {
            -eval_pat[TRIT_HIST_HALF - 1 - c]
        }
    };

    // Phase B: Round `3` (Pair Round from `eval_pat` — `w` STILL not materialized at `N/8`!)
    // Halve `eq_tau_lo` (`N/8 -> N/16`) with 0 multiplications!
    halve_eq_msb_in_place(&mut eq_tau_lo);
    let sw4 = sw3 / 2; // words per half (`N / (16 * 64)`)
    let tau_nodes3 = eq_bit_nodes(tau[m - 4]);

    let (sq3_acc, z3_acc, dense_e3) = {
        let is_dense_w = matches!(w_state, WTernState::Dense(_));
        let w_dense_ref: &[Ext5] = match &w_state {
            WTernState::Dense(v) => v,
            WTernState::PointFactored { .. } | WTernState::Split { .. } => &[],
        };
        let half_len = sw4 * 64;
        let grain4 = (sw4 / (par::threads() * 4)).max(8);
        par::fold_range(
            sw4,
            grain4,
            || ([Ext5::ZERO; 4], [Ext5::ZERO; 4], [Ext5::ZERO; 4]),
            |(mut sqa, mut za, mut ea), wi| {
                let c0 = extract_8trit_codes_word(pos, neg, sw3, wi);
                let c1 = extract_8trit_codes_word(pos, neg, sw3, sw4 + wi);
                let base = wi * 64;
                for bit in 0..64 {
                    let w0 = pat_val(c0[bit]);
                    let w1 = pat_val(c1[bit]);
                    if w0 == Ext5::ZERO && w1 == Ext5::ZERO {
                        continue;
                    }
                    let dw = w1 - w0;
                    let w2 = w1 + dw;
                    let w3 = w2 + dw;
                    let w4 = w3 + dw;
                    let et = eq_tau_lo[base + bit];

                    let w0_sq = w0.square();
                    let w2_sq = w2.square();
                    let w3_sq = w3.square();
                    let w4_sq = w4.square();

                    sqa[0] += w0_sq;
                    sqa[1] += w2_sq;
                    sqa[2] += w3_sq;
                    sqa[3] += w4_sq;

                    za[0] += et * (w0 * (w0_sq - Ext5::ONE));
                    za[1] += et * (w2 * (w2_sq - Ext5::ONE));
                    za[2] += et * (w3 * (w3_sq - Ext5::ONE));
                    za[3] += et * (w4 * (w4_sq - Ext5::ONE));

                    if is_dense_w {
                        let e0 = w_dense_ref[base + bit];
                        let e1 = w_dense_ref[half_len + base + bit];
                        let de = e1 - e0;
                        let e2 = e1 + de;
                        let e3 = e2 + de;
                        let e4 = e3 + de;
                        ea[0] += e0 * w0;
                        ea[1] += e2 * w2;
                        ea[2] += e3 * w3;
                        ea[3] += e4 * w4;
                    }
                }
                (sqa, za, ea)
            },
            |(a1, b1, c1), (a2, b2, c2)| {
                (
                    core::array::from_fn(|i| a1[i] + a2[i]),
                    core::array::from_fn(|i| b1[i] + b2[i]),
                    core::array::from_fn(|i| c1[i] + c2[i]),
                )
            },
        )
    };

    let e3_pts = match &w_state {
        WTernState::PointFactored { hi, slice_sums, .. } | WTernState::Split { hi, slice_sums, .. } => {
            debug_assert_eq!(hi.len(), 2);
            let (h0, dh) = (hi[0], hi[1] - hi[0]);
            let (s0, ds) = (slice_sums[0], slice_sums[1] - slice_sums[0]);
            core::array::from_fn(|pi| {
                let tf = Fp::new(pts[pi] as u64);
                (h0 + dh.mul_base(tf)) * (s0 + ds.mul_base(tf))
            })
        }
        WTernState::Dense(_) => dense_e3,
    };

    let msg3: [Ext5; 4] = core::array::from_fn(|pi| {
        terms.c_sq * sq3_acc[pi]
            + terms.c_eval * e3_pts[pi]
            + terms.c_zero * tau_scale * tau_nodes3[pts[pi]] * z3_acc[pi]
    });
    tr.absorb_field(b"outerlab/sc_round4", &msg3);
    msgs.push(msg3);
    let r3 = tr.challenge::<Ext5>();
    chals_msb.push(r3);
    tau_scale *= eq_bit(tau[m - 4], r3);

    // Materialize `w_cur` at length `N / 16` (`16x` smaller than `N`, `8x` smaller than old `N/2`!).
    let mut w_cur = vec![Ext5::ZERO; sw4 * 64];
    let grain_mat = (sw4 / (par::threads() * 4)).max(8);
    par::for_each_aligned_chunk_mut(&mut w_cur, 64, grain_mat, |off, chunk| {
        let start_wi = off / 64;
        let n_w = chunk.len() / 64;
        for dw in 0..n_w {
            let wi = start_wi + dw;
            let c0 = extract_8trit_codes_word(pos, neg, sw3, wi);
            let c1 = extract_8trit_codes_word(pos, neg, sw3, sw4 + wi);
            let dst = &mut chunk[dw * 64..(dw + 1) * 64];
            for bit in 0..64 {
                let w0 = pat_val(c0[bit]);
                let w1 = pat_val(c1[bit]);
                dst[bit] = w0 + r3 * (w1 - w0);
            }
        }
    });

    match &mut w_state {
        WTernState::PointFactored { hi, eval_scale, .. } => {
            *eval_scale = hi[0] + r3 * (hi[1] - hi[0]);
            hi.clear();
        }
        WTernState::Split { hi, lo, .. } => {
            let factor = hi[0] + r3 * (hi[1] - hi[0]);
            for x in lo.iter_mut() {
                *x *= factor;
            }
            w_state = WTernState::Dense(core::mem::take(lo));
        }
        WTernState::Dense(w_dense) => {
            fold_msb_in_place(w_dense, r3);
        }
    }

    // Phase C: Dense rounds `4 .. m` on `N / 16` -> `1` with Gruen `eq_tau` + `PointEq` factoring!
    for rnd in 4..m {
        let bit_idx = m - 1 - rnd;
        let half = w_cur.len() / 2;
        halve_eq_msb_in_place(&mut eq_tau_lo);
        let tau_nodes = eq_bit_nodes(tau[bit_idx]);

        let (sq_acc, e_acc, z_acc) = match &mut w_state {
            WTernState::PointFactored { point, lo, eval_scale, .. } => {
                halve_eq_msb_in_place(lo);
                let pt_nodes = eq_bit_nodes(point[bit_idx]);
                let (sqa, la, za) = if half >= 2048 {
                    let grain_d = (half / (par::threads() * 4)).max(512);
                    par::fold_range(
                        half,
                        grain_d,
                        || ([Ext5::ZERO; 4], [Ext5::ZERO; 4], [Ext5::ZERO; 4]),
                        |(mut sqa, mut la, mut za), i| {
                            let w0 = w_cur[i];
                            let w1 = w_cur[half + i];
                            let dw = w1 - w0;
                            let w2 = w1 + dw;
                            let w3 = w2 + dw;
                            let w4 = w3 + dw;
                            let et = eq_tau_lo[i];
                            let ee = lo[i];

                            let w0_sq = w0.square();
                            let w2_sq = w2.square();
                            let w3_sq = w3.square();
                            let w4_sq = w4.square();

                            sqa[0] += w0_sq;
                            sqa[1] += w2_sq;
                            sqa[2] += w3_sq;
                            sqa[3] += w4_sq;

                            la[0] += ee * w0;
                            la[1] += ee * w2;
                            la[2] += ee * w3;
                            la[3] += ee * w4;

                            za[0] += et * (w0 * (w0_sq - Ext5::ONE));
                            za[1] += et * (w2 * (w2_sq - Ext5::ONE));
                            za[2] += et * (w3 * (w3_sq - Ext5::ONE));
                            za[3] += et * (w4 * (w4_sq - Ext5::ONE));
                            (sqa, la, za)
                        },
                        |(a1, b1, c1), (a2, b2, c2)| {
                            (
                                core::array::from_fn(|i| a1[i] + a2[i]),
                                core::array::from_fn(|i| b1[i] + b2[i]),
                                core::array::from_fn(|i| c1[i] + c2[i]),
                            )
                        },
                    )
                } else {
                    let (mut sqa, mut la, mut za) = ([Ext5::ZERO; 4], [Ext5::ZERO; 4], [Ext5::ZERO; 4]);
                    for i in 0..half {
                        let w0 = w_cur[i];
                        let w1 = w_cur[half + i];
                        let dw = w1 - w0;
                        let w2 = w1 + dw;
                        let w3 = w2 + dw;
                        let w4 = w3 + dw;
                        let et = eq_tau_lo[i];
                        let ee = lo[i];

                        let w0_sq = w0.square();
                        let w2_sq = w2.square();
                        let w3_sq = w3.square();
                        let w4_sq = w4.square();

                        sqa[0] += w0_sq;
                        sqa[1] += w2_sq;
                        sqa[2] += w3_sq;
                        sqa[3] += w4_sq;

                        la[0] += ee * w0;
                        la[1] += ee * w2;
                        la[2] += ee * w3;
                        la[3] += ee * w4;

                        za[0] += et * (w0 * (w0_sq - Ext5::ONE));
                        za[1] += et * (w2 * (w2_sq - Ext5::ONE));
                        za[2] += et * (w3 * (w3_sq - Ext5::ONE));
                        za[3] += et * (w4 * (w4_sq - Ext5::ONE));
                    }
                    (sqa, la, za)
                };
                let es_pts = core::array::from_fn(|pi| *eval_scale * pt_nodes[pts[pi]] * la[pi]);
                (sqa, es_pts, za)
            }
            WTernState::Split { .. } => unreachable!("low vector materialized at round four"),
            WTernState::Dense(w_dense) => {
                if half >= 2048 {
                    let grain_d = (half / (par::threads() * 4)).max(512);
                    par::fold_range(
                        half,
                        grain_d,
                        || ([Ext5::ZERO; 4], [Ext5::ZERO; 4], [Ext5::ZERO; 4]),
                        |(mut sqa, mut ea, mut za), i| {
                            let w0 = w_cur[i];
                            let w1 = w_cur[half + i];
                            let dw = w1 - w0;
                            let w2 = w1 + dw;
                            let w3 = w2 + dw;
                            let w4 = w3 + dw;
                            let e0 = w_dense[i];
                            let e1 = w_dense[half + i];
                            let de = e1 - e0;
                            let e2 = e1 + de;
                            let e3 = e2 + de;
                            let e4 = e3 + de;
                            let et = eq_tau_lo[i];

                            let w0_sq = w0.square();
                            let w2_sq = w2.square();
                            let w3_sq = w3.square();
                            let w4_sq = w4.square();

                            sqa[0] += w0_sq;
                            sqa[1] += w2_sq;
                            sqa[2] += w3_sq;
                            sqa[3] += w4_sq;

                            ea[0] += e0 * w0;
                            ea[1] += e2 * w2;
                            ea[2] += e3 * w3;
                            ea[3] += e4 * w4;

                            za[0] += et * (w0 * (w0_sq - Ext5::ONE));
                            za[1] += et * (w2 * (w2_sq - Ext5::ONE));
                            za[2] += et * (w3 * (w3_sq - Ext5::ONE));
                            za[3] += et * (w4 * (w4_sq - Ext5::ONE));
                            (sqa, ea, za)
                        },
                        |(a1, b1, c1), (a2, b2, c2)| {
                            (
                                core::array::from_fn(|i| a1[i] + a2[i]),
                                core::array::from_fn(|i| b1[i] + b2[i]),
                                core::array::from_fn(|i| c1[i] + c2[i]),
                            )
                        },
                    )
                } else {
                    let (mut sqa, mut ea, mut za) = ([Ext5::ZERO; 4], [Ext5::ZERO; 4], [Ext5::ZERO; 4]);
                    for i in 0..half {
                        let w0 = w_cur[i];
                        let w1 = w_cur[half + i];
                        let dw = w1 - w0;
                        let w2 = w1 + dw;
                        let w3 = w2 + dw;
                        let w4 = w3 + dw;
                        let e0 = w_dense[i];
                        let e1 = w_dense[half + i];
                        let de = e1 - e0;
                        let e2 = e1 + de;
                        let e3 = e2 + de;
                        let e4 = e3 + de;
                        let et = eq_tau_lo[i];

                        let w0_sq = w0.square();
                        let w2_sq = w2.square();
                        let w3_sq = w3.square();
                        let w4_sq = w4.square();

                        sqa[0] += w0_sq;
                        sqa[1] += w2_sq;
                        sqa[2] += w3_sq;
                        sqa[3] += w4_sq;

                        ea[0] += e0 * w0;
                        ea[1] += e2 * w2;
                        ea[2] += e3 * w3;
                        ea[3] += e4 * w4;

                        za[0] += et * (w0 * (w0_sq - Ext5::ONE));
                        za[1] += et * (w2 * (w2_sq - Ext5::ONE));
                        za[2] += et * (w3 * (w3_sq - Ext5::ONE));
                        za[3] += et * (w4 * (w4_sq - Ext5::ONE));
                    }
                    (sqa, ea, za)
                }
            }
        };

        let msg: [Ext5; 4] = core::array::from_fn(|pi| {
            terms.c_sq * sq_acc[pi]
                + terms.c_eval * e_acc[pi]
                + terms.c_zero * tau_scale * tau_nodes[pts[pi]] * z_acc[pi]
        });
        tr.absorb_field(b"outerlab/sc_round4", &msg);
        msgs.push(msg);
        let r = tr.challenge::<Ext5>();
        chals_msb.push(r);
        tau_scale *= eq_bit(tau[bit_idx], r);

        fold_msb_in_place(&mut w_cur, r);
        match &mut w_state {
            WTernState::PointFactored { point, eval_scale, .. } => {
                *eval_scale *= eq_bit(point[bit_idx], r);
            }
            WTernState::Split { .. } => unreachable!("low vector materialized at round four"),
            WTernState::Dense(w_dense) => {
                fold_msb_in_place(w_dense, r);
            }
        }
    }

    chals_msb.reverse();
    (OpeningSumcheckMsgs::Deg4(msgs), chals_msb, w_cur[0])
}

/// Evaluate `W_cur * w` at `t in {0, 2, 3, 4}` for dense `w_cur` against packed ternary `(pos, neg)`
/// at early round `rnd < 3`.
fn dense_w_dot_packed_ternary_deg4(
    w_cur: &[Ext5],
    pos: &[u64],
    neg: &[u64],
    chals_msb: &[Ext5],
) -> [Ext5; 4] {
    let rnd = chals_msb.len();
    let n_p = 1usize << rnd;
    let half = w_cur.len() / 2;
    let sw = half / 64;
    let chals_rev: Vec<Ext5> = chals_msb.iter().rev().copied().collect();
    let alpha = eq_table(&chals_rev);
    let (w0_half, w1_half) = w_cur.split_at(half);
    let pts: [usize; 4] = [0, 2, 3, 4];

    let mut acc = [Ext5::ZERO; 4];
    for p in 0..n_p {
        let mut s00 = Ext5::ZERO;
        let mut s01 = Ext5::ZERO;
        let mut s10 = Ext5::ZERO;
        let mut s11 = Ext5::ZERO;
        for wi in 0..sw {
            let base = wi * 64;
            let mut mp0 = pos[(2 * p) * sw + wi];
            while mp0 != 0 {
                let b = mp0.trailing_zeros() as usize;
                mp0 &= mp0 - 1;
                s00 += w0_half[base + b];
                s01 += w1_half[base + b];
            }
            let mut mn0 = neg[(2 * p) * sw + wi];
            while mn0 != 0 {
                let b = mn0.trailing_zeros() as usize;
                mn0 &= mn0 - 1;
                s00 -= w0_half[base + b];
                s01 -= w1_half[base + b];
            }
            let mut mp1 = pos[(2 * p + 1) * sw + wi];
            while mp1 != 0 {
                let b = mp1.trailing_zeros() as usize;
                mp1 &= mp1 - 1;
                s10 += w0_half[base + b];
                s11 += w1_half[base + b];
            }
            let mut mn1 = neg[(2 * p + 1) * sw + wi];
            while mn1 != 0 {
                let b = mn1.trailing_zeros() as usize;
                mn1 &= mn1 - 1;
                s10 -= w0_half[base + b];
                s11 -= w1_half[base + b];
            }
        }
        let a = alpha[p];
        for (pi, &t) in pts.iter().enumerate() {
            let tf = Fp::new(t as u64);
            let om = Fp::ONE - tf;
            let val = s00.mul_base(om * om) + (s01 + s10).mul_base(om * tf) + s11.mul_base(tf * tf);
            acc[pi] += a * val;
        }
    }
    acc
}

// ---------------------------------------------------------------------------------------------
// Kernel 3: Exact Fp / Ext5 MSB-first fallback (`GeneralFp` + adversarial raw-limb witnesses)

fn prove_opening_sumcheck_fp_fallback<T: WordChannel>(
    tr: &mut T,
    w_base: &[Fp],
    weights: OpeningWeights<'_>,
    terms: &OpeningTerms,
    fastbool: Option<(&FastBoolForward, &[Ext5; FASTBOOL_OUT_LEN])>,
    tau: &[Ext5],
) -> (OpeningSumcheckMsgs, Vec<Ext5>, Ext5) {
    let m = w_base.len().trailing_zeros() as usize;
    let mut w_eval = match weights {
        OpeningWeights::PointEq(pt) | OpeningWeights::PreparedPointEq { point: pt, .. } => eq_table(pt),
        OpeningWeights::Factored(terms) => into_dense(terms),
        OpeningWeights::Dense(v) => v,
        OpeningWeights::Blocks { fill, .. } => fill_weights(w_base.len(), &fill),
    };
    let mut eq_tau = if terms.zero == ZeroCheck::Trit { eq_table(tau) } else { Vec::new() };
    let mut proj_trk = fastbool.map(|(fwd, lam)| FastBoolSumcheckTrack::new(fwd, lam));
    let upper = fastbool.map_or(0, |(fwd, _)| fwd.cores.params.upper_vars());
    let mut w_proj_1: Option<Vec<Ext5>> = None;

    let is_deg4 = terms.zero == ZeroCheck::Trit;
    let mut msgs2 = Vec::with_capacity(if is_deg4 { 0 } else { m });
    let mut msgs4 = Vec::with_capacity(if is_deg4 { m } else { 0 });
    let mut chals_msb = Vec::with_capacity(m);

    // Round 0 reads `w_base: &[Fp]` directly (MSB-first halves `w_base[..half]`, `w_base[half..]`).
    let half0 = w_base.len() / 2;
    let tf: [Fp; 5] = core::array::from_fn(|t| Fp::new(t as u64));
    let r0 = if !is_deg4 {
        let [mut e0, mut e2] = par::fold_range(
            half0,
            2048,
            || [Ext5::ZERO; 2],
            |[mut a0, mut a2], i| {
                let w0 = w_base[i];
                let w1 = w_base[half0 + i];
                let dw = w1 - w0;
                let w2 = w1 + dw;
                let we0 = w_eval[i];
                let we1 = w_eval[half0 + i];
                let we2 = we1 + we1 - we0;
                a0 += terms.summand(Ext5::from_base(w0), we0, Ext5::ZERO);
                a2 += terms.summand(Ext5::from_base(w2), we2, Ext5::ZERO);
                [a0, a2]
            },
            |[x0, x2], [y0, y2]| [x0 + y0, x2 + y2],
        );
        if let Some(ref trk) = proj_trk {
            let [p0, p2] = trk.round_evals();
            e0 += p0;
            e2 += p2;
        }
        let msg = [e0, e2];
        tr.absorb_field(b"outerlab/sc_round2", &msg);
        msgs2.push(msg);
        tr.challenge::<Ext5>()
    } else {
        let evals = par::fold_range(
            half0,
            2048,
            || [Ext5::ZERO; 4],
            |mut acc, i| {
                let w0 = w_base[i];
                let dw = w_base[half0 + i] - w0;
                let we0 = w_eval[i];
                let dwe = w_eval[half0 + i] - we0;
                let t0 = eq_tau[i];
                let dt = eq_tau[half0 + i] - t0;
                for (pi, &t) in [0usize, 2, 3, 4].iter().enumerate() {
                    let wt = w0 + tf[t] * dw;
                    let wet = we0 + dwe.mul_base(tf[t]);
                    let tt = t0 + dt.mul_base(tf[t]);
                    acc[pi] += terms.summand(Ext5::from_base(wt), wet, tt);
                }
                acc
            },
            |a, b| core::array::from_fn(|i| a[i] + b[i]),
        );
        tr.absorb_field(b"outerlab/sc_round4", &evals);
        msgs4.push(evals);
        tr.challenge::<Ext5>()
    };
    chals_msb.push(r0);

    let mut w_cur: Vec<Ext5> = par::map_range(half0, 4096, |i| {
        Ext5::from_base(w_base[i]) + r0.mul_base(w_base[half0 + i] - w_base[i])
    });
    fold_msb_in_place(&mut w_eval, r0);
    if is_deg4 {
        fold_msb_in_place(&mut eq_tau, r0);
    }
    if let Some(ref mut trk) = proj_trk {
        if let Some(l1) = trk.bind_round(r0) {
            w_proj_1 = Some(l1);
        }
    }

    for rnd in 1..m {
        let half = w_cur.len() / 2;
        let r = if !is_deg4 {
            let [mut e0, mut e2] = par::fold_range(
                half,
                2048,
                || [Ext5::ZERO; 2],
                |[mut a0, mut a2], i| {
                    let w0 = w_cur[i];
                    let w1 = w_cur[half + i];
                    let w2 = w1 + w1 - w0;
                    let we0 = w_eval[i];
                    let we1 = w_eval[half + i];
                    let we2 = we1 + we1 - we0;
                    let (aux0, aux2) = if let Some(ref wp) = w_proj_1 {
                        let p0 = wp[i];
                        let p1 = wp[half + i];
                        (p0, p1 + p1 - p0)
                    } else {
                        (Ext5::ZERO, Ext5::ZERO)
                    };
                    a0 += terms.summand(w0, we0, aux0);
                    a2 += terms.summand(w2, we2, aux2);
                    [a0, a2]
                },
                |[x0, x2], [y0, y2]| [x0 + y0, x2 + y2],
            );
            if rnd < upper {
                if let Some(ref trk) = proj_trk {
                    let [p0, p2] = trk.round_evals();
                    e0 += p0;
                    e2 += p2;
                }
            }
            let msg = [e0, e2];
            tr.absorb_field(b"outerlab/sc_round2", &msg);
            msgs2.push(msg);
            tr.challenge::<Ext5>()
        } else {
            let evals = par::fold_range(
                half,
                2048,
                || [Ext5::ZERO; 4],
                |mut acc, i| {
                    let w0 = w_cur[i];
                    let dw = w_cur[half + i] - w0;
                    let we0 = w_eval[i];
                    let dwe = w_eval[half + i] - we0;
                    let t0 = eq_tau[i];
                    let dt = eq_tau[half + i] - t0;
                    for (pi, &t) in [0usize, 2, 3, 4].iter().enumerate() {
                        let wt = w0 + dw.mul_base(tf[t]);
                        let wet = we0 + dwe.mul_base(tf[t]);
                        let tt = t0 + dt.mul_base(tf[t]);
                        acc[pi] += terms.summand(wt, wet, tt);
                    }
                    acc
                },
                |a, b| core::array::from_fn(|i| a[i] + b[i]),
            );
            tr.absorb_field(b"outerlab/sc_round4", &evals);
            msgs4.push(evals);
            tr.challenge::<Ext5>()
        };
        chals_msb.push(r);
        fold_msb_in_place(&mut w_cur, r);
        fold_msb_in_place(&mut w_eval, r);
        if is_deg4 {
            fold_msb_in_place(&mut eq_tau, r);
        }
        if let Some(ref mut wp) = w_proj_1 {
            fold_msb_in_place(wp, r);
        } else if rnd < upper {
            if let Some(ref mut trk) = proj_trk {
                if let Some(l1) = trk.bind_round(r) {
                    w_proj_1 = Some(l1);
                }
            }
        }
    }

    chals_msb.reverse();
    let msgs = if is_deg4 { OpeningSumcheckMsgs::Deg4(msgs4) } else { OpeningSumcheckMsgs::Deg2(msgs2) };
    (msgs, chals_msb, w_cur[0])
}

#[cfg(test)]
mod tests {
    use dsig_field::poly::{eq_eval, mle_eval, mle_eval_base};
    use dsig_field::rng::SplitMix64;
    use dsig_field::transcript::Transcript;

    use super::*;
    use crate::fastbool::{FastBoolParams, forward_packed_bits, sample_fastbool_lambda};
    use crate::ring71::fp_from_signed;

    #[test]
    fn swar_transpose_8x64_matches_reference() {
        let mut rng = SplitMix64::new(0x5A5A_1234);
        for _ in 0..32 {
            let ws: [u64; 8] = core::array::from_fn(|_| rng.next_u64());
            let got = transpose_8x64_to_bytes(ws);
            for bit in 0..64 {
                let mut exp = 0u8;
                for b in 0..8 {
                    exp |= (((ws[b] >> bit) & 1) as u8) << b;
                }
                assert_eq!(got[bit], exp);
            }
        }
    }

    #[test]
    fn fastbool_packed_sumcheck_matches_exact_fallback_across_all_weight_modes() {
        let m = 12usize;
        let n = 1usize << m;
        let fb_params = FastBoolParams::for_num_vars(m).unwrap();
        let mut rng = SplitMix64::new(0xB001_CAFE);
        let words: Vec<u64> = (0..n / 64).map(|_| rng.next_u64()).collect();
        let evals: Vec<Fp> = (0..n).map(|i| Fp::from(((words[i >> 6] >> (i & 63)) & 1) == 1)).collect();
        let wt: u64 = words.iter().map(|w| w.count_ones() as u64).sum();
        let packed = PackedWitness::Bits(words.clone());

        let mut tr_fwd = Transcript::new(b"fb-sc-test");
        let fwd = forward_packed_bits(fb_params, &words, &mut tr_fwd);
        let lambda = sample_fastbool_lambda(&mut tr_fwd);
        let terms = OpeningTerms {
            c_sq: rng.ext5(),
            c_eval: rng.ext5(),
            c_zero: rng.ext5(),
            zero: ZeroCheck::FastBool,
        };

        // 1. PointEq vs fallback
        let point: Vec<Ext5> = (0..m).map(|_| rng.ext5()).collect();
        let (v_prep, prep_w) = prepare_point_eq_bits(&words, &point, fastbool_point_eq_k(m, fb_params.upper_vars()));
        assert_eq!(v_prep, mle_eval_base(&evals, &point));
        let claim = terms.c_sq.mul_base(Fp::new(wt)) + terms.c_eval * v_prep + fwd.proof.dot_lambda(&lambda);

        let (msgs_fast, z_fast, fin_fast) = prove_opening_sumcheck(
            &mut Transcript::new(b"sc-pt"),
            &evals,
            &packed,
            prep_w,
            &terms,
            Some((&fwd, &lambda)),
            &[],
        );
        let (msgs_ref, z_ref, fin_ref) = prove_opening_sumcheck_fp_fallback(
            &mut Transcript::new(b"sc-pt"),
            &evals,
            OpeningWeights::PointEq(&point),
            &terms,
            Some((&fwd, &lambda)),
            &[],
        );
        assert_eq!(msgs_fast, msgs_ref, "PointEq FastBool packed msgs must match exact fallback bit-for-bit");
        assert_eq!(z_fast, z_ref);
        assert_eq!(fin_fast, fin_ref);

        let upper = fb_params.upper_vars();
        for k in [upper.saturating_sub(1), upper, upper + 1] {
            if k > m - 6 { continue; }
            let (_, prepared) = prepare_point_eq_bits(&words, &point, k);
            let (msgs, z, fin) = prove_opening_sumcheck(
                &mut Transcript::new(b"sc-pt"), &evals, &packed, prepared, &terms,
                Some((&fwd, &lambda)), &[],
            );
            assert_eq!(msgs, msgs_ref);
            assert_eq!(z, z_ref);
            assert_eq!(fin, fin_ref);
        }
        let (v_final, z_v) = verify_opening_sumcheck(&mut Transcript::new(b"sc-pt"), claim, &msgs_fast);
        assert_eq!(z_v, z_fast);
        let w_lam_z = fwd.cores.eval_weight_at(&lambda, &z_v);
        assert_eq!(terms.summand(fin_fast, eq_eval(&point, &z_v), w_lam_z), v_final);

        // 2. Factored (`l2 = 2`, mimicking BridgeClaim!) vs fallback
        let lo: Vec<Ext5> = (0..n / 4).map(|_| rng.ext5()).collect();
        let hi: Vec<Ext5> = (0..4).map(|_| rng.ext5()).collect();
        let mut dense = Vec::with_capacity(n);
        for &h in &hi {
            for &l in &lo {
                dense.push(h * l);
            }
        }
        let (v_fac, fac_w) = prepare_factored_bits(&words, vec![(lo, hi)]);
        let v_direct: Ext5 = dense.iter().zip(&evals).map(|(&w, &b)| w.mul_base(b)).sum();
        assert_eq!(v_fac, v_direct);
        let claim_fac = terms.c_sq.mul_base(Fp::new(wt)) + terms.c_eval * v_fac + fwd.proof.dot_lambda(&lambda);

        let (msgs_fac, z_fac, fin_fac) = prove_opening_sumcheck(
            &mut Transcript::new(b"sc-fac"),
            &evals,
            &packed,
            fac_w,
            &terms,
            Some((&fwd, &lambda)),
            &[],
        );
        let (msgs_dref, z_dref, fin_dref) = prove_opening_sumcheck_fp_fallback(
            &mut Transcript::new(b"sc-fac"),
            &evals,
            OpeningWeights::Dense(dense.clone()),
            &terms,
            Some((&fwd, &lambda)),
            &[],
        );
        assert_eq!(msgs_fac, msgs_dref, "Factored FastBool packed msgs must match exact fallback");
        assert_eq!(z_fac, z_dref);
        assert_eq!(fin_fac, fin_dref);
        let (v_fin_fac, z_vfac) = verify_opening_sumcheck(&mut Transcript::new(b"sc-fac"), claim_fac, &msgs_fac);
        assert_eq!(
            terms.summand(fin_fac, mle_eval(&dense, &z_vfac), fwd.cores.eval_weight_at(&lambda, &z_vfac)),
            v_fin_fac
        );

        // 3. Factored with `k_hi == 0` (`l2 = 0`, mimicking `DEFAULT_SLAB_BRIDGE_L2 = 0`)!
        let (v_f0, fac0_w) = prepare_factored_bits(&words, vec![(dense.clone(), vec![Ext5::ONE])]);
        assert_eq!(v_f0, v_direct);
        let (msgs_f0, z_f0, fin_f0) = prove_opening_sumcheck(
            &mut Transcript::new(b"sc-fac"),
            &evals,
            &packed,
            fac0_w,
            &terms,
            Some((&fwd, &lambda)),
            &[],
        );
        assert_eq!(msgs_f0, msgs_dref, "l2=0 Factored FastBool packed msgs must match exact fallback");
        assert_eq!(z_f0, z_dref);
        assert_eq!(fin_f0, fin_dref);

        // The same weights made in blocks: the claim, the messages and the point of the dense table.
        let blocks = || -> WeightBlocks<'_> { Box::new(|at, out: &mut [Ext5]| out.copy_from_slice(&dense[at..at + out.len()])) };
        let (v_blocks, weights) = prepare_block_bits(&words, upper, blocks());
        assert_eq!(v_blocks, v_direct);
        let by_blocks = prove_opening_sumcheck(
            &mut Transcript::new(b"sc-fac"), &evals, &packed, weights, &terms, Some((&fwd, &lambda)), &[],
        );
        assert_eq!(by_blocks, (msgs_dref.clone(), z_dref.clone(), fin_dref));
        for k in 0..=6 {
            let mut direct = vec![Ext5::ZERO; 1 << (2 * k)];
            for (at, c) in direct.iter_mut().enumerate() {
                let (u, v, len) = (at >> k, at & ((1 << k) - 1), n >> k);
                *c = (0..len).map(|z| dense[u * len + z].mul_base(evals[v * len + z])).sum();
            }
            assert_eq!(cross_gram(&words, k, &blocks()), direct, "cross table of 2^{k} slices");
        }

        // 4. Three-term factored forms, split inside the packed phase (`k_hi = 3`), at its end
        // (`k_hi = 6 = k_mat`) and above it (`k_hi = 7`, expanded), each against the dense table.
        for k_hi in [3usize, 6, 7] {
            let terms_w: Vec<(Vec<Ext5>, Vec<Ext5>)> = (0..3)
                .map(|j| {
                    let lo: Vec<Ext5> = (0..n >> k_hi).map(|_| rng.ext5()).collect();
                    // A zero half in one term, as the Dovetail hash and word terms have.
                    let hi: Vec<Ext5> =
                        (0..1usize << k_hi).map(|u| if j == 1 && u < 1 << (k_hi - 1) { Ext5::ZERO } else { rng.ext5() }).collect();
                    (lo, hi)
                })
                .collect();
            let dense3 = expand_factored(terms_w.iter().map(|(lo, hi)| (&lo[..], &hi[..])));
            let w3 = if k_hi <= m - 6 {
                let (v3, w3) = prepare_factored_bits(&words, terms_w);
                assert_eq!(v3, dense3.iter().zip(&evals).map(|(&w, &b)| w.mul_base(b)).sum::<Ext5>());
                w3
            } else {
                // Slices narrower than a word: no slice sums, the sumcheck expands the terms.
                OpeningWeights::Factored(terms_w.into_iter().map(|(lo, hi)| FactoredTerm { lo, hi, slice_sums: None }).collect())
            };
            let fac3 = prove_opening_sumcheck(
                &mut Transcript::new(b"sc-fac3"), &evals, &packed, w3, &terms, Some((&fwd, &lambda)), &[],
            );
            let ref3 = prove_opening_sumcheck_fp_fallback(
                &mut Transcript::new(b"sc-fac3"), &evals, OpeningWeights::Dense(dense3), &terms, Some((&fwd, &lambda)), &[],
            );
            assert_eq!(fac3, ref3, "three-term factored msgs at k_hi = {k_hi}");
        }
    }

    #[test]
    fn ternary_packed_histogram_sumcheck_matches_exact_fallback() {
        let m = 12usize;
        let n = 1usize << m;
        let mut rng = SplitMix64::new(0x7E24_9999);
        let mut pos = vec![0u64; n / 64];
        let mut neg = vec![0u64; n / 64];
        let mut evals = vec![Fp::ZERO; n];
        let mut wt = 0u64;
        for wi in 0..n / 64 {
            let r0 = rng.next_u64();
            let r1 = rng.next_u64();
            pos[wi] = r0 & !r1;
            neg[wi] = r0 & r1;
            for b in 0..64 {
                let idx = wi * 64 + b;
                if ((pos[wi] >> b) & 1) == 1 {
                    evals[idx] = Fp::ONE;
                    wt += 1;
                } else if ((neg[wi] >> b) & 1) == 1 {
                    evals[idx] = fp_from_signed(-1);
                    wt += 1;
                }
            }
        }
        let packed = PackedWitness::Ternary { pos: pos.clone(), neg: neg.clone() };
        let point: Vec<Ext5> = (0..m).map(|_| rng.ext5()).collect();
        let tau: Vec<Ext5> = (0..m).map(|_| rng.ext5()).collect();
        let terms = OpeningTerms {
            c_sq: rng.ext5(),
            c_eval: rng.ext5(),
            c_zero: rng.ext5(),
            zero: ZeroCheck::Trit,
        };

        let (v_prep, prep_w) = prepare_point_eq_ternary(&pos, &neg, &point);
        assert_eq!(v_prep, mle_eval_base(&evals, &point));
        let claim = terms.c_sq.mul_base(Fp::new(wt)) + terms.c_eval * v_prep;

        let (msgs_fast, z_fast, fin_fast) = prove_opening_sumcheck(
            &mut Transcript::new(b"sc-trit"),
            &evals,
            &packed,
            prep_w,
            &terms,
            None,
            &tau,
        );
        let (msgs_ref, z_ref, fin_ref) = prove_opening_sumcheck_fp_fallback(
            &mut Transcript::new(b"sc-trit"),
            &evals,
            OpeningWeights::PointEq(&point),
            &terms,
            None,
            &tau,
        );
        assert_eq!(msgs_fast, msgs_ref, "Ternary packed histogram msgs must match exact fallback bit-for-bit");
        assert_eq!(z_fast, z_ref);
        assert_eq!(fin_fast, fin_ref);

        let lo: Vec<_> = (0..n/16).map(|_| rng.ext5()).collect();
        let hi: Vec<_> = (0..16).map(|_| rng.ext5()).collect();
        let dense: Vec<_> = hi.iter().flat_map(|h| lo.iter().map(move |l| *h * *l)).collect();
        let (_, factors) = prepare_factored_ternary(&pos, &neg, vec![(lo, hi)]);
        let factored = prove_opening_sumcheck(
            &mut Transcript::new(b"sc-fac"), &evals, &packed, factors, &terms, None, &tau,
        );
        let expanded = prove_opening_sumcheck_fp_fallback(
            &mut Transcript::new(b"sc-fac"), &evals, OpeningWeights::Dense(dense), &terms, None, &tau,
        );
        assert_eq!(factored, expanded);
        let (v_final, z_v) = verify_opening_sumcheck(&mut Transcript::new(b"sc-trit"), claim, &msgs_fast);
        assert_eq!(z_v, z_fast);
        assert_eq!(terms.summand(fin_fast, eq_eval(&point, &z_v), eq_eval(&tau, &z_v)), v_final);
    }
}
