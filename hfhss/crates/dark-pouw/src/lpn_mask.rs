// SPDX-License-Identifier: Apache-2.0 OR MIT
//! LPN-masked delegation of `X W` for a public integer weight `W`, after Braverman-Newman's Protocol 1
//! (arXiv 2502.13060, "trapdoored matrices"), over `F_p`, `p = M31 = 2^31 - 1`, with three custodians.
//!
//! ## Construction
//! Public: `L^T in F_p^{n1 x K}` expanded from a public seed, and the weight hint `L^T W in F_p^{n1 x N}`
//! (computable by anyone; [`LpnWeightHint`], which owns the weight it was computed from). Custodian `c`, per batch
//! of `T` rows and before any input exists ([`LpnCustodian::offline`]):
//!
//! * `H_c in F_p^{T x n1}` uniform and `S_c in F_p^{T x K}` with exactly `t` non-zero entries per row, at uniform
//!   distinct positions with uniform values in `F_p^*`;
//! * the mask `M_c = H_c L^T + S_c` and the correction `C_c = H_c (L^T W) + S_c W`.
//!
//! Online: custodian `c` holds an additive share `x_c` of the `int8` input (`sum_c x_c = X mod p`) and sends
//! `x_c + M_c` to the miner, which multiplies `X' = sum_c (x_c + M_c)` by `W` and returns `Y = X' W mod p`. Each
//! custodian computes its own probe partial `(x_c + M_c) (W r_l)` from the message it sent
//! ([`LpnSettleKey::partial`]), and the custodians accept `Y` when `Y r_l` equals the sum of the three partials for
//! every probe ([`LpnSettleKey::settle`]). Custodian 0 then holds `Y - C_0`, the others `-C_c`. These sum to
//! `X W mod p`, and `|X W| < p / 2` (checked from the weight's entries when the hint is built) makes the centered
//! lift exact ([`reconstruct`]). Nothing is rounded: the sparse noise is cancelled exactly because `S_c W` costs
//! `t N` operations, which is what makes LPN noise cheaper here than LWE noise.
//!
//! ## Trust boundary
//! The reference verifier holds every probe set, receives raw `Y`, and constructs all three
//! correction views in one process. The views below describe separated protocol roles. A host
//! with access to the verifier's memory observes the combined state.
//!
//! ## Who knows what in the separated-role model
//! * Miner: `L`, `W`, `X'`. Against the miner plus any one custodian `c`, `X' - (x_c + M_c)` still contains the
//!   two other masks, each an LPN sample `h L^T + s` with fresh `h` and `s` per row. Under decisional LPN over
//!   `F_p` (dimension `n1`, `K` samples, `t` errors, public `L` shared by all rows: a hybrid over rows), `X'` is
//!   indistinguishable from uniform whatever `X` is.
//! * Custodian `c`: its share `x_c` (uniform), its own `H_c, S_c`, and the shares it holds. Before Custodian 0 sees
//!   the settled product `Y`, pair `{1, 2}` masks it as `Y + m_{12} mod p` (and Custodian 1 subtracts `m_{12}` from its
//!   correction share), so even on full-row-rank `N >= K` projections (`gate|up`) Custodian 0 never sees raw `Y` and
//!   cannot right-invert `W` to recover `X'`.
//! * Integrity against the miner plus at most one corrupt custodian: each of the three custodian pairs
//!   `S_p = {p, (p + 1) % 3}` co-holds [`LPN_PROBES`] secret probes `r^{(p)}_l` (and `W r^{(p)}_l`) that the third
//!   custodian `(p + 2) % 3` never sees. Any forged `Y` must pass all three pair probe sets; even if the miner
//!   colludes with corrupt custodian `c` and chooses `dY` in the nullspace of all `2 * LPN_PROBES` probes known to `c`,
//!   the honest pair `S_{(c+1)%3}` rejects it except with probability `<= p^-4 < 2^-123` (`lpn_settlement_sound` and
//!   `lpn_wrong_output_rare` in `lean/Hfhss/LpnMask.lean`). A key that rejects once is retired ([`LpnReject::Retired`])
//!   and settlements under one key are serialized, so the adversary gets one wrong attempt per key. Privacy holds
//!   against the miner plus one deviating custodian.
//!
//! ## Parameters
//! `n1` is set by an [`LpnProfile`] (default [`LpnProfile::Everyday80`], `n1 = 256`; [`LpnProfile::Standard128`]
//! `n1 = 512` and the pre-profile [`LpnProfile::Legacy1024`] are kept side by side); `t` is the least weight for
//! which every dual word of `L^T` that plausibly exists misses the noise with probability `<= 2^-130`
//! ([`LpnParams::for_profile`]). The public hint `L^T W` is `n1 x N` words per weight, so `n1` sets the hint size
//! linearly, while `t` grows as `1 / n1`; the Prange cost rises with `t / K`, so a smaller `n1` also raises the ISD
//! bound ([`LpnParams::prange_log2`]).
//!
//! The dual distinguisher: for `v != 0` with `L^T v = 0`, `v . (h L^T + s) = v . s`, which is `0` with probability
//! `q(m) + (1 - q(m)) / p` for `m = |supp(v)|` and `q(m) = C(K - m, t) / C(K, t)` (exact-weight noise), against
//! `1 / p` for a uniform row. The advantage per check is `q(m)`, so one excess zero needs about `1 / q(m)` checks,
//! counted over (row, dual vector) pairs: one `v` can be reused on every row, and sharing `L` across rows does not
//! change the count because each row has its own `h` and `s`. Weight-`(n1 + 1)` words are free (one elimination on
//! `n1 + 1` columns), but a random `[K, K - n1]` code over a large field also has lighter words, around weight
//! `900`. [`LpnParams::dual_floor`] is the weight `m*` below which dual words exist with probability at most `2^-40`
//! over `L` (first moment: `C(K, w) (p - 1)^(w - 1) / p^n1` projective words of weight `w`), and
//! `t` is chosen so that `q(m*) <= 2^-130`, treating the light words as free to find. Lee-Brickell
//! information-set decoding, the best attack the `CryptographicEstimators` `SDFqEstimator` finds over `F_{M31}`,
//! costs more (`spikes/lpn_mask_estimate.py`). Both attacks are run at small size in the tests below, and their
//! measured success rates match these formulas.
//!
//! The assumption is standard decisional LPN over a large prime field in the few-samples regime (`K` samples per
//! secret). It is not LWE: the estimate here is the dual bound and the estimator's ISD figure, not a lattice
//! estimate, and no reduction to a worst-case problem is claimed.

use crate::bonsai_ternary_pouw::IntWeight;
use crate::limb_gemm::gemm_at_w;
use crate::par::{par_chunks_mut, par_map};
use crate::proof_freivalds::{weight_digest_i8, Settled, SettledRelation};
use crate::xof::{ds, BatchCounter, Digest, SeedSource, Ts};
use std::sync::{Arc, Mutex};

mod expand_convolute;
mod profile;
pub use expand_convolute::{EcMatrix, EC_B_WEIGHT, EC_COL_WEIGHT_MAX, EC_WINDOW};
pub use profile::{bonsai27b_64l_trunk_shapes, trunk_hint_bytes, LpnProfile, ProfileReport};

/// `M31 = 2^31 - 1`.
pub const P31: u64 = (1 << 31) - 1;
/// Required `-log2` of the dual distinguisher's advantage per check.
pub const DUAL_BITS: f64 = 130.0;
/// `-log2` of the expected number of dual words lighter than [`LpnParams::dual_floor`].
pub const DUAL_FLOOR_SLACK: f64 = 40.0;
/// Secret Freivalds probes per settlement.
pub const LPN_PROBES: usize = 4;
/// Largest `|x|` of an input entry: every `i8`, including `-128`.
pub const X_ABS_MAX: u64 = 128;

#[inline(always)]
pub fn red31(x: u64) -> u64 {
    let r = (x & P31) + (x >> 31);
    let r = (r & P31) + (r >> 31);
    if r >= P31 { r - P31 } else { r }
}

#[inline(always)]
pub fn red31_i64(x: i64) -> u64 {
    let r = red31(x.unsigned_abs());
    if x < 0 && r != 0 { P31 - r } else { r }
}

#[inline(always)]
fn add31(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= P31 { s - P31 } else { s }
}

#[inline(always)]
fn sub31(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + P31 - b }
}

/// `(K, n1, t)` of one LPN instance family.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LpnParams {
    pub k: usize,
    pub n1: usize,
    pub t: usize,
}

impl LpnParams {
    /// `log2 q(m) = log2 (C(K - m, t) / C(K, t)) = sum_{i < m} log2 ((K - t - i) / (K - i))`: the probability that an
    /// exact-weight-`t` error misses a fixed `m`-set, the advantage of one dual check with a weight-`m` word.
    pub fn miss_log2(&self, m: usize) -> f64 {
        assert!(m + self.t < self.k, "miss_log2 needs m + t < K");
        let (k, t) = (self.k as f64, self.t as f64);
        (0..m).map(|i| ((k - t - i as f64) / (k - i as f64)).log2()).sum()
    }

    /// The weight `m*` at which the running first-moment sum `sum_{w <= m*} C(K, w) (p - 1)^(w - 1) / p^n1` (expected
    /// projective dual words of `L^T` for a uniform `L`) first exceeds `2^-DUAL_FLOOR_SLACK`: dual words of weight
    /// `< m*` exist with probability at most `2^-DUAL_FLOOR_SLACK`, so `m*` is the lightest weight to size `t` for.
    pub fn dual_floor(&self) -> usize {
        let (lp, lp1) = ((P31 as f64).log2(), ((P31 - 1) as f64).log2());
        let mut lg_choose = 0f64; // log2 C(K, w)
        let mut acc = f64::NEG_INFINITY; // log2 of the running sum
        for w in 1..=self.k {
            lg_choose += ((self.k - w + 1) as f64 / w as f64).log2();
            let e = lg_choose + (w - 1) as f64 * lp1 - self.n1 as f64 * lp;
            let next = if acc == f64::NEG_INFINITY { e } else { acc.max(e) + (1.0 + 2f64.powf(-(acc - e).abs())).log2() };
            if next > -DUAL_FLOOR_SLACK {
                return w;
            }
            acc = next;
        }
        self.k
    }

    /// The dual distinguisher's advantage per check at the weight floor: `log2 q(dual_floor)`.
    pub fn dual_log2(&self) -> f64 {
        self.miss_log2(self.dual_floor())
    }

    /// The shipping parameters at depth `k`: [`LpnProfile::default`].
    pub fn deployed(k: usize) -> Self {
        Self::for_profile(LpnProfile::default(), k)
    }

    /// `n1 = profile.n1()` and the least `t` with [`Self::dual_log2`] `<= -DUAL_BITS`.
    pub fn for_profile(profile: LpnProfile, k: usize) -> Self {
        Self::for_profile_n1(profile.n1(), k)
    }

    /// The least `t` meeting the dual bound for an arbitrary `n1` (a profile's `n1` or a candidate such as `384`).
    pub fn for_profile_n1(n1: usize, k: usize) -> Self {
        assert!(k > 2 * n1, "K = {k} too small for n1 = {n1}");
        let mut p = Self { k, n1, t: 1 };
        let m = p.dual_floor();
        while p.miss_log2(m) > -DUAL_BITS {
            p.t += 1;
            assert!(p.n1 + 1 + p.t < k, "no t below K - n1 meets the dual bound at K = {k}");
        }
        p
    }

    fn check(&self) {
        assert!(self.n1 >= 1 && self.t >= 1 && self.n1 + 1 + self.t < self.k, "bad LPN parameters {self:?}");
    }

    /// Bytes of the public hint `L^T W` for a weight with `n` output columns: `n1 * n` words of 4 bytes.
    pub fn hint_bytes(&self, n: usize) -> usize {
        4 * self.n1 * n
    }

    /// `log2` of the expected number of Prange iterations, `C(K, n1) / C(K - t, n1)`: an information set of `n1`
    /// positions avoids all `t` error positions.
    pub fn prange_log2(&self) -> f64 {
        let (k, n1) = (self.k as f64, self.n1 as f64);
        -(0..self.t).map(|i| ((k - n1 - i as f64) / (k - i as f64)).log2()).sum::<f64>()
    }

    /// [`Self::prange_log2`] plus the `n1 * K` cost of one elimination per iteration.
    pub fn prange_gauss_log2(&self) -> f64 {
        self.prange_log2() + ((self.n1 * self.k) as f64).log2()
    }

    /// Correction cost per output row relative to a `K`-deep product: `(n1 + t) / K`.
    pub fn correction_ratio(&self) -> f64 {
        (self.n1 + self.t) as f64 / self.k as f64
    }
}

/// How the public matrix `L^T` is generated from its seed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum LpnGenerator {
    /// Uniform dense `L^T`: the matrix the dual-floor bound of [`LpnParams::dual_floor`] is computed for.
    #[default]
    Dense,
    /// Sparse Expand-Convolute `L^T = B C` ([`EcMatrix`]): columns of weight `<= 24`, mask and hint setup `n1 / 24`
    /// times cheaper, distance not certified (see the module docs of `expand_convolute`).
    ExpandConvolute,
}

enum LtRepr {
    Dense(Vec<i32>),
    Ec(EcMatrix),
}

/// The public matrix `L^T` (`n1 x K`, entries in `[0, p)`).
/// The fields are private: `generate` and `generate_with` are the only constructors, so `seed`, `params` and
/// `generator` always name the matrix held.
pub struct LpnPublic {
    params: LpnParams,
    seed: Digest,
    generator: LpnGenerator,
    lt: LtRepr,
}

impl LpnPublic {
    pub fn generate(params: LpnParams, seed: &Digest) -> Self {
        Self::generate_with(params, seed, LpnGenerator::Dense)
    }

    pub fn generate_with(params: LpnParams, seed: &Digest, generator: LpnGenerator) -> Self {
        params.check();
        if generator == LpnGenerator::ExpandConvolute {
            let ec = EcMatrix::generate(params.n1, params.k, seed);
            return Self { params, seed: *seed, generator, lt: LtRepr::Ec(ec) };
        }
        let mut lt = vec![0i32; params.n1 * params.k];
        par_chunks_mut(&mut lt, params.k, |i, row| {
            let mut h = Ts::new(ds::KEYGEN);
            h.absorb(seed).absorb(b"lpn_mask/L").absorb_u32(params.k as u32).absorb_u32(params.n1 as u32).absorb_u32(i as u32);
            let mut st = h.reader();
            for v in row {
                *v = st.next_below(P31) as i32;
            }
        });
        Self { params, seed: *seed, generator, lt: LtRepr::Dense(lt) }
    }

    /// Row-major `n1 x K` of the dense generator. Panics for [`LpnGenerator::ExpandConvolute`]; use
    /// [`Self::dense_lt`].
    pub fn lt(&self) -> &[i32] {
        match &self.lt {
            LtRepr::Dense(d) => d,
            LtRepr::Ec(_) => panic!("lt() is the dense generator's matrix; use dense_lt() for Expand-Convolute"),
        }
    }

    /// Row-major `n1 x K` for either generator (materialised for Expand-Convolute).
    pub fn dense_lt(&self) -> Vec<i32> {
        match &self.lt {
            LtRepr::Dense(d) => d.clone(),
            LtRepr::Ec(e) => e.to_dense(),
        }
    }

    pub fn generator(&self) -> LpnGenerator {
        self.generator
    }

    /// `H L^T mod p` for `H in [0, p)^{T x n1}`: `T x K`.
    fn mask_rows(&self, h: &[u32], t_tok: usize) -> Vec<u64> {
        match &self.lt {
            LtRepr::Dense(d) => mul_h(h, t_tok, self.params.n1, d, self.params.k),
            LtRepr::Ec(e) => e.mask_rows(h, t_tok),
        }
    }

    /// `L^T W mod p` (`n1 x N`) for the weight `w`.
    fn times_weight(&self, w: &IntWeight) -> Vec<i32> {
        let (k, n, n1) = (w.k, w.n, self.params.n1);
        match &self.lt {
            LtRepr::Dense(d) => {
                let l = crate::limb_gemm::transpose(d, n1, k); // `K x n1`, the transposed left operand
                let c: Vec<i64> = gemm_at_w(&l, n1, k, &w.w, n);
                c.into_iter().map(|v| red31_i64(v) as i32).collect()
            }
            LtRepr::Ec(e) => e.times_weight(&w.w, n),
        }
    }

    pub fn params(&self) -> LpnParams {
        self.params
    }

    pub fn seed(&self) -> &Digest {
        &self.seed
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LpnReject {
    /// `128 * max_n ||W_n||_1 >= p / 2`: the product could wrap and the lift would not be exact.
    OutputRange { bound: u64 },
    Shape,
    Weight,
    /// An entry of `Y` or of a custodian message is not in `[0, p)`.
    Range,
    /// Verification failed. The key is retired before returning this error.
    Probe,
    /// This key rejected a product before and settles nothing more.
    Retired,
    /// The partials are not one per custodian `0, 1, 2`.
    Parties,
    /// The settlement does not contain this correction's own message (another batch).
    Batch,
    /// The hint was built under a different public `L` (seed or parameters) than the one used to mask.
    Public,
    /// The partials, or a correction and its settlement, belong to different calls (input sharings).
    Call,
}

/// The weight `W` and `L^T W mod p` (`n1 x N`). Corrections and settlement keys are built from this one object,
/// so they cannot refer to different weights.
/// The fields are private: `precompute` is the only constructor, so the recorded `L` and weight are the ones `ltw`
/// was computed from.
pub struct LpnWeightHint {
    w: Arc<IntWeight>,
    ltw: Vec<i32>,
    w_digest: Digest,
    l_seed: Digest,
    params: LpnParams,
    generator: LpnGenerator,
}

impl LpnWeightHint {
    pub fn precompute(pubm: &LpnPublic, w: Arc<IntWeight>) -> Result<Self, LpnReject> {
        let (k, n) = (w.k, w.n);
        if pubm.params.k != k || w.w.len() != k * n || w.w.iter().any(|&v| v == i8::MIN) {
            return Err(LpnReject::Shape);
        }
        // Recomputed from the entries, not from the cached `IntWeight::col_l1_max`.
        let col_l1_max = par_map(n, |j| (0..k).map(|kk| w.w[kk * n + j].unsigned_abs() as u64).sum::<u64>()).into_iter().max().unwrap_or(0);
        let bound = X_ABS_MAX * col_l1_max;
        if 2 * bound >= P31 {
            return Err(LpnReject::OutputRange { bound });
        }
        // `|L| < 2^31`, `|W| <= 127`: `K * 2^31 * 127 < 2^63` for every `K < 2^25`.
        assert!((k as u128) * (P31 as u128) * 127 < 1u128 << 63);
        let ltw = pubm.times_weight(&w);
        let w_digest = weight_digest_i8(&w.w, k, n);
        Ok(Self { w, ltw, w_digest, l_seed: pubm.seed, params: pubm.params, generator: pubm.generator })
    }

    pub fn bytes(&self) -> usize {
        4 * self.ltw.len()
    }

    pub fn weight(&self) -> &Arc<IntWeight> {
        &self.w
    }

    pub fn w_digest(&self) -> &Digest {
        &self.w_digest
    }
}

/// `H R mod p` for `H in [0, p)^{T x n1}` (row-major) and `R in [0, p)^{n1 x n}`: `H = H_lo + 2^16 H_hi` stacked as
/// `2T` rows of one `i32 x i32 -> i64` GEMM (`n1 * 2^16 * 2^31 < 2^63`).
fn mul_h(h: &[u32], t_tok: usize, n1: usize, r: &[i32], n: usize) -> Vec<u64> {
    assert!(n1 < 1 << 15);
    let rows = 2 * t_tok;
    let mut at = vec![0i32; n1 * rows];
    for i in 0..t_tok {
        for kk in 0..n1 {
            let v = h[i * n1 + kk];
            at[kk * rows + i] = (v & 0xffff) as i32;
            at[kk * rows + t_tok + i] = (v >> 16) as i32;
        }
    }
    let c: Vec<i64> = gemm_at_w(&at, rows, n1, r, n);
    let mut out = vec![0u64; t_tok * n];
    par_chunks_mut(&mut out, n, |i, row| {
        for (j, dst) in row.iter_mut().enumerate() {
            let lo = red31(c[i * n + j] as u64);
            let hi = red31(c[(t_tok + i) * n + j] as u64);
            *dst = add31(lo, red31(hi << 16));
        }
    });
    out
}

/// One row's sparse error: `t` distinct positions in `[0, K)` and values in `[1, p)`.
fn sparse_row(st: &mut crate::xof::FieldStream, k: usize, t: usize, seen: &mut [bool]) -> Vec<(u32, u32)> {
    assert!(t < k);
    let mut out = Vec::with_capacity(t);
    while out.len() < t {
        let pos = st.next_below(k as u64) as usize;
        if !seen[pos] {
            seen[pos] = true;
            out.push((pos as u32, (1 + st.next_below(P31 - 1)) as u32));
        }
    }
    for &(pos, _) in &out {
        seen[pos as usize] = false;
    }
    out
}

/// A custodian's mask source: its own seed and a batch counter, so no two batches share a mask. The seed is drawn
/// at construction; a restarted custodian draws a new one, so a reset counter does not repeat masks.
pub struct LpnCustodian {
    pub party: usize,
    own_seed: Digest,
    batches: BatchCounter,
}

/// One custodian's input-independent material for one batch of `T` rows of one weight. Consumed by
/// [`Self::mask`], so a mask cannot be used twice.
pub struct LpnOfflineShare {
    pub party: usize,
    pub batch: u64,
    pub t_tok: usize,
    pub k: usize,
    pub n: usize,
    mask: Vec<u32>,
    corr: Vec<u32>,
    w_digest: Digest,
}

/// Custodian `party`'s message `x_c + M_c` of batch `batch` for call `call` (row-major `T x K`).
pub struct MaskedMsg {
    pub party: usize,
    pub batch: u64,
    pub call: Digest,
    pub data: Vec<u32>,
}

/// The correction `C_c` left after the mask has been sent. Consumed by [`Self::unmask`].
pub struct LpnCorrection {
    pub party: usize,
    pub batch: u64,
    pub call: Digest,
    pub t_tok: usize,
    pub n: usize,
    corr: Vec<u32>,
    w_digest: Digest,
}

impl LpnCustodian {
    /// Production constructor: always draws custodian secret noise entropy from OS CSPRNG.
    pub fn new_secure(party: usize) -> Self {
        Self::new(party, &SeedSource::OsEntropy)
    }

    pub fn new(party: usize, seeds: &SeedSource) -> Self {
        assert!(party < 3);
        let mut l = b"lpn_mask/custodian/".to_vec();
        l.extend_from_slice(&(party as u32).to_le_bytes());
        Self { party, own_seed: seeds.draw(&l), batches: BatchCounter::default() }
    }

    #[cfg(test)]
    fn new_with_seed_for_test(party: usize, own_seed: Digest) -> Self {
        assert!(party < 3);
        Self { party, own_seed, batches: BatchCounter::default() }
    }

    /// `M_c = H_c L^T + S_c` (`T x K`) and `C_c = H_c (L^T W) + S_c W` (`T x N`) for the next batch, with `W` the
    /// hint's own weight. Refuses a hint computed under another `L` or any custodian seed colliding with the public
    /// matrix seed `L`.
    pub fn offline(&self, pubm: &LpnPublic, hint: &LpnWeightHint, t_tok: usize) -> Result<LpnOfflineShare, LpnReject> {
        if hint.l_seed != pubm.seed || hint.params != pubm.params || hint.generator != pubm.generator {
            return Err(LpnReject::Public);
        }
        if self.own_seed == pubm.seed {
            return Err(LpnReject::Public);
        }
        let LpnParams { k, n1, t } = pubm.params;
        let w = &*hint.w;
        assert_eq!(w.k, k);
        let n = w.n;
        let batch = self.batches.next();
        let rows: Vec<(Vec<u32>, Vec<(u32, u32)>)> = par_map(t_tok, |i| {
            let mut hs = Ts::new(ds::NOISE);
            hs.absorb(&self.own_seed).absorb(b"lpn_mask/row").absorb_u32(self.party as u32).absorb_u64(batch).absorb_u32(i as u32);
            let mut st = hs.reader();
            let h: Vec<u32> = (0..n1).map(|_| st.next_below(P31) as u32).collect();
            let mut seen = vec![false; k];
            (h, sparse_row(&mut st, k, t, &mut seen))
        });
        let h: Vec<u32> = rows.iter().flat_map(|(h, _)| h.iter().copied()).collect();
        let mut mask: Vec<u64> = pubm.mask_rows(&h, t_tok);
        for (i, (_, s)) in rows.iter().enumerate() {
            for &(pos, val) in s {
                let m = &mut mask[i * k + pos as usize];
                *m = add31(*m, val as u64);
            }
        }
        let mut corr = mul_h(&h, t_tok, n1, &hint.ltw, n);
        // `S_c W`: `t` rows of `W` per output row; `|val * w| < 2^38`, `t < 2^11`: inside `i64`.
        assert!(t < 1 << 11);
        const NB: usize = 2048;
        let nb = n.div_ceil(NB);
        let blocks = par_map(t_tok * nb, |blk| {
            let (i, b) = (blk / nb, blk % nb);
            let (c0, c1) = (b * NB, ((b + 1) * NB).min(n));
            let mut acc = vec![0i64; c1 - c0];
            for &(pos, val) in &rows[i].1 {
                let wrow = &w.w[pos as usize * n + c0..pos as usize * n + c1];
                for (a, &wv) in acc.iter_mut().zip(wrow) {
                    *a += val as i64 * wv as i64;
                }
            }
            acc
        });
        for (blk, acc) in blocks.into_iter().enumerate() {
            let (i, b) = (blk / nb, blk % nb);
            for (off, a) in acc.into_iter().enumerate() {
                let dst = &mut corr[i * n + b * NB + off];
                *dst = add31(*dst, red31_i64(a));
            }
        }
        Ok(LpnOfflineShare {
            party: self.party, batch, t_tok, k, n,
            mask: mask.into_iter().map(|v| v as u32).collect(),
            corr: corr.into_iter().map(|v| v as u32).collect(),
            w_digest: hint.w_digest,
        })
    }
}

impl LpnOfflineShare {
    /// Online step for call `call` (the [`SharedInput::call`] of the input being masked): the message `x_c + M_c` to
    /// the miner, and the correction kept for [`LpnCorrection::unmask`].
    pub fn mask(self, call: &Digest, x_share: &[u32]) -> (MaskedMsg, LpnCorrection) {
        assert_eq!(x_share.len(), self.t_tok * self.k);
        let data = x_share.iter().zip(&self.mask).map(|(&x, &m)| add31(x as u64, m as u64) as u32).collect();
        (
            MaskedMsg { party: self.party, batch: self.batch, call: *call, data },
            LpnCorrection { party: self.party, batch: self.batch, call: *call, t_tok: self.t_tok, n: self.n, corr: self.corr, w_digest: self.w_digest },
        )
    }
}

/// One input's three additive shares and the call identifier every message, partial and correction of this input
/// carries.
pub struct SharedInput {
    pub call: Digest,
    pub shares: [Vec<u32>; 3],
}

/// Additive shares mod `p` of an `int8` matrix: `x_1, x_2` from a fresh seed mixed with a monotone counter,
/// `x_0 = X - x_1 - x_2`, and a strictly distinct call identifier on every call (even under a fixed benchmark seed).
pub fn share_input(x: &[i8], seeds: &SeedSource) -> SharedInput {
    static SHARE_CTR: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let ctr = SHARE_CTR.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let base = seeds.draw(b"lpn_mask/input_share_seed");
    let seed = {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(&base).absorb(b"lpn_mask/ctr").absorb_u64(ctr);
        h.digest()
    };
    let call = {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(&seed).absorb(b"lpn_mask/call");
        h.digest()
    };
    let draw = |c: u32| -> Vec<u32> {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(&seed).absorb(b"lpn_mask/input_share").absorb_u32(c);
        let mut st = h.reader();
        (0..x.len()).map(|_| st.next_below(P31) as u32).collect()
    };
    let (x1, x2) = (draw(1), draw(2));
    let x0 = x.iter().zip(x1.iter().zip(&x2)).map(|(&v, (&a, &b))| sub31(sub31(red31_i64(v as i64), a as u64), b as u64) as u32).collect();
    SharedInput { call, shares: [x0, x1, x2] }
}

/// Miner: `X' = sum_c msg_c` and `Y = X' W mod p` (one `i32 x i8 -> i64` GEMM; `K * 2^31 * 128 < 2^63`).
pub fn miner_product(msgs: [&[u32]; 3], t_tok: usize, w: &IntWeight) -> Vec<u32> {
    let (k, n) = (w.k, w.n);
    assert!(msgs.iter().all(|m| m.len() == t_tok * k));
    assert!((k as u128) * (P31 as u128) * 128 < 1u128 << 63);
    let mut at = vec![0i32; k * t_tok];
    for i in 0..t_tok {
        for kk in 0..k {
            let s = add31(add31(msgs[0][i * k + kk] as u64, msgs[1][i * k + kk] as u64), msgs[2][i * k + kk] as u64);
            at[kk * t_tok + i] = s as i32;
        }
    }
    let c: Vec<i64> = gemm_at_w(&at, t_tok, k, &w.w, n);
    c.into_iter().map(|v| red31_i64(v) as u32).collect()
}

/// A product the custodians' pair-coheld probes accepted, bound to its weight and to each custodian's batch.
/// `y_masked_0 = (Y + m_{12}) mod p` masks `Y` with a fresh pair-`{1,2}` mask before Custodian 0 ever sees it,
/// preventing full-row-rank `W` (`N >= K`) from exposing `X'` to Custodian 0.
pub struct SettledLpn {
    pub t_tok: usize,
    pub n: usize,
    pub call: Digest,
    w_digest: Digest,
    /// `batches[c]` is the batch of custodian `c`'s message this product was settled against.
    pub batches: [u64; 3],
    /// Masked miner output `Y + m_{12} mod p` delivered to Custodian 0 (uniformly random to Custodian 0).
    y_masked_0: Vec<u32>,
    /// Per-call seed for `m_{12}` (known only to pair `{1, 2}`, never to Custodian 0).
    mask12_seed: Digest,
}

impl SettledLpn {
    /// Custodian 0's masked view `Y + m_{12} mod p` (never raw `Y`).
    pub fn masked_y_for_party0(&self) -> &[u32] {
        &self.y_masked_0
    }
}

/// Expand the pair-`{1, 2}` output mask `m_{12} in F_p^{len}` (unknown to Custodian 0).
fn expand_mask12(seed: &Digest, len: usize) -> Vec<u32> {
    let mut h = Ts::new(ds::NOISE);
    h.absorb(seed).absorb(b"lpn_mask/y_mask_12");
    let mut st = h.reader();
    (0..len).map(|_| st.next_below(P31) as u32).collect()
}

/// Custodian `party`'s probe partials `(x_c + M_c) (W r^{(pair)}_l) mod p` (`T x LPN_PROBES` per pair `S_0, S_1, S_2`).
/// For the pair `p = (party + 1) % 3` that excludes `party`, this partial is evaluated by honest pair `S_p` from
/// `party`'s broadcast message `m`, never by `party` itself (which does not know `r^{(p)}` or `W r^{(p)}`).
pub struct ProbePartial {
    pub party: usize,
    pub batch: u64,
    pub call: Digest,
    pub t_tok: usize,
    w_digest: Digest,
    pair_dots: [Vec<u64>; 3],
}

/// Single-process settlement reference. This object contains the secret probes of all
/// three modeled custodian pairs and receives raw miner output. The hidden-pair forgery
/// bound requires the verifier's memory to be private from the miner.
pub struct LpnSettleKey {
    weight: Arc<IntWeight>,
    registered_root: std::sync::OnceLock<Option<Digest>>,
    pub k: usize,
    pub n: usize,
    w_digest: Digest,
    /// Probes for modeled pair `S_j = {j, (j+1)%3}`.
    pair_r: [Vec<Vec<u32>>; 3],
    pair_wr: [Vec<Vec<u32>>; 3],
    /// Pair `{1, 2}` secret key for masking `Y` before Custodian 0 sees it.
    mask12_key: Digest,
    retired: Mutex<bool>,
}

impl LpnSettleKey {
    pub fn generate(hint: &LpnWeightHint, seeds: &SeedSource) -> Self {
        Self::generate_with_probes(hint, seeds, LPN_PROBES)
    }

    /// The weakened checker for the integrity test (`probes = 0` accepts every product); not reachable outside tests.
    #[cfg(test)]
    fn generate_weakened(hint: &LpnWeightHint, seeds: &SeedSource, probes: usize) -> Self {
        Self::generate_with_probes(hint, seeds, probes)
    }

    fn generate_with_probes(hint: &LpnWeightHint, seeds: &SeedSource, probes: usize) -> Self {
        let w = &*hint.w;
        let (k, n) = (w.k, w.n);
        assert!((n as u128) * 128 * (P31 as u128) < 1u128 << 63);
        let pair_seeds: [Digest; 3] = [
            seeds.draw(b"lpn_mask/settle_pair_01"),
            seeds.draw(b"lpn_mask/settle_pair_12"),
            seeds.draw(b"lpn_mask/settle_pair_20"),
        ];
        let mut pair_r: [Vec<Vec<u32>>; 3] = Default::default();
        let mut pair_wr: [Vec<Vec<u32>>; 3] = Default::default();
        for p in 0..3 {
            let r: Vec<Vec<u32>> = (0..probes)
                .map(|l| {
                    let mut h = Ts::new(ds::FREIVALDS);
                    h.absorb(&pair_seeds[p]).absorb(b"lpn_mask/pair_probe").absorb_u32(p as u32).absorb_u32(l as u32);
                    let mut st = h.reader();
                    (0..n).map(|_| st.next_below(P31) as u32).collect()
                })
                .collect();
            let wr = r
                .iter()
                .map(|rl| par_map(k, |kk| red31_i64(w.w[kk * n..(kk + 1) * n].iter().zip(rl).map(|(&wv, &rv)| wv as i64 * rv as i64).sum()) as u32))
                .collect();
            pair_r[p] = r;
            pair_wr[p] = wr;
        }
        let mask12_key = {
            let mut h = Ts::new(ds::NOISE);
            h.absorb(&pair_seeds[1]).absorb(b"lpn_mask/mask12_key");
            h.digest()
        };
        Self { weight: hint.w.clone(), registered_root: Default::default(), k, n, w_digest: hint.w_digest, pair_r, pair_wr, mask12_key, retired: Mutex::new(false) }
    }

    pub fn weight(&self) -> &Arc<IntWeight> {
        &self.weight
    }

    pub fn w_digest(&self) -> &Digest {
        &self.w_digest
    }

    /// The `PTQ1_0` weight-registry root this key settles against (`None` if the weight is not `PTQ1_0`-encodable),
    /// committed once and cached, so a settlement caller can check it against a pinned registry.
    pub fn registered_weight_root(&self) -> Option<Digest> {
        *self.registered_root.get_or_init(|| {
            let w = crate::vulkan_miner::Ptq1Weight::from_int_weight(&self.weight.w, self.k, self.n).ok()?;
            Some(crate::weight_binding::Ptq1WeightTree::try_commit(&w).ok()?.record.root)
        })
    }

    /// The ONLY probes known to `corrupt_party` (its two pairs `S_c` and `S_{c-1}`); the honest pair `S_{c+1}` is hidden.
    pub fn corrupt_party_known_probes(&self, corrupt_party: usize) -> Vec<&[u32]> {
        assert!(corrupt_party < 3);
        let p_own = corrupt_party;
        let p_prev = (corrupt_party + 2) % 3;
        self.pair_r[p_own].iter().chain(&self.pair_r[p_prev]).map(|v| v.as_slice()).collect()
    }

    /// Probe partials for message `m` across the three pair-coheld probe sets.
    pub fn partial(&self, m: &MaskedMsg) -> Result<ProbePartial, LpnReject> {
        let k = self.k;
        if m.data.len() % k != 0 {
            return Err(LpnReject::Shape);
        }
        if m.data.iter().any(|&v| v as u64 >= P31) {
            return Err(LpnReject::Range);
        }
        let t_tok = m.data.len() / k;
        let pair_dots: [Vec<u64>; 3] = std::array::from_fn(|p| {
            par_map(t_tok, |i| {
                self.pair_wr[p]
                    .iter()
                    .map(|wrl| (m.data[i * k..(i + 1) * k].iter().zip(wrl).map(|(&a, &b)| a as u128 * b as u128).sum::<u128>() % P31 as u128) as u64)
                    .collect::<Vec<u64>>()
            })
            .concat()
        });
        Ok(ProbePartial { party: m.party, batch: m.batch, call: m.call, t_tok, w_digest: self.w_digest, pair_dots })
    }

    /// Independent verification by custodian pair `S_pair = {pair, (pair + 1) % 3}` using ONLY `pair_r[pair]` and
    /// `pair_wr[pair]` (never revealed to custodian `(pair + 2) % 3`).
    pub fn verify_pair(&self, pair: usize, msgs: [&MaskedMsg; 3], y: &[u32], t_tok: usize) -> Result<(), LpnReject> {
        let mut retired = self.retired.lock().expect("settle key lock poisoned");
        if *retired {
            return Err(LpnReject::Retired);
        }
        // Party, call, shape and range errors are decided by public data alone: as in `settle`, they are
        // returned without retiring the key. Only a failed probe retires it.
        let result = self.check_pair(pair, msgs, y, t_tok);
        if result == Err(LpnReject::Probe) {
            *retired = true;
        }
        result
    }

    fn check_pair(&self, pair: usize, msgs: [&MaskedMsg; 3], y: &[u32], t_tok: usize) -> Result<(), LpnReject> {
        if pair >= 3 {
            return Err(LpnReject::Parties);
        }
        let (k, n) = (self.k, self.n);
        if msgs.iter().enumerate().any(|(c, m)| m.party != c) {
            return Err(LpnReject::Parties);
        }
        if msgs.iter().any(|m| m.call != msgs[0].call) {
            return Err(LpnReject::Call);
        }
        if t_tok.checked_mul(n) != Some(y.len()) || msgs.iter().any(|m| t_tok.checked_mul(k) != Some(m.data.len())) {
            return Err(LpnReject::Shape);
        }
        if y.iter().any(|&v| v as u64 >= P31) || msgs.iter().any(|m| m.data.iter().any(|&v| v as u64 >= P31)) {
            return Err(LpnReject::Range);
        }
        let mut mismatch = 0u64;
        for i in 0..t_tok {
            for (rl, wrl) in self.pair_r[pair].iter().zip(&self.pair_wr[pair]) {
                let lhs = (y[i * n..(i + 1) * n].iter().zip(rl).map(|(&a, &b)| a as u128 * b as u128).sum::<u128>() % P31 as u128) as u64;
                let rhs = msgs.iter().fold(0u64, |acc, m| {
                    let d = (m.data[i * k..(i + 1) * k].iter().zip(wrl).map(|(&a, &b)| a as u128 * b as u128).sum::<u128>() % P31 as u128) as u64;
                    add31(acc, d)
                });
                mismatch |= lhs ^ rhs;
            }
        }
        if mismatch == 0 { Ok(()) } else { Err(LpnReject::Probe) }
    }

    fn mask_y_for_party0(&self, call: &Digest, batches: [u64; 3], y: &[u32]) -> (Vec<u32>, Digest) {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(&self.mask12_key)
            .absorb(call)
            .absorb(&self.w_digest)
            .absorb_u64(batches[0])
            .absorb_u64(batches[1])
            .absorb_u64(batches[2]);
        let seed = h.digest();
        let m12 = expand_mask12(&seed, y.len());
        let ym = y.iter().zip(&m12).map(|(&yv, &mv)| add31(yv as u64, mv as u64) as u32).collect();
        (ym, seed)
    }

    /// Accepts `Y` iff `Y r^{(p)}_l = sum_c partial_c^{(p)}[l] mod p` for EVERY pair `p in 0..3`, row, and probe.
    /// A failed probe retires the key. Returns a [`SettledLpn`] whose `Y` is masked with pair `{1,2}`'s `m_{12}` before
    /// Custodian 0 sees it.
    pub fn settle(&self, partials: [&ProbePartial; 3], y: Vec<u32>, t_tok: usize) -> Result<SettledLpn, LpnReject> {
        SETTLE_CALLS.with(|c| c.set(c.get() + 1));
        let mut retired = self.retired.lock().expect("settle key lock poisoned");
        if *retired {
            return Err(LpnReject::Retired);
        }
        let res = self.residuals(partials, &y, t_tok)?;
        if res.iter().fold(0, |a, &b| a | b) != 0 {
            *retired = true;
            return Err(LpnReject::Probe);
        }
        let batches = [partials[0].batch, partials[1].batch, partials[2].batch];
        let (y_masked_0, mask12_seed) = self.mask_y_for_party0(&partials[0].call, batches, &y);
        Ok(SettledLpn { t_tok, n: self.n, call: partials[0].call, w_digest: self.w_digest, batches, y_masked_0, mask12_seed })
    }

    /// The probe residuals `Y r^{(p)}_l - sum_c partial_c^{(p)}[l] mod p` (`T x (3 * LPN_PROBES)`, row-major).
    fn residuals(&self, partials: [&ProbePartial; 3], y: &[u32], t_tok: usize) -> Result<Vec<u64>, LpnReject> {
        let n = self.n;
        if partials.iter().enumerate().any(|(c, q)| q.party != c) {
            return Err(LpnReject::Parties);
        }
        if partials.iter().any(|q| q.call != partials[0].call) {
            return Err(LpnReject::Call);
        }
        if partials.iter().any(|q| q.w_digest != self.w_digest) {
            return Err(LpnReject::Weight);
        }
        let probes = self.pair_r[0].len();
        if y.len() != t_tok * n
            || partials.iter().any(|q| q.t_tok != t_tok || q.pair_dots.iter().any(|d| d.len() != t_tok * probes))
        {
            return Err(LpnReject::Shape);
        }
        if y.iter().any(|&v| v as u64 >= P31) {
            return Err(LpnReject::Range);
        }
        Ok(par_map(t_tok, |i| {
            let mut row_res = Vec::with_capacity(3 * probes);
            for p in 0..3 {
                for (l, rl) in self.pair_r[p].iter().enumerate() {
                    let lhs = (y[i * n..(i + 1) * n].iter().zip(rl).map(|(&a, &b)| a as u128 * b as u128).sum::<u128>() % P31 as u128) as u64;
                    let rhs = partials.iter().fold(0u64, |acc, q| add31(acc, q.pair_dots[p][i * probes + l]));
                    row_res.push(sub31(lhs, rhs));
                }
            }
            row_res
        })
        .concat())
    }

    /// Accepts `Y` ONLY after public key-free `M31` Freivalds ([`crate::proof_freivalds::settle_gemm_mod_m31`])
    /// has already certified `(X', W, Y)` into a [`Settled<Vec<u32>>`] token, AND every pair-coheld secret
    /// probe passes. A mismatched public token is rejected before touching or retiring the secret probe key.
    pub fn settle_verified(
        &self,
        public_settled: &Settled<Vec<u32>>,
        partials: [&ProbePartial; 3],
        x_prime_digest: &Digest,
        t_tok: usize,
    ) -> Result<SettledLpn, LpnReject> {
        let st = public_settled.statement();
        if st.relation != SettledRelation::GemmModM31 || st.m != t_tok || st.k != self.k || st.n != self.n {
            return Err(LpnReject::Shape);
        }
        if st.w_digest != self.w_digest {
            return Err(LpnReject::Weight);
        }
        if st.a_digest != *x_prime_digest {
            return Err(LpnReject::Batch);
        }
        self.settle(partials, public_settled.value().clone(), t_tok)
    }

    /// Optimistic settlement for an epoch ([`crate::epoch_pouw`]): the token for unmasking into secret shares now, and
    /// the residuals across all 3 pair-coheld probe sets folded before anything is released. Refuses a retired key.
    pub(crate) fn optimistic(&self, partials: [&ProbePartial; 3], y: Vec<u32>, t_tok: usize) -> Result<(SettledLpn, Vec<u64>), LpnReject> {
        if *self.retired.lock().expect("settle key lock poisoned") {
            return Err(LpnReject::Retired);
        }
        let res = self.residuals(partials, &y, t_tok)?;
        let batches = [partials[0].batch, partials[1].batch, partials[2].batch];
        let (y_masked_0, mask12_seed) = self.mask_y_for_party0(&partials[0].call, batches, &y);
        Ok((SettledLpn { t_tok, n: self.n, call: partials[0].call, w_digest: self.w_digest, batches, y_masked_0, mask12_seed }, res))
    }

    pub fn is_retired(&self) -> bool {
        *self.retired.lock().expect("settle key lock poisoned")
    }

    /// Retires the key (an epoch whose folded check failed or aborted mid-epoch used it).
    pub(crate) fn retire(&self) {
        *self.retired.lock().expect("settle key lock poisoned") = true;
    }
}

thread_local! {
    static SETTLE_CALLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
}

/// Calls of [`LpnSettleKey::settle`] made on this thread: the epoch path must not make any.
pub fn settle_calls() -> u64 {
    SETTLE_CALLS.with(|c| c.get())
}

impl LpnCorrection {
    /// Custodian `c`'s share of `X W mod p`:
    /// - `c == 0`: `(Y + m_{12}) - C_0 mod p` (never sees raw `Y`),
    /// - `c == 1`: `-C_1 - m_{12} mod p`,
    /// - `c == 2`: `-C_2 mod p`.
    /// Their sum equals `Y - C_0 - C_1 - C_2 = X W mod p` identically.
    pub fn unmask(self, s: &SettledLpn) -> Result<Vec<u32>, LpnReject> {
        if s.t_tok != self.t_tok || s.n != self.n {
            return Err(LpnReject::Shape);
        }
        if s.w_digest != self.w_digest {
            return Err(LpnReject::Weight);
        }
        if s.call != self.call {
            return Err(LpnReject::Call);
        }
        if s.batches[self.party] != self.batch {
            return Err(LpnReject::Batch);
        }
        Ok(match self.party {
            0 => s.y_masked_0.iter().zip(&self.corr).map(|(&y, &c)| sub31(y as u64, c as u64) as u32).collect(),
            1 => {
                let m12 = expand_mask12(&s.mask12_seed, self.corr.len());
                self.corr.iter().zip(&m12).map(|(&c, &m)| sub31(sub31(0, c as u64), m as u64) as u32).collect()
            }
            _ => self.corr.iter().map(|&c| sub31(0, c as u64) as u32).collect(),
        })
    }
}

/// The centered sum of the three shares: `X W` exactly when `|X W| < p / 2`.
pub fn reconstruct(shares: [&[u32]; 3]) -> Vec<i64> {
    (0..shares[0].len())
        .map(|i| {
            let s = add31(add31(shares[0][i] as u64, shares[1][i] as u64), shares[2][i] as u64);
            if s > P31 / 2 { s as i64 - P31 as i64 } else { s as i64 }
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toy_weight(k: usize, n: usize, seed: u64) -> Arc<IntWeight> {
        let groups = k / crate::bonsai_ternary_pouw::GROUP;
        let mut s = seed;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..n * groups).map(|_| 0.8 + (next() % 400) as f32 / 1000.0).collect();
        Arc::new(IntWeight::from_ternary("toy", &codes, &scales, n, k, 12))
    }

    /// Every `i8`, `-128` included.
    fn toy_x(t: usize, k: usize, seed: u64) -> Vec<i8> {
        (0..t * k).map(|i| ((((i as u64).wrapping_mul(2654435761).wrapping_add(seed)) >> 7) % 256) as i32 - 128).map(|v| v as i8).collect()
    }

    fn exact_xw(x: &[i8], t: usize, w: &IntWeight) -> Vec<i64> {
        (0..t * w.n).map(|o| (0..w.k).map(|c| x[(o / w.n) * w.k + c] as i64 * w.w[c * w.n + o % w.n] as i64).sum()).collect()
    }

    struct Run {
        hint: LpnWeightHint,
        msgs: [MaskedMsg; 3],
        y: Vec<u32>,
        corr: Vec<LpnCorrection>,
    }

    fn run(params: LpnParams, w: Arc<IntWeight>, x: &[i8], t_tok: usize, seeds: &SeedSource) -> Run {
        let pubm = LpnPublic::generate(params, &[7u8; 32]);
        let hint = LpnWeightHint::precompute(&pubm, w).expect("in range");
        let cust: Vec<LpnCustodian> = (0..3).map(|c| LpnCustodian::new(c, seeds)).collect();
        let si = share_input(x, seeds);
        let (msgs, corr): (Vec<MaskedMsg>, Vec<LpnCorrection>) =
            cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&pubm, &hint, t_tok).unwrap().mask(&si.call, xc)).unzip();
        let msgs: [MaskedMsg; 3] = msgs.try_into().ok().unwrap();
        let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, &hint.w);
        Run { hint, msgs, y, corr }
    }

    fn partials(key: &LpnSettleKey, msgs: &[MaskedMsg; 3]) -> [ProbePartial; 3] {
        std::array::from_fn(|c| key.partial(&msgs[c]).unwrap())
    }

    fn settle(key: &LpnSettleKey, msgs: &[MaskedMsg; 3], y: Vec<u32>, t_tok: usize) -> Result<SettledLpn, LpnReject> {
        let p = partials(key, msgs);
        key.settle([&p[0], &p[1], &p[2]], y, t_tok)
    }

    /// The unmasked output equals `X W` exactly, `-128` inputs included; the input reaches the miner only as `X'`,
    /// which differs from `X` almost everywhere.
    #[test]
    fn round_trip_exact() {
        let (k, n, t_tok) = (256, 96, 3);
        let w = toy_weight(k, n, 1);
        let x = toy_x(t_tok, k, 5);
        assert!(x.contains(&i8::MIN));
        let seeds = SeedSource::FixedForBenchmark(b"lpn-round-trip");
        let r = run(LpnParams { k, n1: 32, t: 24 }, w.clone(), &x, t_tok, &seeds);
        let key = LpnSettleKey::generate(&r.hint, &seeds);
        let s = settle(&key, &r.msgs, r.y.clone(), t_tok).expect("honest product settles");
        let shares: Vec<Vec<u32>> = r.corr.into_iter().map(|c| c.unmask(&s).unwrap()).collect();
        assert_eq!(reconstruct([&shares[0], &shares[1], &shares[2]]), exact_xw(&x, t_tok, &w));
        let x_prime: Vec<u64> = (0..t_tok * k).map(|i| add31(add31(r.msgs[0].data[i] as u64, r.msgs[1].data[i] as u64), r.msgs[2].data[i] as u64)).collect();
        let same = x_prime.iter().zip(&x).filter(|(&a, &b)| a == red31_i64(b as i64)).count();
        assert!(same <= 2, "{same} entries of X' equal X");
    }

    /// Integrity: the miner adds `1` to one entry of `Y`. The four secret probes reject it and retire the key,
    /// which then refuses even the honest product; with zero probes the wrong product settles and the client's output
    /// is wrong at that entry.
    #[test]
    fn wrong_product_entry_is_refused_and_retires_the_key() {
        let (k, n, t_tok) = (256, 64, 2);
        let w = toy_weight(k, n, 2);
        let x = toy_x(t_tok, k, 9);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-integrity");
        let r = run(LpnParams { k, n1: 32, t: 24 }, w.clone(), &x, t_tok, &seeds);
        let mut y = r.y.clone();
        y[n + 5] = add31(y[n + 5] as u64, 1) as u32;
        let real = LpnSettleKey::generate(&r.hint, &seeds);
        assert!(matches!(settle(&real, &r.msgs, y.clone(), t_tok), Err(LpnReject::Probe)));
        assert_eq!(settle(&real, &r.msgs, r.y.clone(), t_tok).err(), Some(LpnReject::Retired));
        let weak = LpnSettleKey::generate_weakened(&r.hint, &seeds, 0);
        let s = settle(&weak, &r.msgs, y, t_tok).expect("no probes: accepts");
        let shares: Vec<Vec<u32>> = r.corr.into_iter().map(|c| c.unmask(&s).unwrap()).collect();
        let got = reconstruct([&shares[0], &shares[1], &shares[2]]);
        let want = exact_xw(&x, t_tok, &w);
        assert_eq!(got[n + 5], want[n + 5] + 1);
        assert_eq!(got.iter().zip(&want).filter(|(a, b)| a != b).count(), 1);
    }

    /// Partials out of custodian order are refused, so `Y` is never added twice or dropped.
    #[test]
    fn settle_refuses_partials_out_of_order() {
        let (k, n, t_tok) = (256, 32, 1);
        let w = toy_weight(k, n, 12);
        let x = toy_x(t_tok, k, 2);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-parties");
        let r = run(LpnParams { k, n1: 32, t: 24 }, w, &x, t_tok, &seeds);
        let key = LpnSettleKey::generate(&r.hint, &seeds);
        let p = partials(&key, &r.msgs);
        assert_eq!(key.settle([&p[1], &p[0], &p[2]], r.y.clone(), t_tok).err(), Some(LpnReject::Parties));
        assert_eq!(key.settle([&p[0], &p[0], &p[2]], r.y.clone(), t_tok).err(), Some(LpnReject::Parties));
        assert!(key.settle([&p[0], &p[1], &p[2]], r.y, t_tok).is_ok());
    }

    /// A correction for a different weight is refused, and the hint refuses a weight whose product could wrap.
    #[test]
    fn unmask_refuses_other_weight_and_hint_refuses_wrapping_weight() {
        let (k, n, t_tok) = (256, 64, 1);
        let x = toy_x(t_tok, k, 1);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-weight");
        let r = run(LpnParams { k, n1: 32, t: 24 }, toy_weight(k, n, 3), &x, t_tok, &seeds);
        let pubm = LpnPublic::generate(LpnParams { k, n1: 32, t: 24 }, &[7u8; 32]);
        let hint2 = LpnWeightHint::precompute(&pubm, toy_weight(k, n, 4)).unwrap();
        let key2 = LpnSettleKey::generate_weakened(&hint2, &seeds, 0);
        let s2 = settle(&key2, &r.msgs, r.y.clone(), t_tok).unwrap();
        for c in r.corr {
            assert_eq!(c.unmask(&s2).err(), Some(LpnReject::Weight));
        }
        // A column whose real L1 norm wraps (`2 * 128 * 66176 * 127 > p`) but whose cached `col_l1_max` claims 1:
        // the hint recomputes the norm from the entries and refuses it.
        let kb = 66176;
        let big = Arc::new(IntWeight {
            name: "wrap".into(), k: kb, n: 1, w: vec![127i8; kb], col_scale: vec![1.0], lq: 1,
            col_l2sq_max: 1, wmax: 1, col_l1_max: 1, scale_rel_err_rms: 0.0,
        });
        let pubm = LpnPublic::generate(LpnParams { k: kb, n1: 4, t: 4 }, &[1u8; 32]);
        assert!(matches!(LpnWeightHint::precompute(&pubm, big), Err(LpnReject::OutputRange { .. })));
    }

    /// Binding to `L`: a hint built under seed A is refused by custodians masking under seed B with the same
    /// parameters. Without the check (the hint's `L_A^T W` against masks `H L_B^T`), the probes, which involve only
    /// `W`, accept and the output is off by `sum_c H_c (L_B - L_A)^T W`.
    #[test]
    fn offline_refuses_hint_of_another_l() {
        let (k, n, t_tok) = (256, 32, 1);
        let params = LpnParams { k, n1: 32, t: 24 };
        let (pub_a, pub_b) = (LpnPublic::generate(params, &[1u8; 32]), LpnPublic::generate(params, &[2u8; 32]));
        let hint_a = LpnWeightHint::precompute(&pub_a, toy_weight(k, n, 13)).unwrap();
        let c = LpnCustodian::new(0, &SeedSource::FixedForBenchmark(b"lpn-l-binding"));
        assert_eq!(c.offline(&pub_b, &hint_a, t_tok).err(), Some(LpnReject::Public));
        assert!(c.offline(&pub_a, &hint_a, t_tok).is_ok());
    }

    /// Binding to the batch: a correction of batch 1 refuses the settlement of batch 0 (same shapes, same weight), which
    /// would otherwise subtract the wrong `C` from the wrong `Y`.
    #[test]
    fn unmask_refuses_settlement_of_another_batch() {
        let (k, n, t_tok) = (256, 32, 1);
        let x = toy_x(t_tok, k, 3);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-batch");
        let pubm = LpnPublic::generate(LpnParams { k, n1: 32, t: 24 }, &[4u8; 32]);
        let hint = LpnWeightHint::precompute(&pubm, toy_weight(k, n, 8)).unwrap();
        let key = LpnSettleKey::generate(&hint, &seeds);
        let cust: Vec<LpnCustodian> = (0..3).map(|c| LpnCustodian::new(c, &seeds)).collect();
        let si = share_input(&x, &seeds);
        let call = || {
            let (msgs, corr): (Vec<MaskedMsg>, Vec<LpnCorrection>) =
                cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&pubm, &hint, t_tok).unwrap().mask(&si.call, xc)).unzip();
            let msgs: [MaskedMsg; 3] = msgs.try_into().ok().unwrap();
            let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, &hint.w);
            (settle(&key, &msgs, y, t_tok).unwrap(), corr)
        };
        let (s0, _) = call();
        let (s1, c1) = call();
        assert_eq!((s0.batches, s1.batches), ([0, 0, 0], [1, 1, 1]));
        // Reuse the same `SharedInput` explicitly so `s0.call == s1.call` isolates the batch check.
        assert_eq!(s0.call, s1.call);
        for c in c1 {
            assert_eq!(c.unmask(&s0).err(), Some(LpnReject::Batch));
        }
    }

    /// One call per settlement: custodian 0's message of one input with custodians 1 and 2's messages of
    /// another. The probes alone accept it (`Y` is the product of the mixed `X'`), and the output would be
    /// `(x_0 + x'_1 + x'_2) W`, neither input's product; `settle` refuses partials of different calls.
    #[test]
    fn settle_refuses_partials_of_different_calls() {
        let (k, n, t_tok) = (256, 32, 1);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-mixed-calls");
        let pubm = LpnPublic::generate(LpnParams { k, n1: 32, t: 24 }, &[5u8; 32]);
        let hint = LpnWeightHint::precompute(&pubm, toy_weight(k, n, 14)).unwrap();
        let key = LpnSettleKey::generate(&hint, &seeds);
        let cust: Vec<LpnCustodian> = (0..3).map(|c| LpnCustodian::new(c, &seeds)).collect();
        let (xa, xb) = (toy_x(t_tok, k, 21), toy_x(t_tok, k, 22));
        let (sa, sb) = (share_input(&xa, &SeedSource::OsEntropy), share_input(&xb, &SeedSource::OsEntropy));
        let (m0, _) = cust[0].offline(&pubm, &hint, t_tok).unwrap().mask(&sa.call, &sa.shares[0]);
        let (m1, _) = cust[1].offline(&pubm, &hint, t_tok).unwrap().mask(&sb.call, &sb.shares[1]);
        let (m2, _) = cust[2].offline(&pubm, &hint, t_tok).unwrap().mask(&sb.call, &sb.shares[2]);
        let y = miner_product([&m0.data, &m1.data, &m2.data], t_tok, &hint.w);
        let p = [key.partial(&m0).unwrap(), key.partial(&m1).unwrap(), key.partial(&m2).unwrap()];
        assert_eq!(key.settle([&p[0], &p[1], &p[2]], y, t_tok).err(), Some(LpnReject::Call));
    }

    /// Deployed `(dual floor, t)` per Bonsai `K`, pinned to `spikes/lpn_mask_estimate.py` and `lean/Hfhss/LpnMask.lean`.
    #[test]
    fn deployed_params_pinned() {
        let got: Vec<(usize, usize, usize)> = [5120, 6144, 17408].iter().map(|&k| {
            let p = LpnParams::for_profile(LpnProfile::Legacy1024, k);
            (k, p.dual_floor(), p.t)
        }).collect();
        assert_eq!(got, vec![(5120, 913, 437), (6144, 905, 539), (17408, 864, 1681)]);
        for &(k, m, t) in &got {
            let p = LpnParams { k, n1: LpnProfile::Legacy1024.n1(), t };
            assert!(p.miss_log2(m) <= -DUAL_BITS);
            assert!(LpnParams { t: t - 1, ..p }.miss_log2(m) > -DUAL_BITS);
            // The free weight-`(n1 + 1)` words are far below the bound at these `t` (`deployed_free_words_ok`).
            assert!(p.miss_log2(p.n1 + 1) < -148.0);
        }
    }

    // ---- attacks at small size: the formulas behind the parameters, measured ----

    fn inv31(a: u64) -> u64 {
        let (mut r, mut b, mut e) = (1u64, a, P31 - 2);
        while e > 0 {
            if e & 1 == 1 {
                r = red31(r * b);
            }
            b = red31(b * b);
            e >>= 1;
        }
        r
    }

    /// Solves `h A = m` for square `A` (`n x n`, row-major, `A[i][j]` = coefficient of `h_i` in equation `j`).
    fn solve_left(a: &[u64], m: &[u64], n: usize) -> Option<Vec<u64>> {
        let mut g: Vec<Vec<u64>> = (0..n).map(|j| (0..n).map(|i| a[i * n + j]).chain([m[j]]).collect()).collect();
        for col in 0..n {
            let piv = (col..n).find(|&r| g[r][col] != 0)?;
            g.swap(col, piv);
            let inv = inv31(g[col][col]);
            for v in g[col].iter_mut() {
                *v = red31(*v * inv);
            }
            for r in 0..n {
                if r != col && g[r][col] != 0 {
                    let f = g[r][col];
                    for c in col..=n {
                        let sub = red31(f * g[col][c]);
                        g[r][c] = sub31(g[r][c], sub);
                    }
                }
            }
        }
        Some(g.iter().map(|row| row[n]).collect())
    }

    fn mask_rows(params: LpnParams, rows: usize, seed: &[u8]) -> (LpnPublic, Vec<Vec<u64>>) {
        let pubm = LpnPublic::generate(params, &[3u8; 32]);
        let hint = LpnWeightHint::precompute(&pubm, toy_weight(params.k, 128, 11)).unwrap();
        let c = LpnCustodian::new(1, &SeedSource::FixedForBenchmark(seed));
        let off = c.offline(&pubm, &hint, rows).unwrap();
        let (msg, _) = off.mask(&[0u8; 32], &vec![0u32; rows * params.k]); // known plaintext `X = 0`: the message is the mask
        (pubm, msg.data.chunks(params.k).map(|r| r.iter().map(|&v| v as u64).collect()).collect())
    }

    /// Prange on mask rows with known plaintext: pick `n1` columns, solve for `h`, accept when the residual has weight
    /// `t`. The mean number of trials per row is within 4 standard errors of `1 / pi`, `pi = C(K - t, n1) / C(K, n1)`,
    /// the per-trial success probability behind the ISD estimate.
    #[test]
    fn prange_trials_match_prediction() {
        for &t in &[6usize, 18] {
            let params = LpnParams { k: 128, n1: 12, t };
            let rows_n = 200;
            let (pubm, rows) = mask_rows(params, rows_n, b"lpn-prange");
            let lt = pubm.lt();
            let (k, n1) = (params.k, params.n1);
            let mut rng = 0x9e3779b97f4a7c15u64;
            let mut total = 0u64;
            for m in &rows {
                let mut trials = 0u64;
                loop {
                    trials += 1;
                    let mut cols: Vec<usize> = (0..k).collect();
                    for i in 0..n1 {
                        rng ^= rng << 13;
                        rng ^= rng >> 7;
                        rng ^= rng << 17;
                        cols.swap(i, i + (rng as usize) % (k - i));
                    }
                    let a: Vec<u64> = (0..n1).flat_map(|i| cols[..n1].iter().map(move |&c| lt[i * k + c] as u64)).collect();
                    let rhs: Vec<u64> = cols[..n1].iter().map(|&c| m[c]).collect();
                    if let Some(h) = solve_left(&a, &rhs, n1) {
                        let wt = (0..k).filter(|&c| {
                            let hl = (0..n1).fold(0u64, |acc, i| add31(acc, red31(h[i] * lt[i * k + c] as u64)));
                            hl != m[c]
                        }).count();
                        if wt == t {
                            break;
                        }
                    }
                }
                total += trials;
            }
            let measured = total as f64 / rows_n as f64;
            let pi: f64 = (0..n1).map(|i| (k - t - i) as f64 / (k - i) as f64).product();
            let se = (1.0 - pi).sqrt() / pi / (rows_n as f64).sqrt();
            eprintln!("prange t = {t}: measured {measured:.2} trials per row, predicted {:.2} +- {se:.2}", 1.0 / pi);
            assert!((measured - 1.0 / pi).abs() <= 4.0 * se, "t = {t}: measured {measured:.2}, predicted {:.2} +- {se:.2}", 1.0 / pi);
        }
    }

    /// The dual distinguisher: a weight-`(n1 + 1)` vector `v` with `L^T v = 0`. On mask rows `v . m = 0` at rate
    /// `q(n1 + 1)` (within 4 standard errors over 20000 rows), and the rate is more than 4 standard errors from
    /// `q(n1)`, so an off-by-one in the weight the formula uses is caught. With `t = 0` every row is caught; on uniform
    /// rows the same `v` gives no zero.
    #[test]
    fn dual_distinguisher_rate_matches_miss_log2() {
        for &t in &[0usize, 24, 40] {
            let params = LpnParams { k: 128, n1: 8, t };
            let rows_n = if t == 0 { 3000 } else { 20000 };
            // `t = 0` is the noise-free weakening, which `LpnParams` refuses: its rows `h L^T` are built here.
            let (pubm, rows) = if t > 0 {
                mask_rows(params, rows_n, b"lpn-dual")
            } else {
                let pubm = LpnPublic::generate(LpnParams { t: 6, ..params }, &[3u8; 32]);
                let mut hs = Ts::new(ds::NOISE);
                hs.absorb(b"lpn-dual-noise-free");
                let mut st = hs.reader();
                let rows = (0..rows_n)
                    .map(|_| {
                        let h: Vec<u64> = (0..params.n1).map(|_| st.next_below(P31)).collect();
                        (0..params.k).map(|c| (0..params.n1).fold(0u64, |a, i| add31(a, red31(h[i] * pubm.lt()[i * params.k + c] as u64)))).collect()
                    })
                    .collect();
                (pubm, rows)
            };
            let (k, n1) = (params.k, params.n1);
            let lt = pubm.lt();
            // `v` on columns `0..=n1`: `v_{n1} = 1`, `L^T_{[:, 0..n1]} v_{0..n1} = -L^T_{[:, n1]}`.
            let a: Vec<u64> = (0..n1).flat_map(|j| (0..n1).map(move |i| lt[i * k + j] as u64)).collect();
            let rhs: Vec<u64> = (0..n1).map(|i| sub31(0, lt[i * k + n1] as u64)).collect();
            let mut v = solve_left(&a, &rhs, n1).expect("random submatrix is invertible");
            v.push(1);
            for i in 0..n1 {
                let s = (0..=n1).fold(0u64, |acc, j| add31(acc, red31(v[j] * lt[i * k + j] as u64)));
                assert_eq!(s, 0);
            }
            let dot = |m: &[u64]| (0..=n1).fold(0u64, |acc, j| add31(acc, red31(v[j] * m[j])));
            let hits = rows.iter().filter(|m| dot(m) == 0).count();
            if t == 0 {
                assert_eq!(hits, rows_n);
            } else {
                let rate = |m: usize| 2f64.powf(params.miss_log2(m));
                let (q, q_off) = (rate(n1 + 1), rate(n1));
                let sd = |q: f64| (rows_n as f64 * q * (1.0 - q)).sqrt();
                eprintln!("dual t = {t}: {hits} of {rows_n} rows caught, predicted {:.1} +- {:.1} (off by one: {:.1})", rows_n as f64 * q, sd(q), rows_n as f64 * q_off);
                assert!((hits as f64 - rows_n as f64 * q).abs() <= 4.0 * sd(q), "t = {t}: {hits} hits");
                assert!((hits as f64 - rows_n as f64 * q_off).abs() > 4.0 * sd(q_off), "t = {t}: rate does not separate n1 + 1 from n1");
            }
            let mut hu = Ts::new(ds::NOISE);
            hu.absorb(b"lpn-dual-uniform").absorb_u32(t as u32);
            let mut st = hu.reader();
            let uniform_hits = (0..3000).filter(|_| dot(&(0..k).map(|_| st.next_below(P31)).collect::<Vec<_>>()) == 0).count();
            assert_eq!(uniform_hits, 0);
        }
    }

    /// Pins what `dual_floor` computes (a unit check of the first-moment sum, not a measurement: light dual words
    /// cannot be searched for at any size where they are plentiful over a 31-bit field). At `K = 64, n1 = 6`,
    /// `log2 E_w` is `-73.7` at `w = 4`, `-39.1` at `w = 5` and `-4.8` at `w = 6`, so the running sum first exceeds
    /// `2^-40` at `w = 5`: dual words of weight `< 5` exist with probability `<= 2^-40` over `L`. At the deployed
    /// `K = 5120` the floor is below the free weight `n1 + 1`.
    #[test]
    fn dual_floor_first_moment() {
        assert_eq!(LpnParams { k: 64, n1: 6, t: 4 }.dual_floor(), 5);
        assert_eq!(LpnParams { k: 5120, n1: 1024, t: 1 }.dual_floor(), 913);
    }

    /// Masks of two batches of the same custodian differ, so equal inputs do not give equal messages.
    #[test]
    fn batches_draw_fresh_masks() {
        let params = LpnParams { k: 256, n1: 32, t: 24 };
        let pubm = LpnPublic::generate(params, &[2u8; 32]);
        let hint = LpnWeightHint::precompute(&pubm, toy_weight(256, 32, 6)).unwrap();
        let c = LpnCustodian::new(0, &SeedSource::FixedForBenchmark(b"lpn-fresh"));
        let x = vec![0u32; 256];
        let (m1, _) = c.offline(&pubm, &hint, 1).unwrap().mask(&[0u8; 32], &x);
        let (m2, _) = c.offline(&pubm, &hint, 1).unwrap().mask(&[0u8; 32], &x);
        assert_eq!((m1.batch, m2.batch), (0, 1));
        assert!(m1.data.iter().zip(&m2.data).filter(|(a, b)| a == b).count() <= 1);
    }

    /// Solve for a nonzero `dY in F_p^n` orthogonal to every probe vector `r in probes` (`m = probes.len() < n`).
    fn nullspace_forgery(probes: &[&[u32]], n: usize) -> Vec<u64> {
        let m = probes.len();
        assert!(m < n);
        // Pick columns `0..m` as pivot block and set `dY[m] = 1`, rest 0: solve `sum_{j < m} dY[j] r_i[j] = -r_i[m]`.
        // `solve_left(a, rhs, m)` solves `sum_i h[i] a[i * m + j] = rhs[j]`, so put `a[col * m + row] = probes[row][col]`.
        let a: Vec<u64> = (0..m).flat_map(|col| (0..m).map(move |row| probes[row][col] as u64)).collect();
        let rhs: Vec<u64> = (0..m).map(|row| sub31(0, probes[row][m] as u64)).collect();
        let head = solve_left(&a, &rhs, m).expect("random m x m probe submatrix is invertible");
        let mut dy = vec![0u64; n];
        dy[..m].copy_from_slice(&head);
        dy[m] = 1;
        for r in probes {
            let dot = (0..n).fold(0u64, |acc, j| add31(acc, red31(dy[j] * r[j] as u64)));
            assert_eq!(dot, 0);
        }
        dy
    }

    /// Falsifier (a): Miner + 1 corrupt custodian `c` know all `2 * LPN_PROBES = 8` probes of pairs `S_c` and `S_{c-1}`
    /// and construct a nonzero forgery `dY` in their common nullspace. A weakened checker checking only `c`'s pairs
    /// accepts `Y + dY` with 100% probability and corrupts the reconstructed output; the real pair-coheld `settle`
    /// rejects `Y + dY` at the honest pair `S_{(c+1)%3}` and immediately retires the key.
    #[test]
    fn rejects_settle_forgery_by_miner_plus_corrupt_custodian() {
        let (k, n, t_tok) = (256, 64, 2);
        let w = toy_weight(k, n, 41);
        let x = toy_x(t_tok, k, 42);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-control-a");
        for corrupt in 0..3 {
            let r = run(LpnParams { k, n1: 32, t: 24 }, w.clone(), &x, t_tok, &seeds);
            let key = LpnSettleKey::generate(&r.hint, &seeds);
            let known = key.corrupt_party_known_probes(corrupt);
            assert_eq!(known.len(), 2 * LPN_PROBES);
            let dy = nullspace_forgery(&known, n);
            let mut y_forged = r.y.clone();
            for j in 0..n {
                y_forged[j] = add31(y_forged[j] as u64, dy[j]) as u32;
            }
            // Weakened check: BOTH pairs containing `corrupt` accept `y_forged`!
            let p_own = corrupt;
            let p_prev = (corrupt + 2) % 3;
            let p_honest = (corrupt + 1) % 3;
            assert!(key.verify_pair(p_own, [&r.msgs[0], &r.msgs[1], &r.msgs[2]], &y_forged, t_tok).is_ok());
            assert!(key.verify_pair(p_prev, [&r.msgs[0], &r.msgs[1], &r.msgs[2]], &y_forged, t_tok).is_ok());
            // Honest pair rejects `y_forged` directly:
            assert!(matches!(
                key.verify_pair(p_honest, [&r.msgs[0], &r.msgs[1], &r.msgs[2]], &y_forged, t_tok),
                Err(LpnReject::Probe)
            ));
            assert_eq!(key.verify_pair(p_own, [&r.msgs[0], &r.msgs[1], &r.msgs[2]], &r.y, t_tok), Err(LpnReject::Retired));
            // The failing pair retired the key before another query could use it.
            let err = settle(&key, &r.msgs, y_forged.clone(), t_tok).err();
            assert!(
                matches!(err, Some(LpnReject::Retired)),
                "corrupt={corrupt}: expected honest pair {p_honest} rejection, got {err:?}"
            );
            assert!(key.is_retired());
            assert_eq!(settle(&key, &r.msgs, r.y.clone(), t_tok).err(), Some(LpnReject::Retired));
            // Confirm `y_forged` would genuinely corrupt the output if accepted (weakened 0-probe key):
            let weak = LpnSettleKey::generate_weakened(&r.hint, &seeds, 0);
            let s_weak = settle(&weak, &r.msgs, y_forged, t_tok).unwrap();
            let shares: Vec<Vec<u32>> = r.corr.into_iter().map(|c| c.unmask(&s_weak).unwrap()).collect();
            assert_ne!(reconstruct([&shares[0], &shares[1], &shares[2]]), exact_xw(&x, t_tok, &w));
        }
    }

    /// Malformed `verify_pair` inputs are reported as what they are and leave the key usable; a failed
    /// probe is what retires it.
    #[test]
    fn verify_pair_rejects_malformed_input_without_retiring_the_key() {
        let (k, n, t_tok) = (256, 64, 2);
        let w = toy_weight(k, n, 41);
        let x = toy_x(t_tok, k, 42);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-verify-pair-structural");
        let r = run(LpnParams { k, n1: 32, t: 24 }, w, &x, t_tok, &seeds);
        let key = LpnSettleKey::generate(&r.hint, &seeds);
        let good = [&r.msgs[0], &r.msgs[1], &r.msgs[2]];
        let copy = |m: &MaskedMsg| MaskedMsg { party: m.party, batch: m.batch, call: m.call, data: m.data.clone() };
        let mut short = copy(&r.msgs[1]);
        short.data.pop();
        let mut out_of_range = copy(&r.msgs[2]);
        out_of_range.data[0] = P31 as u32;
        let mut other_call = copy(&r.msgs[1]);
        other_call.call[0] ^= 1;
        let mut y_out_of_range = r.y.clone();
        y_out_of_range[0] = u32::MAX;
        assert_eq!(key.verify_pair(3, good, &r.y, t_tok), Err(LpnReject::Parties));
        assert_eq!(key.verify_pair(0, [good[1], good[0], good[2]], &r.y, t_tok), Err(LpnReject::Parties));
        assert_eq!(key.verify_pair(0, [good[0], &other_call, good[2]], &r.y, t_tok), Err(LpnReject::Call));
        assert_eq!(key.verify_pair(0, [good[0], &short, good[2]], &r.y, t_tok), Err(LpnReject::Shape));
        assert_eq!(key.verify_pair(0, good, &r.y[1..], t_tok), Err(LpnReject::Shape));
        assert_eq!(key.verify_pair(0, good, &r.y, t_tok + 1), Err(LpnReject::Shape));
        assert_eq!(key.verify_pair(0, [good[0], good[1], &out_of_range], &r.y, t_tok), Err(LpnReject::Range));
        assert_eq!(key.verify_pair(0, good, &y_out_of_range, t_tok), Err(LpnReject::Range));
        assert!(!key.is_retired());
        for pair in 0..3 {
            assert_eq!(key.verify_pair(pair, good, &r.y, t_tok), Ok(()));
        }
        let mut y_wrong = r.y.clone();
        y_wrong[0] = add31(y_wrong[0] as u64, 1) as u32;
        assert_eq!(key.verify_pair(0, good, &y_wrong, t_tok), Err(LpnReject::Probe));
        assert!(key.is_retired());
        assert_eq!(key.verify_pair(0, good, &r.y, t_tok), Err(LpnReject::Retired));
    }

    /// Falsifier (c): On a full-row-rank `W` with `N >= K` (`gate|up` shape), raw `Y = X' W mod p` lets Custodian 0
    /// right-invert `W` to recover 100% of `X'`. With pair `{1,2}`'s `m_{12}` masking, `s.masked_y_for_party0()` is
    /// uniform to Custodian 0 (right-inversion completely fails), two batches of the same call get independent masks,
    /// and the three unmasked shares still reconstruct `X W` identically.
    #[test]
    fn custodian0_cannot_invert_full_row_rank_y() {
        let (k, n, t_tok) = (128, 192, 1); // N >= K (`gate|up` regime)
        let w = toy_weight(k, n, 77);
        let x = toy_x(t_tok, k, 88);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-control-c");
        let params = LpnParams { k, n1: 16, t: 16 };
        let pubm = LpnPublic::generate(params, &[11u8; 32]);
        let hint = LpnWeightHint::precompute(&pubm, w.clone()).unwrap();
        let key = LpnSettleKey::generate(&hint, &seeds);
        let cust: Vec<LpnCustodian> = (0..3).map(|c| LpnCustodian::new(c, &seeds)).collect();
        let si = share_input(&x, &seeds);
        let (msgs, corr): (Vec<MaskedMsg>, Vec<LpnCorrection>) =
            cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&pubm, &hint, t_tok).unwrap().mask(&si.call, xc)).unzip();
        let msgs: [MaskedMsg; 3] = msgs.try_into().ok().unwrap();
        let x_prime: Vec<u64> = (0..k).map(|c| add31(add31(msgs[0].data[c] as u64, msgs[1].data[c] as u64), msgs[2].data[c] as u64)).collect();
        let y_raw = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, &hint.w);
        // Extract K x K leading submatrix of W (row-major k x k) and verify raw Y inverts to X' exactly:
        let w_ref = &w.w;
        let w_sq: Vec<u64> = (0..k).flat_map(|r| (0..k).map(move |c| red31_i64(w_ref[r * n + c] as i64))).collect();
        let y_raw_head: Vec<u64> = y_raw[..k].iter().map(|&v| v as u64).collect();
        let recovered_from_raw = solve_left(&w_sq, &y_raw_head, k).expect("full-row-rank W leading KxK invertible");
        assert_eq!(recovered_from_raw, x_prime, "raw Y exposes 100% of X' on N >= K");
        // Now settle: Custodian 0 sees only `s.masked_y_for_party0() = Y + m_{12} mod p`.
        let s = settle(&key, &msgs, y_raw.clone(), t_tok).unwrap();
        let y_c0_head: Vec<u64> = s.masked_y_for_party0()[..k].iter().map(|&v| v as u64).collect();
        let recovered_from_masked = solve_left(&w_sq, &y_c0_head, k).unwrap();
        let matches = recovered_from_masked.iter().zip(&x_prime).filter(|(a, b)| a == b).count();
        assert!(matches <= 2, "masked Y leaked {matches}/{k} entries of X' to Custodian 0");
        // Verify exact reconstruction despite masking:
        let shares: Vec<Vec<u32>> = corr.into_iter().map(|c| c.unmask(&s).unwrap()).collect();
        assert_eq!(reconstruct([&shares[0], &shares[1], &shares[2]]), exact_xw(&x, t_tok, &w));
        // Even reusing the exact same `SharedInput` on a second batch gets a fresh `m_{12}` (batches mixed into seed):
        let (msgs2, _): (Vec<MaskedMsg>, Vec<LpnCorrection>) =
            cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&pubm, &hint, t_tok).unwrap().mask(&si.call, xc)).unzip();
        let msgs2: [MaskedMsg; 3] = msgs2.try_into().ok().unwrap();
        let y_raw2 = miner_product([&msgs2[0].data, &msgs2[1].data, &msgs2[2].data], t_tok, &hint.w);
        let s2 = settle(&key, &msgs2, y_raw2.clone(), t_tok).unwrap();
        let diff_masked: Vec<u64> = s.masked_y_for_party0()[..k].iter().zip(&s2.masked_y_for_party0()[..k]).map(|(&a, &b)| sub31(a as u64, b as u64)).collect();
        let diff_raw: Vec<u64> = y_raw[..k].iter().zip(&y_raw2[..k]).map(|(&a, &b)| sub31(a as u64, b as u64)).collect();
        assert_ne!(diff_masked, diff_raw, "m12 must not cancel across batches of the same call");
    }

    /// Falsifier (d): `share_input` mixes a monotone counter so consecutive calls under the exact same
    /// `SeedSource::FixedForBenchmark` produce strictly distinct `call` IDs and distinct additive shares, while still
    /// reconstructing `X` identically.
    #[test]
    fn share_input_monotone_counter_distinct_under_fixed_seed() {
        let x = toy_x(2, 64, 99);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-control-d-fixed");
        let a = share_input(&x, &seeds);
        let b = share_input(&x, &seeds);
        assert_ne!(a.call, b.call, "monotone counter must prevent repeated call IDs under fixed benchmark seed");
        for c in 0..3 {
            assert_ne!(a.shares[c], b.shares[c], "share {c} repeated under fixed benchmark seed");
        }
        let want: Vec<i64> = x.iter().map(|&v| v as i64).collect();
        assert_eq!(reconstruct([&a.shares[0], &a.shares[1], &a.shares[2]]), want);
        assert_eq!(reconstruct([&b.shares[0], &b.shares[1], &b.shares[2]]), want);
    }

    // ---- profiles and the Expand-Convolute generator ----

    fn run_gen(params: LpnParams, generator: LpnGenerator, w: Arc<IntWeight>, x: &[i8], t_tok: usize, seeds: &SeedSource) -> (LpnPublic, Run) {
        let pubm = LpnPublic::generate_with(params, &[7u8; 32], generator);
        let hint = LpnWeightHint::precompute(&pubm, w).expect("in range");
        let cust: Vec<LpnCustodian> = (0..3).map(|c| LpnCustodian::new(c, seeds)).collect();
        let si = share_input(x, seeds);
        let (msgs, corr): (Vec<MaskedMsg>, Vec<LpnCorrection>) =
            cust.iter().zip(&si.shares).map(|(c, xc)| c.offline(&pubm, &hint, t_tok).unwrap().mask(&si.call, xc)).unzip();
        let msgs: [MaskedMsg; 3] = msgs.try_into().ok().unwrap();
        let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, &hint.w);
        (pubm, Run { hint, msgs, y, corr })
    }

    /// Exact recovery of `X W` under every profile's real `(n1, t)` and both generators, and the hint is the
    /// size the profile formula says.
    #[test]
    fn every_profile_and_generator_recovers_exactly() {
        let (k, n, t_tok) = (5120, 64, 2);
        let w = toy_weight(k, n, 31);
        let x = toy_x(t_tok, k, 17);
        let want = exact_xw(&x, t_tok, &w);
        for profile in LpnProfile::ALL {
            let params = profile.params(k);
            assert_eq!(params.n1, profile.n1());
            for generator in [LpnGenerator::Dense, LpnGenerator::ExpandConvolute] {
                let seeds = SeedSource::FixedForBenchmark(b"lpn-profile-roundtrip");
                let (pubm, r) = run_gen(params, generator, w.clone(), &x, t_tok, &seeds);
                assert_eq!(pubm.generator(), generator);
                assert_eq!(r.hint.bytes(), params.hint_bytes(n), "{profile:?}");
                let key = LpnSettleKey::generate(&r.hint, &seeds);
                let s = settle(&key, &r.msgs, r.y.clone(), t_tok).expect("honest product settles");
                let shares: Vec<Vec<u32>> = r.corr.into_iter().map(|c| c.unmask(&s).unwrap()).collect();
                assert_eq!(reconstruct([&shares[0], &shares[1], &shares[2]]), want, "{profile:?} {generator:?}");
            }
        }
    }

    /// The sparse generator computes the dense matrix's products: `H G` and `G W` equal the dense GEMMs over the
    /// materialised `G`, at shapes straddling the block sizes.
    #[test]
    fn expand_convolute_equals_its_dense_form() {
        for &(n1, k, n, t_tok) in &[(16usize, 200usize, 130usize, 3usize), (64, 1100, 257, 2)] {
            let ec = EcMatrix::generate(n1, k, &[5u8; 32]);
            let d = ec.to_dense();
            let h: Vec<u32> = (0..t_tok * n1).map(|i| red31((i as u64 + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 11) as u32).collect();
            assert_eq!(ec.mask_rows(&h, t_tok), mul_h(&h, t_tok, n1, &d, k));
            let w = toy_weight(k - k % 128, n, 3);
            let kk = w.k;
            let sub = EcMatrix::generate(n1, kk, &[5u8; 32]);
            let l = crate::limb_gemm::transpose(&sub.to_dense(), n1, kk);
            let dense: Vec<i64> = gemm_at_w(&l, n1, kk, &w.w, n);
            assert_eq!(sub.times_weight(&w.w, n), dense.into_iter().map(|v| red31_i64(v) as i32).collect::<Vec<i32>>());
        }
    }

    /// Structure: every column is non-empty and sorted with in-range rows and non-zero entries, weight at most
    /// `24`, the matrix is a function of the seed, and it differs from the dense generator's matrix.
    #[test]
    fn expand_convolute_structure_and_determinism() {
        let (n1, k) = (256usize, 2048usize);
        let a = EcMatrix::generate(n1, k, &[1u8; 32]);
        let b = EcMatrix::generate(n1, k, &[1u8; 32]);
        let c = EcMatrix::generate(n1, k, &[2u8; 32]);
        assert_eq!(a.to_dense(), b.to_dense());
        assert_ne!(a.to_dense(), c.to_dense());
        assert!(a.max_col_weight() <= EC_COL_WEIGHT_MAX);
        assert!(a.max_col_weight() > EC_B_WEIGHT * (EC_WINDOW - 1), "windows do not overlap rows");
        let d = a.to_dense();
        for j in 0..k {
            let col: Vec<u32> = (0..n1).map(|r| d[r * k + j] as u32).collect();
            let w = col.iter().filter(|&&v| v != 0).count();
            assert!(w >= 1 && w <= EC_COL_WEIGHT_MAX, "col {j} weight {w}");
            assert!(col.iter().all(|&v| (v as u64) < P31));
        }
        assert!(a.nnz() <= EC_COL_WEIGHT_MAX * k);
        let dense_pub = LpnPublic::generate(LpnParams { k, n1, t: 100 }, &[1u8; 32]);
        assert_ne!(dense_pub.lt(), &a.to_dense()[..]);
    }

    /// A hint is bound to the generator and the profile it was built under: it is refused under the other
    /// generator with the same seed, and under another profile's parameters.
    #[test]
    fn hint_refuses_other_generator_and_other_profile() {
        let (k, n) = (1024, 32);
        let w = toy_weight(k, n, 4);
        let seed = [8u8; 32];
        let seeds = SeedSource::FixedForBenchmark(b"lpn-hint-binding");
        let c = LpnCustodian::new(0, &seeds);
        let p_dense = LpnParams { k, n1: 64, t: 40 };
        let dense = LpnPublic::generate(p_dense, &seed);
        let ec = LpnPublic::generate_with(p_dense, &seed, LpnGenerator::ExpandConvolute);
        let hint = LpnWeightHint::precompute(&dense, w.clone()).unwrap();
        assert_eq!(c.offline(&ec, &hint, 1).err(), Some(LpnReject::Public));
        let other_n1 = LpnPublic::generate(LpnParams { n1: 32, ..p_dense }, &seed);
        assert_eq!(c.offline(&other_n1, &hint, 1).err(), Some(LpnReject::Public));
        assert!(c.offline(&dense, &hint, 1).is_ok());
    }

    /// The domain separation follows `n1`: dense matrices of two dimensions under one seed do not share rows.
    #[test]
    fn dense_rows_depend_on_n1() {
        let k = 600;
        let a = LpnPublic::generate(LpnParams { k, n1: 32, t: 20 }, &[6u8; 32]);
        let b = LpnPublic::generate(LpnParams { k, n1: 33, t: 20 }, &[6u8; 32]);
        assert_ne!(&a.lt()[..k], &b.lt()[..k]);
    }

    /// Integrity is generator-independent: under Expand-Convolute a forged `Y` entry is refused and retires the key.
    #[test]
    fn expand_convolute_keeps_integrity_and_range_checks() {
        let (k, n, t_tok) = (1024, 64, 2);
        let w = toy_weight(k, n, 9);
        let x = toy_x(t_tok, k, 3);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-ec-integrity");
        let (pubm, r) = run_gen(LpnParams { k, n1: 64, t: 40 }, LpnGenerator::ExpandConvolute, w, &x, t_tok, &seeds);
        let mut y = r.y.clone();
        y[7] = add31(y[7] as u64, 1) as u32;
        let key = LpnSettleKey::generate(&r.hint, &seeds);
        assert!(matches!(settle(&key, &r.msgs, y, t_tok), Err(LpnReject::Probe)));
        assert_eq!(settle(&key, &r.msgs, r.y.clone(), t_tok).err(), Some(LpnReject::Retired));
        assert_eq!(pubm.generator(), LpnGenerator::ExpandConvolute);
    }

    /// LPN masking noise `(H_c, S_c)` must never be derived from the public matrix seed `L`:
    /// 1) A custodian whose secret seed equals `pubm.seed()` is rejected outright (`LpnReject::Public`).
    /// 2) An OS-entropy custodian's mask cannot be reconstructed by an attacker knowing `pubm.seed()`,
    ///    `party`, `batch`, and row index.
    #[test]
    fn rejects_lpn_noise_derived_from_public_seed() {
        let (k, n, t_tok) = (256usize, 64usize, 2usize);
        let w = toy_weight(k, n, 41);
        let params = LpnParams { k, n1: 32, t: 24 };
        let l_seed = [0x5Au8; 32];
        let pubm = LpnPublic::generate(params, &l_seed);
        let hint = LpnWeightHint::precompute(&pubm, w).unwrap();

        // Direct guard: custodian seed colliding with public `L` seed is rejected.
        let bad_cust = LpnCustodian::new_with_seed_for_test(0, l_seed);
        assert_eq!(bad_cust.offline(&pubm, &hint, t_tok).err(), Some(LpnReject::Public));

        // OS-entropy custodian mask cannot be recomputed from `l_seed` alone.
        let good_cust = LpnCustodian::new_secure(0);
        let off = good_cust.offline(&pubm, &hint, t_tok).unwrap();
        let (msg, _) = off.mask(&[0x11u8; 32], &vec![0u32; t_tok * k]);
        let mut fake_hs = Ts::new(ds::NOISE);
        fake_hs.absorb(&l_seed).absorb(b"lpn_mask/row").absorb_u32(0).absorb_u64(msg.batch).absorb_u32(0);
        let mut st = fake_hs.reader();
        let h_guess: Vec<u32> = (0..params.n1).map(|_| st.next_below(P31) as u32).collect();
        let mut seen = vec![false; k];
        let s_guess = sparse_row(&mut st, k, params.t, &mut seen);
        let mut guess_mask: Vec<u32> = pubm.mask_rows(&h_guess, 1).into_iter().map(|v| v as u32).collect();
        for (pos, val) in s_guess {
            guess_mask[pos as usize] = add31(guess_mask[pos as usize] as u64, val as u64) as u32;
        }
        assert_ne!(&msg.data[..k], &guess_mask[..], "LPN noise must never be derived from public L seed");
    }

    /// Public `M31` Freivalds (`settle_gemm_mod_m31`) runs strictly BEFORE touching custodian secret
    /// probes (`LpnSettleKey::settle_verified`) or secret shares (`LpnCorrection::unmask`): a forged `Y`
    /// is rejected publicly without touching or retiring `LpnSettleKey`, while an honest `Settled<Vec<u32>>`
    /// passes both gates and unmasks to exact `X * W`.
    #[test]
    fn public_m31_freivalds_runs_before_secret_probe_or_unmask() {
        use crate::proof_freivalds::{m31_operand_digest, settle_gemm_mod_m31};
        let (k, n, t_tok) = (256usize, 64usize, 2usize);
        let w = toy_weight(k, n, 53);
        let x = toy_x(t_tok, k, 59);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-public-before-secret");
        let r = run(LpnParams { k, n1: 32, t: 24 }, w.clone(), &x, t_tok, &seeds);
        let x_prime: Vec<u32> = (0..t_tok * k)
            .map(|idx| add31(add31(r.msgs[0].data[idx] as u64, r.msgs[1].data[idx] as u64), r.msgs[2].data[idx] as u64) as u32)
            .collect();
        let xp_dig = m31_operand_digest(&x_prime, t_tok, k);
        let key = LpnSettleKey::generate(&r.hint, &seeds);
        let partials: [ProbePartial; 3] = std::array::from_fn(|c| key.partial(&r.msgs[c]).unwrap());

        // Forged Y is rejected by public Freivalds BEFORE touching/retiring secret LpnSettleKey!
        let mut y_forged = r.y.clone();
        y_forged[0] = add31(y_forged[0] as u64, 1) as u32;
        assert!(settle_gemm_mod_m31(&x_prime, &w.w, &y_forged, t_tok, k, n, &[0x22u8; 32]).is_none());
        assert!(!key.is_retired(), "public rejection must not touch or retire custodian settle key");

        // Honest Y produces `Settled<Vec<u32>>`, passes `settle_verified`, and unmasks to exact `X * W`.
        let pub_tok = settle_gemm_mod_m31(&x_prime, &w.w, &r.y, t_tok, k, n, &[0x22u8; 32]).expect("honest M31 settles");
        // Foreign X' digest is refused before touching key.
        let mut bad_xp_dig = xp_dig;
        bad_xp_dig[0] ^= 1;
        assert_eq!(
            key.settle_verified(&pub_tok, [&partials[0], &partials[1], &partials[2]], &bad_xp_dig, t_tok).err(),
            Some(LpnReject::Batch)
        );
        assert!(!key.is_retired());
        let settled_lpn = key
            .settle_verified(&pub_tok, [&partials[0], &partials[1], &partials[2]], &xp_dig, t_tok)
            .expect("verified public token settles with pair-coheld probes");
        let shares: Vec<Vec<u32>> = r.corr.into_iter().map(|c| c.unmask(&settled_lpn).unwrap()).collect();
        assert_eq!(reconstruct([&shares[0], &shares[1], &shares[2]]), exact_xw(&x, t_tok, &w));
    }

    /// Setup cost of the dense and sparse generators, release build only: `cargo test --release -p dark-pouw --lib
    /// ec_setup_speedup -- --ignored --nocapture`.
    #[test]
    #[ignore]
    fn ec_setup_speedup() {
        use std::time::Instant;
        let k = 5120;
        let n: usize = std::env::var("EC_BENCH_N").ok().and_then(|v| v.parse().ok()).unwrap_or(2048);
        let w = toy_weight(k, n, 77);
        let h_of = |n1: usize, t_tok: usize| -> Vec<u32> { (0..t_tok * n1).map(|i| red31((i as u64 + 3).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 9) as u32).collect() };
        for profile in LpnProfile::ALL {
            let params = profile.params(k);
            let n1 = params.n1;
            let dense = LpnPublic::generate_with(params, &[1u8; 32], LpnGenerator::Dense);
            let t0 = Instant::now();
            let ec = LpnPublic::generate_with(params, &[1u8; 32], LpnGenerator::ExpandConvolute);
            let ec_gen = t0.elapsed();
            let best = |f: &dyn Fn()| (0..3).map(|_| { let t = Instant::now(); f(); t.elapsed() }).min().unwrap();
            let d_hint = best(&|| { std::hint::black_box(dense.times_weight(&w)); });
            let e_hint = best(&|| { std::hint::black_box(ec.times_weight(&w)); });
            let h = h_of(n1, 8);
            let d_mask = best(&|| { std::hint::black_box(dense.mask_rows(&h, 8)); });
            let e_mask = best(&|| { std::hint::black_box(ec.mask_rows(&h, 8)); });
            println!(
                "{:<11} n1={n1:<5} K={k} N={n}: L^T W dense {:>8.1} ms ec {:>7.1} ms ({:>5.1}x) | mask T=8 dense {:>7.1} ms ec {:>6.1} ms ({:>5.1}x) | ec generate {:.1} ms",
                profile.name(), d_hint.as_secs_f64() * 1e3, e_hint.as_secs_f64() * 1e3, d_hint.as_secs_f64() / e_hint.as_secs_f64(),
                d_mask.as_secs_f64() * 1e3, e_mask.as_secs_f64() * 1e3, d_mask.as_secs_f64() / e_mask.as_secs_f64(), ec_gen.as_secs_f64() * 1e3
            );
        }
    }
}
