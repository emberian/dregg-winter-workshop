// SPDX-License-Identifier: Apache-2.0 OR MIT
//! LPN-masked delegation of `X W` for a public integer weight `W`, after Braverman-Newman's Protocol 1
//! (arXiv 2502.13060, "trapdoored matrices"), over `F_p`, `p = M31 = 2^31 - 1`, with three custodians.
//!
//! ## Construction
//! Public: `L^T in F_p^{n1 x K}` expanded from a public seed, and the weight hint `L^T W in F_p^{n1 x N}`
//! (computable by anyone; [`LpnWeightHint`]). Custodian `c`, per batch of `T` rows and before any input exists
//! ([`LpnCustodian::offline`]):
//!
//! * `H_c in F_p^{T x n1}` uniform and `S_c in F_p^{T x K}` with exactly `t` non-zero entries per row, at uniform
//!   distinct positions with uniform values in `F_p^*`;
//! * the mask `M_c = H_c L^T + S_c` and the correction `C_c = H_c (L^T W) + S_c W`.
//!
//! Online: custodian `c` holds an additive share `x_c` of the `int8` input (`sum_c x_c = X mod p`) and sends
//! `x_c + M_c` to the miner, which multiplies `X' = sum_c (x_c + M_c)` by `W` and returns `Y = X' W mod p`. The
//! custodians check `Y` with secret Freivalds probes ([`LpnSettleKey::settle`]); custodian 0 then holds
//! `Y - C_0`, the others `-C_c`. These sum to `X W mod p`, and `|X W| < p / 2` (checked when the hint is built)
//! makes the centered lift exact ([`reconstruct`]). Nothing is rounded: the sparse noise is cancelled exactly
//! because `S_c W` costs `t N` operations, which is what makes LPN noise cheaper here than LWE noise.
//!
//! ## Who knows what
//! * Miner: `L`, `W`, `X'`. Against the miner plus any one custodian `c`, `X' - (x_c + M_c)` still contains the
//!   two other masks, each an LPN sample `h L^T + s` with fresh `h` and `s` per row. Under decisional LPN over
//!   `F_p` (dimension `n1`, `K` samples, `t` errors, public `L` shared by all rows: a hybrid over rows), `X'` is
//!   indistinguishable from uniform whatever `X` is.
//! * Custodian `c`: its share `x_c` (uniform), its own `H_c, S_c`, `Y` (hence `X'` when `W` is injective), and the
//!   shares it holds. `X'` minus its own mask is masked by the other two custodians' masks.
//! * Integrity against a malicious miner: [`LPN_PROBES`] secret probes, at most `p^-4 < 2^-123` per accepted
//!   wrong row (`lpn_settlement_sound` in `lean/Hfhss/LpnMask.lean`). The custodians are trusted to follow the
//!   protocol for integrity (no MACs on the shares, as in the hook's 3-party combine); privacy holds against one
//!   deviating custodian.
//!
//! ## Parameters
//! `n1 = 1024`, and `t` is the least weight whose dual-distinguisher advantage per row is `<= 2^-130`
//! ([`LpnParams::dual_log2`]). Over a large field any `n1 + 1` columns of `L^T` carry a dual codeword `v` with
//! `L^T v = 0`, found by one elimination, and `v . (h L^T + s) = v . s` vanishes exactly when `s` misses the
//! support of `v`: probability `C(K - n1 - 1, t) / C(K, t)` for exact-weight noise, against `1/p` for uniform
//! rows. One check costs `O(n1)` once `v` is known, and `v` can be reused on every row, so the attacker's budget is
//! the total number of (row, dual vector) checks: seeing one more zero than a uniform stream would give needs about
//! `2^130` of them, whatever their split between rows and vectors (lower-weight dual words do not exist for a random
//! code over a large field, and heavier ones are less likely to miss the noise). A large public `L` shared by all
//! rows does not change this count, since each row has its own `h` and `s`; it does let one elimination serve every
//! row, which is why the bound is stated per check and not per row.
//! This is the binding constraint at every Bonsai `K`; Lee-Brickell information-set decoding, the best
//! attack the `CryptographicEstimators` `SDFqEstimator` finds over `F_{M31}`, costs more
//! (`spikes/lpn_mask_estimate.py`). Both attacks are run at small sizes in the tests below, and their measured
//! success rates match these formulas.
//!
//! The assumption is standard decisional LPN over a large prime field in the few-samples regime (`K` samples per
//! secret). It is not LWE: the security estimate here is the estimator's and the dual bound, not a lattice
//! estimate, and no reduction to a worst-case problem is claimed.

use crate::bonsai_ternary_pouw::IntWeight;
use crate::limb_gemm::gemm_at_w;
use crate::par::{par_chunks_mut, par_map};
use crate::proof_freivalds::weight_digest_i8;
use crate::xof::{ds, BatchCounter, Digest, SeedSource, Ts};

/// `M31 = 2^31 - 1`.
pub const P31: u64 = (1 << 31) - 1;
/// LPN dimension (length of each row's secret `h`).
pub const N1: usize = 1024;
/// Required `-log2` of the per-row dual-distinguisher advantage.
pub const DUAL_BITS: f64 = 130.0;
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
    /// `log2 (C(K - n1 - 1, t) / C(K, t)) = sum_{i < n1 + 1} log2 ((K - t - i) / (K - i))`: the probability that an
    /// exact-weight-`t` error misses a fixed `(n1 + 1)`-set, i.e. the per-row advantage of the dual distinguisher.
    pub fn dual_log2(&self) -> f64 {
        let (k, t) = (self.k as f64, self.t as f64);
        (0..=self.n1).map(|i| ((k - t - i as f64) / (k - i as f64)).log2()).sum()
    }

    /// `n1 = N1` and the least `t` with [`Self::dual_log2`] `<= -DUAL_BITS`.
    pub fn deployed(k: usize) -> Self {
        assert!(k > 2 * N1, "K = {k} too small for n1 = {N1}");
        let mut p = Self { k, n1: N1, t: 1 };
        while p.dual_log2() > -DUAL_BITS {
            p.t += 1;
            assert!(p.n1 + 1 + p.t < k, "no t below K - n1 meets the dual bound at K = {k}");
        }
        p
    }

    fn check(&self) {
        assert!(self.n1 >= 1 && self.t >= 1 && self.n1 + 1 + self.t < self.k, "bad LPN parameters {self:?}");
    }

    /// Unmask cost per output row relative to a `K`-deep product: `(n1 + t) / K`.
    pub fn correction_ratio(&self) -> f64 {
        (self.n1 + self.t) as f64 / self.k as f64
    }
}

/// The public matrix `L^T` (`n1 x K`, entries in `[0, p)`).
pub struct LpnPublic {
    pub params: LpnParams,
    pub seed: Digest,
    lt: Vec<i32>,
}

impl LpnPublic {
    pub fn generate(params: LpnParams, seed: &Digest) -> Self {
        params.check();
        let mut lt = vec![0i32; params.n1 * params.k];
        par_chunks_mut(&mut lt, params.k, |i, row| {
            let mut h = Ts::new(ds::KEYGEN);
            h.absorb(seed).absorb(b"lpn_mask/L").absorb_u32(params.k as u32).absorb_u32(params.n1 as u32).absorb_u32(i as u32);
            let mut st = h.reader();
            for v in row {
                *v = st.next_below(P31) as i32;
            }
        });
        Self { params, seed: *seed, lt }
    }

    /// Row-major `n1 x K`.
    pub fn lt(&self) -> &[i32] {
        &self.lt
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LpnReject {
    /// `127 * max_n ||W_n||_1 >= p / 2`: the product could wrap and the lift would not be exact.
    OutputRange { bound: u64 },
    Shape,
    Weight,
    /// An entry of `Y` or of a custodian message is not in `[0, p)`.
    Range,
    /// A Freivalds probe failed on row `row`.
    Probe { row: usize, probe: usize },
    /// The messages are not one per custodian `0, 1, 2`.
    Parties,
    /// The settlement does not contain this correction's own message (another batch).
    Batch,
}

/// `L^T W mod p` (`n1 x N`) for one weight.
pub struct LpnWeightHint {
    pub n: usize,
    ltw: Vec<i32>,
    pub w_digest: Digest,
}

impl LpnWeightHint {
    pub fn precompute(pubm: &LpnPublic, w: &IntWeight) -> Result<Self, LpnReject> {
        let (k, n, n1) = (w.k, w.n, pubm.params.n1);
        if pubm.params.k != k || w.w.iter().any(|&v| v == i8::MIN) {
            return Err(LpnReject::Shape);
        }
        // Recomputed from the weight itself, not from the cached `IntWeight::col_l1_max`.
        let col_l1_max = (0..n).map(|j| (0..k).map(|kk| w.w[kk * n + j].unsigned_abs() as u64).sum::<u64>()).max().unwrap_or(0);
        let bound = X_ABS_MAX * col_l1_max;
        if 2 * bound >= P31 {
            return Err(LpnReject::OutputRange { bound });
        }
        // `|L| < 2^31`, `|W| <= 127`: `K * 2^31 * 127 < 2^63` for every `K < 2^25`.
        assert!((k as u128) * (P31 as u128) * 127 < 1u128 << 63);
        let l = crate::limb_gemm::transpose(&pubm.lt, n1, k); // `K x n1`, the transposed left operand
        let c: Vec<i64> = gemm_at_w(&l, n1, k, &w.w, n);
        let ltw = c.into_iter().map(|v| red31_i64(v) as i32).collect();
        Ok(Self { n, ltw, w_digest: weight_digest_i8(&w.w, k, n) })
    }

    pub fn bytes(&self) -> usize {
        4 * self.ltw.len()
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

/// A custodian's mask source: its own seed and a batch counter, so no two batches share a mask.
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

/// Custodian `party`'s message `x_c + M_c` of batch `batch` (row-major `T x K`).
pub struct MaskedMsg {
    pub party: usize,
    pub batch: u64,
    pub data: Vec<u32>,
}

/// The correction `C_c` left after the mask has been sent. Consumed by [`Self::unmask`].
pub struct LpnCorrection {
    pub party: usize,
    pub batch: u64,
    pub t_tok: usize,
    pub n: usize,
    corr: Vec<u32>,
    w_digest: Digest,
}

impl LpnCustodian {
    pub fn new(party: usize, seeds: &SeedSource) -> Self {
        assert!(party < 3);
        let mut l = b"lpn_mask/custodian/".to_vec();
        l.extend_from_slice(&(party as u32).to_le_bytes());
        Self { party, own_seed: seeds.draw(&l), batches: BatchCounter::default() }
    }

    /// `M_c = H_c L^T + S_c` (`T x K`) and `C_c = H_c (L^T W) + S_c W` (`T x N`) for the next batch.
    pub fn offline(&self, pubm: &LpnPublic, hint: &LpnWeightHint, w: &IntWeight, t_tok: usize) -> LpnOfflineShare {
        let LpnParams { k, n1, t } = pubm.params;
        assert_eq!(w.k, k);
        assert_eq!(hint.n, w.n);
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
        let mut mask: Vec<u64> = mul_h(&h, t_tok, n1, &pubm.lt, k);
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
        LpnOfflineShare {
            party: self.party, batch, t_tok, k, n,
            mask: mask.into_iter().map(|v| v as u32).collect(),
            corr: corr.into_iter().map(|v| v as u32).collect(),
            w_digest: hint.w_digest,
        }
    }
}

impl LpnOfflineShare {
    /// Online step: the message `x_c + M_c` to the miner, and the correction kept for [`LpnCorrection::unmask`].
    pub fn mask(self, x_share: &[u32]) -> (MaskedMsg, LpnCorrection) {
        assert_eq!(x_share.len(), self.t_tok * self.k);
        let data = x_share.iter().zip(&self.mask).map(|(&x, &m)| add31(x as u64, m as u64) as u32).collect();
        (
            MaskedMsg { party: self.party, batch: self.batch, data },
            LpnCorrection { party: self.party, batch: self.batch, t_tok: self.t_tok, n: self.n, corr: self.corr, w_digest: self.w_digest },
        )
    }
}

/// Additive shares mod `p` of an `int8` matrix: `x_1, x_2` from a seed drawn here, `x_0 = X - x_1 - x_2`. Every
/// call under [`SeedSource::OsEntropy`] draws a fresh seed; a fixed benchmark source repeats its shares.
pub fn share_input(x: &[i8], seeds: &SeedSource) -> [Vec<u32>; 3] {
    let seed = seeds.draw(b"lpn_mask/input_share_seed");
    let draw = |c: u32| -> Vec<u32> {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(&seed).absorb(b"lpn_mask/input_share").absorb_u32(c);
        let mut st = h.reader();
        (0..x.len()).map(|_| st.next_below(P31) as u32).collect()
    };
    let (x1, x2) = (draw(1), draw(2));
    let x0 = x.iter().zip(x1.iter().zip(&x2)).map(|(&v, (&a, &b))| sub31(sub31(red31_i64(v as i64), a as u64), b as u64) as u32).collect();
    [x0, x1, x2]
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

/// A product the custodians' probes accepted, bound to its weight; the only input [`LpnCorrection::unmask`] takes.
pub struct SettledLpn {
    pub t_tok: usize,
    pub n: usize,
    pub w_digest: Digest,
    /// `batches[c]` is the batch of custodian `c`'s message this product was settled against.
    pub batches: [u64; 3],
    y: Vec<u32>,
}

/// Secret probes `r_l in F_p^N` and `W r_l` (`K` entries each), held by the custodians, never by the miner.
pub struct LpnSettleKey {
    pub k: usize,
    pub n: usize,
    pub w_digest: Digest,
    r: Vec<Vec<u32>>,
    wr: Vec<Vec<u32>>,
}

impl LpnSettleKey {
    pub fn generate(w: &IntWeight, seeds: &SeedSource) -> Self {
        Self::generate_with_probes(w, seeds, LPN_PROBES)
    }

    /// `probes = 0` is the weakened checker of the integrity tooth; not reachable outside tests.
    #[cfg(test)]
    fn generate_weakened(w: &IntWeight, seeds: &SeedSource, probes: usize) -> Self {
        Self::generate_with_probes(w, seeds, probes)
    }

    fn generate_with_probes(w: &IntWeight, seeds: &SeedSource, probes: usize) -> Self {
        let (k, n) = (w.k, w.n);
        let seed = seeds.draw(b"lpn_mask/settle_probes");
        let r: Vec<Vec<u32>> = (0..probes)
            .map(|l| {
                let mut h = Ts::new(ds::FREIVALDS);
                h.absorb(&seed).absorb(b"lpn_mask/probe").absorb_u32(l as u32);
                let mut st = h.reader();
                (0..n).map(|_| st.next_below(P31) as u32).collect()
            })
            .collect();
        // `|sum_j w r_j| < N * 127 * 2^31 < 2^63` for `N < 2^25`.
        assert!((n as u128) * 127 * (P31 as u128) < 1u128 << 63);
        let wr = r
            .iter()
            .map(|rl| par_map(k, |kk| red31_i64(w.w[kk * n..(kk + 1) * n].iter().zip(rl).map(|(&wv, &rv)| wv as i64 * rv as i64).sum()) as u32))
            .collect();
        Self { k, n, w_digest: weight_digest_i8(&w.w, k, n), r, wr }
    }

    /// Checks `Y r_l = X' (W r_l) mod p` for every row and probe, where `X'` is the sum of the custodians' own
    /// messages (not a value the miner reports), one from each custodian `0, 1, 2` in order.
    pub fn settle(&self, masked: [&MaskedMsg; 3], y: Vec<u32>, t_tok: usize) -> Result<SettledLpn, LpnReject> {
        let (k, n) = (self.k, self.n);
        if masked.iter().enumerate().any(|(c, m)| m.party != c) {
            return Err(LpnReject::Parties);
        }
        let batches = [masked[0].batch, masked[1].batch, masked[2].batch];
        let msgs = [&masked[0].data[..], &masked[1].data[..], &masked[2].data[..]];
        if y.len() != t_tok * n || msgs.iter().any(|m| m.len() != t_tok * k) {
            return Err(LpnReject::Shape);
        }
        if y.iter().chain(msgs.iter().flat_map(|m| m.iter())).any(|&v| v as u64 >= P31) {
            return Err(LpnReject::Range);
        }
        let bad = par_map(t_tok, |i| {
            for (l, (rl, wrl)) in self.r.iter().zip(&self.wr).enumerate() {
                let lhs: u128 = y[i * n..(i + 1) * n].iter().zip(rl).map(|(&a, &b)| a as u128 * b as u128).sum();
                let mut rhs: u128 = 0;
                for m in &msgs {
                    rhs += m[i * k..(i + 1) * k].iter().zip(wrl).map(|(&a, &b)| a as u128 * b as u128).sum::<u128>();
                }
                if lhs % P31 as u128 != rhs % P31 as u128 {
                    return Some(l);
                }
            }
            None
        });
        if let Some((row, probe)) = bad.into_iter().enumerate().find_map(|(i, b)| b.map(|l| (i, l))) {
            return Err(LpnReject::Probe { row, probe });
        }
        Ok(SettledLpn { t_tok, n, w_digest: self.w_digest, batches, y })
    }
}

impl LpnCorrection {
    /// Custodian `c`'s share of `X W mod p`: `Y - C_0` for `c = 0`, `-C_c` otherwise.
    pub fn unmask(self, s: &SettledLpn) -> Result<Vec<u32>, LpnReject> {
        if s.t_tok != self.t_tok || s.n != self.n {
            return Err(LpnReject::Shape);
        }
        if s.w_digest != self.w_digest {
            return Err(LpnReject::Weight);
        }
        if s.batches[self.party] != self.batch {
            return Err(LpnReject::Batch);
        }
        Ok(if self.party == 0 {
            s.y.iter().zip(&self.corr).map(|(&y, &c)| sub31(y as u64, c as u64) as u32).collect()
        } else {
            self.corr.iter().map(|&c| sub31(0, c as u64) as u32).collect()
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

    fn toy_weight(k: usize, n: usize, seed: u64) -> IntWeight {
        let groups = k / crate::bonsai_ternary_pouw::GROUP;
        let mut s = seed;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            (s >> 33) as u32
        };
        let codes: Vec<i8> = (0..n * k).map(|_| (next() % 3) as i8 - 1).collect();
        let scales: Vec<f32> = (0..n * groups).map(|_| 0.8 + (next() % 400) as f32 / 1000.0).collect();
        IntWeight::from_ternary("toy", &codes, &scales, n, k, 12)
    }

    fn toy_x(t: usize, k: usize, seed: u64) -> Vec<i8> {
        (0..t * k).map(|i| (((i as u64 * 2654435761 + seed) >> 7) % 255) as i32 - 127).map(|v| v as i8).collect()
    }

    fn exact_xw(x: &[i8], t: usize, w: &IntWeight) -> Vec<i64> {
        (0..t * w.n).map(|o| (0..w.k).map(|c| x[(o / w.n) * w.k + c] as i64 * w.w[c * w.n + o % w.n] as i64).sum()).collect()
    }

    struct Run {
        msgs: [MaskedMsg; 3],
        y: Vec<u32>,
        corr: Vec<LpnCorrection>,
    }

    fn run(params: LpnParams, w: &IntWeight, x: &[i8], t_tok: usize, seeds: &SeedSource) -> (LpnPublic, Run) {
        let pubm = LpnPublic::generate(params, &[7u8; 32]);
        let hint = LpnWeightHint::precompute(&pubm, w).expect("in range");
        let cust: Vec<LpnCustodian> = (0..3).map(|c| LpnCustodian::new(c, seeds)).collect();
        let off: Vec<LpnOfflineShare> = cust.iter().map(|c| c.offline(&pubm, &hint, w, t_tok)).collect();
        let xs = share_input(x, seeds);
        let mut msgs: Vec<MaskedMsg> = Vec::new();
        let mut corr = Vec::new();
        for (o, xc) in off.into_iter().zip(&xs) {
            let (m, c) = o.mask(xc);
            msgs.push(m);
            corr.push(c);
        }
        let msgs: [MaskedMsg; 3] = msgs.try_into().ok().unwrap();
        let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, w);
        (pubm, Run { msgs, y, corr })
    }

    /// The unmasked output equals `X W` exactly; the input reaches the miner only as `X'`, which differs from `X`
    /// almost everywhere.
    #[test]
    fn round_trip_exact() {
        let (k, n, t_tok) = (256, 96, 3);
        let w = toy_weight(k, n, 1);
        let x = toy_x(t_tok, k, 5);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-round-trip");
        let (_, r) = run(LpnParams { k, n1: 32, t: 24 }, &w, &x, t_tok, &seeds);
        let key = LpnSettleKey::generate(&w, &seeds);
        let s = key.settle([&r.msgs[0], &r.msgs[1], &r.msgs[2]], r.y.clone(), t_tok).expect("honest product settles");
        let shares: Vec<Vec<u32>> = r.corr.into_iter().map(|c| c.unmask(&s).unwrap()).collect();
        assert_eq!(reconstruct([&shares[0], &shares[1], &shares[2]]), exact_xw(&x, t_tok, &w));
        let x_prime: Vec<u64> = (0..t_tok * k).map(|i| add31(add31(r.msgs[0].data[i] as u64, r.msgs[1].data[i] as u64), r.msgs[2].data[i] as u64)).collect();
        let same = x_prime.iter().zip(&x).filter(|(&a, &b)| a == red31_i64(b as i64)).count();
        assert!(same <= 2, "{same} entries of X' equal X");
    }

    /// Tooth (integrity): the miner adds `1` to one entry of `Y`. The four secret probes reject it; with zero probes
    /// the same product settles and the client's output is wrong at that entry.
    #[test]
    fn tooth_freivalds_rejects_wrong_product_weakened_accepts() {
        let (k, n, t_tok) = (256, 64, 2);
        let w = toy_weight(k, n, 2);
        let x = toy_x(t_tok, k, 9);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-integrity");
        let (_, r) = run(LpnParams { k, n1: 32, t: 24 }, &w, &x, t_tok, &seeds);
        let mut y = r.y.clone();
        y[n + 5] = add31(y[n + 5] as u64, 1) as u32;
        let msgs = [&r.msgs[0], &r.msgs[1], &r.msgs[2]];
        let real = LpnSettleKey::generate(&w, &seeds);
        assert!(matches!(real.settle(msgs, y.clone(), t_tok), Err(LpnReject::Probe { row: 1, .. })));
        let weak = LpnSettleKey::generate_weakened(&w, &seeds, 0);
        let s = weak.settle(msgs, y, t_tok).expect("no probes: accepts");
        let shares: Vec<Vec<u32>> = r.corr.into_iter().map(|c| c.unmask(&s).unwrap()).collect();
        let got = reconstruct([&shares[0], &shares[1], &shares[2]]);
        let want = exact_xw(&x, t_tok, &w);
        assert_eq!(got[n + 5], want[n + 5] + 1);
        assert_eq!(got.iter().zip(&want).filter(|(a, b)| a != b).count(), 1);
    }

    /// A correction for a different weight is refused, and the hint refuses a weight whose product could wrap.
    #[test]
    fn unmask_refuses_other_weight_and_hint_refuses_wrapping_weight() {
        let (k, n, t_tok) = (256, 64, 1);
        let w = toy_weight(k, n, 3);
        let w2 = toy_weight(k, n, 4);
        let x = toy_x(t_tok, k, 1);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-weight");
        let (_, r) = run(LpnParams { k, n1: 32, t: 24 }, &w, &x, t_tok, &seeds);
        let key2 = LpnSettleKey::generate_weakened(&w2, &seeds, 0);
        let s2 = key2.settle([&r.msgs[0], &r.msgs[1], &r.msgs[2]], r.y.clone(), t_tok).unwrap();
        for c in r.corr {
            assert_eq!(c.unmask(&s2).err(), Some(LpnReject::Weight));
        }
        // A column whose real L1 norm wraps (`2 * 128 * 66176 * 127 > p`) but whose cached `col_l1_max` claims 1:
        // the hint recomputes the norm from the entries and refuses it.
        let kb = 66176;
        let big = IntWeight {
            name: "wrap".into(), k: kb, n: 1, w: vec![127i8; kb], col_scale: vec![1.0], lq: 1,
            col_l2sq_max: 1, wmax: 1, col_l1_max: 1, scale_rel_err_rms: 0.0,
        };
        let pubm = LpnPublic::generate(LpnParams { k: kb, n1: 4, t: 4 }, &[1u8; 32]);
        assert!(matches!(LpnWeightHint::precompute(&pubm, &big), Err(LpnReject::OutputRange { .. })));
    }

    /// Tooth (binding): a correction of batch 1 refuses the settlement of batch 0 (same shapes, same weight), which
    /// would otherwise subtract the wrong `C` from the wrong `Y`.
    #[test]
    fn unmask_refuses_settlement_of_another_batch() {
        let (k, n, t_tok) = (256, 32, 1);
        let w = toy_weight(k, n, 8);
        let x = toy_x(t_tok, k, 3);
        let seeds = SeedSource::FixedForBenchmark(b"lpn-batch");
        let pubm = LpnPublic::generate(LpnParams { k, n1: 32, t: 24 }, &[4u8; 32]);
        let hint = LpnWeightHint::precompute(&pubm, &w).unwrap();
        let key = LpnSettleKey::generate(&w, &seeds);
        let cust: Vec<LpnCustodian> = (0..3).map(|c| LpnCustodian::new(c, &seeds)).collect();
        let call = || {
            let xs = share_input(&x, &seeds);
            let (msgs, corr): (Vec<MaskedMsg>, Vec<LpnCorrection>) =
                cust.iter().zip(&xs).map(|(c, xc)| c.offline(&pubm, &hint, &w, t_tok).mask(xc)).unzip();
            let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t_tok, &w);
            (key.settle([&msgs[0], &msgs[1], &msgs[2]], y, t_tok).unwrap(), corr)
        };
        let (s0, _) = call();
        let (s1, c1) = call();
        assert_eq!((s0.batches, s1.batches), ([0, 0, 0], [1, 1, 1]));
        for c in c1 {
            assert_eq!(c.unmask(&s0).err(), Some(LpnReject::Batch));
        }
    }

    /// Deployed `t` per Bonsai `K`, pinned to `spikes/lpn_mask_estimate.py` and `lean/Hfhss/LpnMask.lean`.
    #[test]
    fn deployed_params_pinned() {
        let got: Vec<(usize, usize)> = [5120, 6144, 17408].iter().map(|&k| (k, LpnParams::deployed(k).t)).collect();
        assert_eq!(got, vec![(5120, 387), (6144, 473), (17408, 1422)]);
        for &(k, t) in &got {
            let p = LpnParams { k, n1: N1, t };
            assert!(p.dual_log2() <= -DUAL_BITS);
            assert!(LpnParams { t: t - 1, ..p }.dual_log2() > -DUAL_BITS);
        }
        let py = include_str!("../../../spikes/lpn_mask_estimate.py");
        assert!(py.contains("DEPLOYED = [(5120, 1024, 387), (6144, 1024, 473), (17408, 1024, 1422)]"));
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
        // Transpose to `A^T h = m` and eliminate.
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
        let w = toy_weight(params.k, 128, 11);
        let pubm = LpnPublic::generate(params, &[3u8; 32]);
        let hint = LpnWeightHint::precompute(&pubm, &w).unwrap();
        let c = LpnCustodian::new(1, &SeedSource::FixedForBenchmark(seed));
        let off = c.offline(&pubm, &hint, &w, rows);
        let (msg, _) = off.mask(&vec![0u32; rows * params.k]); // known plaintext `X = 0`: the message is the mask
        (pubm, msg.data.chunks(params.k).map(|r| r.iter().map(|&v| v as u64).collect()).collect())
    }

    /// Prange on one mask row with known plaintext: pick `n1` columns, solve for `h`, accept when the residual has
    /// weight `t`. The measured mean number of trials matches `C(K, n1) / C(K - t, n1)`, the per-trial success
    /// probability behind the ISD estimate.
    #[test]
    fn prange_trials_match_prediction() {
        for &(t, lo, hi) in &[(6usize, 0.5f64, 2.0f64), (18, 0.5, 2.0)] {
            let params = LpnParams { k: 128, n1: 12, t };
            let (pubm, rows) = mask_rows(params, 64, b"lpn-prange");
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
            let measured = total as f64 / rows.len() as f64;
            let p_success: f64 = (0..n1).map(|i| (k - t - i) as f64 / (k - i) as f64).product();
            let predicted = 1.0 / p_success;
            eprintln!("prange t = {t}: measured {measured:.2} trials per row, predicted {predicted:.2}");
            assert!(measured >= lo * predicted && measured <= hi * predicted, "t = {t}: measured {measured:.2} trials, predicted {predicted:.2}");
        }
    }

    /// The dual distinguisher that sets `t`: a weight-`(n1 + 1)` vector `v` with `L^T v = 0`. On mask rows
    /// `v . m = 0` with probability `C(K - n1 - 1, t) / C(K, t)` (= `2^dual_log2`); on uniform rows with
    /// probability `1 / p`. With `t = 0` (no noise) the masks lie in the row space of `L^T` and every row is caught.
    #[test]
    fn dual_distinguisher_rate_matches_dual_log2() {
        for &t in &[0usize, 6, 24] {
            let params = LpnParams { k: 128, n1: 8, t };
            let rows_n = 3000;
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
            let rate = 2f64.powf(params.dual_log2());
            let mean = rows_n as f64 * rate;
            let sd = (rows_n as f64 * rate * (1.0 - rate)).sqrt();
            eprintln!("dual t = {t}: {hits} of {rows_n} rows caught, predicted {mean:.1} +- {sd:.1}");
            assert!((hits as f64 - mean).abs() <= 5.0 * sd + 1.0, "t = {t}: {hits} hits, expected {mean:.1} +- {sd:.1}");
            if t == 0 {
                assert_eq!(hits, rows_n);
            }
            // The same `v` on uniform rows: zero w.p. `1/p`, so no hits in 3000 rows.
            let mut hu = Ts::new(ds::NOISE);
            hu.absorb(b"lpn-dual-uniform").absorb_u32(t as u32);
            let mut st = hu.reader();
            let uniform_hits = (0..rows_n).filter(|_| dot(&(0..k).map(|_| st.next_below(P31)).collect::<Vec<_>>()) == 0).count();
            assert_eq!(uniform_hits, 0);
        }
    }

    /// Masks of two batches of the same custodian differ, so equal inputs do not give equal messages.
    #[test]
    fn batches_draw_fresh_masks() {
        let params = LpnParams { k: 256, n1: 32, t: 24 };
        let w = toy_weight(256, 32, 6);
        let pubm = LpnPublic::generate(params, &[2u8; 32]);
        let hint = LpnWeightHint::precompute(&pubm, &w).unwrap();
        let c = LpnCustodian::new(0, &SeedSource::FixedForBenchmark(b"lpn-fresh"));
        let x = vec![0u32; 256];
        let (m1, _) = c.offline(&pubm, &hint, &w, 1).mask(&x);
        let (m2, _) = c.offline(&pubm, &hint, &w, 1).mask(&x);
        assert_eq!((m1.batch, m2.batch), (0, 1));
        assert!(m1.data.iter().zip(&m2.data).filter(|(a, b)| a == b).count() <= 1);
    }
}
