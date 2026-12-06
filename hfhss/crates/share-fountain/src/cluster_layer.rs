// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure `(d, N)` layer execution on a [`ClusterSession`]: 100% multi-dealer preprocessing (zero single dealer),
//! batched barriers, and all three Bonsai 2.5 sub-layers (FFN, Gated-DeltaNet mixer, and GQA full-attention mixer).
//!
//! Packing is cross-token: slot `s` of every sharing belongs to token (user x MTP draft) `s`, and each hidden
//! channel is one degree-`d` sharing. Ternary projections are then local at every holder (`0` rounds), and every
//! barrier is slot-wise. All channels of a layer step go through each barrier together, so a barrier's round
//! count does not depend on the width of the layer.
//!
//! Preprocessing has **no single dealer**:
//! - Double sharings `([[r]]_d, [[r]]_{2d})` come from every live holder, are filtered by `mu`-quotient `SCRAPE`
//!   ([`crate::ceremony::extract_verified_double_sharings`], malformed dealers are rejected, never aborted on) and
//!   mixed by a Cauchy hyper-invertible matrix, so they stay uniform while at most `t` dealers are corrupt.
//! - Random bits use Damgard's square-root method: `[[a^2]]_{2d}`, blinded by the zero-slot sharing
//!   `[[r]]_{2d} - [[r]]_d`, is opened in a hedged King round (degree `2d` with `2e` redundancy, so `e` liars can
//!   neither steer nor stall it), reduced to degree `d`, and every bit sharing passes the in-field check
//!   `b (1 - b) = 0` (opened under a fresh zero-slot blind) before use.
//! - The truncation correlation `(r, r >> f, r_msb)` is assembled linearly from 61 such bits.
//! - Zero-slot blinds above degree `2d` are dealt by every holder as `mu(X) U_i(X)`, checked by `SCRAPE` on
//!   `z_i / mu` (degree `<= deg_budget - l`) and Cauchy-mixed like the double sharings.
//! - One-hot spline payloads ([`OneHotGatePreproc`] / [`OneHotQuadPreproc`]) for power-of-two rings (`ring_buckets
//!   = 64 = 2^6`) are built 100% multi-dealer in MPC from 61 verified Damgard bits in `3` offline batched rounds
//!   (`4` when `r_u` products are needed in minimal-budget mode) — matching the `ceil(log2(deg))` depth lower bound
//!   with zero trusted dealer.
//!
//! **Degree budget.** With [`crate::cluster::ClusterGeometry::deg_budget`] `>= 2 (d + l - 1)` every truncation
//! output stays at degree `d + l - 1` and feeds the next product directly, so a truncation costs ONE round
//! instead of two, `bit_decompose` skips the initial `gen`/`prop` pre-reduction, and `SwiGLU` multiplies
//! `[[SiLU(g)]]_{d+l-1}` by the secret `[[u]]` instead of opening `u + r_u`, which halves its download. With the
//! minimal budget `2d` the engine reduces after every truncation and opens both `SwiGLU` inputs.

use crate::barriers::{fit_cheb_poly, sigmoid, silu, softplus, OneHotGatePreproc, OneHotQuadPreproc, OneHotQuadSwiGlu};
use crate::ceremony::{apply_cauchy_vec_m61, build_cauchy_m61, extract_verified_double_sharings};
use crate::cluster::{ClusterError, ClusterLog, ClusterSession, Delivery, Derive, HolderBehavior, OpenJob};
use crate::packed_pss::{
    m61_add, m61_from_i128, m61_from_i64, m61_mul, m61_reduce128, m61_sub, scrape_dual_check, scrape_rho,
    FountainRng, PssContext, M61,
};

/// Fixed-point fraction bits of activations on the cluster path (equal to the 1-hop spline input scale).
pub const CLUSTER_F_X: u32 = 8;
/// Fraction bits of projection, norm-gain, and gate (`alpha`/`beta`/`sigmoid`) scales.
pub const CLUSTER_F_W: u32 = 12;
const F_GATE: u32 = 12;
const F_INV: u32 = 20;
const F_S: u32 = 26;
const F_OUT: u32 = 22;
const F_WORK: u32 = 22;
const RSQRT_BITS: usize = 60;

#[inline]
fn add_const(x: &[u64], c: u64) -> Vec<u64> {
    x.iter().map(|&v| m61_add(v, c)).collect()
}

#[inline]
fn sub_from_const(c: u64, x: &[u64]) -> Vec<u64> {
    x.iter().map(|&v| m61_sub(c, v)).collect()
}

#[inline]
fn scale(x: &[u64], c: u64) -> Vec<u64> {
    x.iter().map(|&v| m61_mul(v, c)).collect()
}

#[inline]
fn hadamard(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| m61_mul(x, y)).collect()
}

#[inline]
fn vadd(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| m61_add(x, y)).collect()
}

#[inline]
fn vadd_assign(dst: &mut [u64], src: &[u64]) {
    for (d, &s) in dst.iter_mut().zip(src) {
        *d = m61_add(*d, s);
    }
}

#[inline]
fn vsub(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| m61_sub(x, y)).collect()
}

#[inline]
fn vsub_assign(dst: &mut [u64], src: &[u64]) {
    for (d, &s) in dst.iter_mut().zip(src) {
        *d = m61_sub(*d, s);
    }
}

/// `public_slots (.) x`: multiply a sharing by the public degree-`(l - 1)` polynomial through `public_slots`
/// (degree grows by `l - 1`).
#[inline]
fn mul_public(ctx: &PssContext, x: &[u64], public_slots: &[u64]) -> Vec<u64> {
    hadamard(x, &ctx.encode_public(public_slots))
}

/// Assemble `r = sum_{k=0}^{60} 2^k b_k (mod M61)` using one wrapping `u128` accumulation per holder
/// (`sum_{k=0}^{60} 2^k (2^61 - 1) < 2^122 < 2^128`).
fn combine_bits_u61(bits: &[Vec<u64>], n: usize) -> Vec<u64> {
    debug_assert_eq!(bits.len(), 61);
    let mut r = vec![0u64; n];
    for i in 0..n {
        let mut acc = 0u128;
        for (k, b) in bits.iter().enumerate() {
            acc = acc.wrapping_add((b[i] as u128) << k);
        }
        r[i] = m61_reduce128(acc);
    }
    r
}

// =========================================================================================================
// Multi-dealer preprocessing (zero single dealer)
// =========================================================================================================

/// Truncation correlation `([[r]]_d, [[r >> f]]_d, [[r_60]]_d)` built from 61 verified random bits.
struct TruncCorr {
    r: Vec<u64>,
    r_shift: Vec<u64>,
    r_msb: Vec<u64>,
}

/// Preprocessing pools filled by every live holder (zero single-dealer state).
pub struct ClusterPreproc {
    dealer_rngs: Vec<FountainRng>,
    doubles: Vec<(Vec<u64>, Vec<u64>)>,
    bits: Vec<Vec<u64>>,
    /// Zero-slot sharings of degree `deg_budget` (only used when `deg_budget > 2d`).
    zero_masks: Vec<Vec<u64>>,
    /// Bit sharings discarded by the in-field `b (1 - b) = 0` check.
    pub bits_rejected: usize,
    /// Cauchy extraction batches run.
    pub extraction_batches: usize,
}

impl std::fmt::Debug for ClusterPreproc {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ClusterPreproc")
            .field("doubles", &self.doubles.len())
            .field("bits", &self.bits.len())
            .field("bits_rejected", &self.bits_rejected)
            .field("extraction_batches", &self.extraction_batches)
            .finish_non_exhaustive()
    }
}

impl ClusterPreproc {
    /// `seed` stands in for each holder's own CSPRNG in simulation.
    pub fn new(seed: [u8; 32], n: usize) -> Self {
        Self {
            dealer_rngs: (0..n)
                .map(|i| FountainRng::from_seed_with_domain(&seed, b"DRG-SF-CLUSTER-dealer", i as u64))
                .collect(),
            doubles: Vec::new(),
            bits: Vec::new(),
            zero_masks: Vec::new(),
            bits_rejected: 0,
            extraction_batches: 0,
        }
    }

    pub fn doubles_available(&self) -> usize {
        self.doubles.len()
    }

    pub fn bits_available(&self) -> usize {
        self.bits.len()
    }

    /// Every live, unconvicted holder deals one double sharing per batch; `mu`-quotient `SCRAPE` rejects
    /// malformed dealers and Cauchy extraction keeps `m - t` uniform outputs per batch. All batches are dealt in
    /// parallel: 1 dealing round + 1 `SCRAPE` challenge round.
    fn deal_doubles(&mut self, s: &mut ClusterSession, want: usize) -> Result<(), ClusterError> {
        if self.doubles.len() >= want {
            return Ok(());
        }
        let ctx = s.ctx.clone();
        let dealers: Vec<usize> = (0..ctx.n)
            .filter(|i| !s.convicted().contains(i) && s.faults[*i].holder != HolderBehavior::Dead)
            .collect();
        if dealers.len() <= ctx.t {
            return Err(ClusterError::Usage(format!(
                "deal_doubles: need > t = {} live dealers, got {}",
                ctx.t,
                dealers.len()
            )));
        }
        let mut batches = 0usize;
        while self.doubles.len() < want {
            let mut dd = Vec::with_capacity(dealers.len());
            let mut d2 = Vec::with_capacity(dealers.len());
            for &i in &dealers {
                let rng = &mut self.dealer_rngs[i];
                let slots: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
                if s.faults[i].holder == HolderBehavior::BadDealer {
                    dd.push(ctx.share_deg(&slots, ctx.d + 1, rng));
                    d2.push(ctx.share_deg(&slots, 2 * ctx.d, rng));
                } else {
                    let (a, b) = ctx.share_double(&slots, rng);
                    dd.push(a);
                    d2.push(b);
                }
            }
            let out = extract_verified_double_sharings(&ctx, &dd, &d2);
            for r in out.rejected_dealers {
                let id = dealers[r];
                if let Err(pos) = s.log.rejected_dealers.binary_search(&id) {
                    s.log.rejected_dealers.insert(pos, id);
                }
            }
            if out.shares_d.is_empty() {
                return Err(ClusterError::Usage(
                    "deal_doubles: fewer than t + 1 valid double-sharing dealers".into(),
                ));
            }
            self.doubles.extend(out.shares_d.into_iter().zip(out.shares_2d));
            batches += 1;
        }
        self.extraction_batches += batches;
        s.log.rounds += 2;
        s.log.words_down_per_holder += 2 * dealers.len() * batches;
        s.log.words_up_per_holder += 2 * ctx.n * batches;
        Ok(())
    }

    fn take_double(&mut self, s: &mut ClusterSession) -> Result<(Vec<u64>, Vec<u64>), ClusterError> {
        if self.doubles.is_empty() {
            s.offline(|s| self.deal_doubles(s, 4096))?;
        }
        Ok(self.doubles.pop().unwrap())
    }

    /// Every live holder deals a zero-slot sharing `mu(X) U_i(X)` of degree `deg_budget`; `SCRAPE` on
    /// `z_i(alpha) / mu(alpha)` (degree `<= deg_budget - l`) rejects malformed dealers; Cauchy extraction keeps
    /// `m - t` uniform outputs per batch. 1 dealing round + 1 challenge round.
    fn deal_zero_masks(&mut self, s: &mut ClusterSession, want: usize) -> Result<(), ClusterError> {
        if self.zero_masks.len() >= want {
            return Ok(());
        }
        let ctx = s.ctx.clone();
        let deg = s.geo.deg_budget;
        let dealers: Vec<usize> = (0..ctx.n)
            .filter(|i| !s.convicted().contains(i) && s.faults[*i].holder != HolderBehavior::Dead)
            .collect();
        if dealers.len() <= ctx.t {
            return Err(ClusterError::Usage(format!(
                "deal_zero_masks: need > t = {} live dealers, got {}",
                ctx.t,
                dealers.len()
            )));
        }
        let mut batches = 0usize;
        while self.zero_masks.len() < want {
            let dealt: Vec<Vec<u64>> = dealers
                .iter()
                .map(|&i| {
                    let rng = &mut self.dealer_rngs[i];
                    if s.faults[i].holder == HolderBehavior::BadDealer {
                        let slots: Vec<u64> = (0..ctx.l).map(|_| rng.next_m61()).collect();
                        ctx.share_deg(&slots, deg, rng)
                    } else {
                        ctx.rand_zero(deg, rng)
                    }
                })
                .collect();
            let quotients: Vec<Vec<u64>> = dealt
                .iter()
                .map(|z| z.iter().zip(&ctx.mu_alpha_inv).map(|(&v, &w)| m61_mul(v, w)).collect())
                .collect();
            let flat: Vec<u64> = quotients.iter().flatten().copied().collect();
            let rho = scrape_rho(b"/cluster-zero-mask", ctx.q, deg - ctx.l, ctx.l, &ctx.alphas, &flat);
            let mut valid = Vec::new();
            for (k, u) in quotients.iter().enumerate() {
                if scrape_dual_check(&ctx.alphas, &ctx.alpha_bary, u, deg - ctx.l, rho, ctx.q) {
                    valid.push(k);
                } else if let Err(pos) = s.log.rejected_dealers.binary_search(&dealers[k]) {
                    s.log.rejected_dealers.insert(pos, dealers[k]);
                }
            }
            let m = valid.len();
            if m <= ctx.t {
                return Err(ClusterError::Usage(format!(
                    "deal_zero_masks: need more than t = {} valid dealers (got {m})",
                    ctx.t
                )));
            }
            let out_cnt = m - ctx.t;
            let cauchy = build_cauchy_m61(out_cnt, m);
            let mut outs = vec![vec![0u64; ctx.n]; out_cnt];
            let mut col = vec![0u64; m];
            let mut res = vec![0u64; out_cnt];
            for p in 0..ctx.n {
                for (c, &k) in valid.iter().enumerate() {
                    col[c] = dealt[k][p];
                }
                apply_cauchy_vec_m61(&cauchy, out_cnt, m, &col, &mut res);
                for r in 0..out_cnt {
                    outs[r][p] = res[r];
                }
            }
            self.zero_masks.extend(outs);
            batches += 1;
        }
        s.log.rounds += 2;
        s.log.words_down_per_holder += dealers.len() * batches;
        s.log.words_up_per_holder += ctx.n * batches;
        Ok(())
    }

    /// Fresh uniform zero-slot blind of degree `>= deg` and its degree: `[[r]]_{2d} - [[r]]_d` when
    /// `deg <= 2d`, otherwise a dealt degree-`deg_budget` mask.
    fn take_zero(&mut self, s: &mut ClusterSession, deg: usize) -> Result<(Vec<u64>, usize), ClusterError> {
        let d2 = 2 * s.ctx.d;
        if deg <= d2 {
            let (rd, r2d) = self.take_double(s)?;
            return Ok((vsub(&r2d, &rd), d2));
        }
        if self.zero_masks.is_empty() {
            s.offline(|s| self.deal_zero_masks(s, 4096))?;
        }
        Ok((self.zero_masks.pop().unwrap(), s.geo.deg_budget))
    }

    /// Damgard random bits, `count` sharings of `l` bits each, in 3 batched rounds.
    fn make_bits(&mut self, s: &mut ClusterSession, count: usize) -> Result<(), ClusterError> {
        self.deal_doubles(s, 3 * count)?;
        let ctx = s.ctx.clone();
        let inv2 = M61.div_ceil(2);
        // Round 1: open a^2 under a zero-slot blind; the King ships each holder S(alpha_i), S = 1/sqrt(a^2).
        let a_pairs: Vec<(Vec<u64>, Vec<u64>)> = (0..count).map(|_| self.doubles.pop().unwrap()).collect();
        let blinded: Vec<Vec<u64>> = a_pairs
            .iter()
            .map(|(ad, a2d)| vadd(&hadamard(ad, ad), &vsub(a2d, ad)))
            .collect();
        let jobs: Vec<OpenJob<'_>> = blinded
            .iter()
            .map(|sh| OpenJob {
                shares: sh,
                deg: 2 * ctx.d,
                delivery: Delivery::Evals(Derive::DamgardInvSqrt),
            })
            .collect();
        let out = s.open_round(&jobs)?;
        // b = (a S + 1) / 2 at degree d + l - 1, then Round 2: reduce to degree d.
        let highs: Vec<Vec<u64>> = a_pairs
            .iter()
            .zip(&out.evals)
            .map(|((ad, _), ev)| {
                (0..ctx.n)
                    .map(|i| m61_mul(m61_add(m61_mul(ad[i], ev[0][i]), 1), inv2))
                    .collect()
            })
            .collect();
        let bits = self.reduce_with(s, &highs, ctx.deg_high())?;
        // Round 3: in-field check b (1 - b) = 0 under fresh zero-slot blinds.
        let checks: Vec<Vec<u64>> = bits
            .iter()
            .map(|b| {
                let (rd, r2d) = self.doubles.pop().unwrap();
                let z = vsub(&r2d, &rd);
                vadd(&vsub(b, &hadamard(b, b)), &z)
            })
            .collect();
        let jobs: Vec<OpenJob<'_>> = checks
            .iter()
            .map(|sh| OpenJob {
                shares: sh,
                deg: 2 * ctx.d,
                delivery: Delivery::Slots,
            })
            .collect();
        let out = s.open_round(&jobs)?;
        for (b, slots) in bits.into_iter().zip(out.slots) {
            if slots.iter().all(|&v| v == 0) {
                self.bits.push(b);
            } else {
                self.bits_rejected += 1;
            }
        }
        Ok(())
    }

    /// Fill the pools ahead of time (offline): `bits` random-bit sharings and `doubles` double sharings.
    pub fn reserve(&mut self, s: &mut ClusterSession, bits: usize, doubles: usize) -> Result<(), ClusterError> {
        s.offline(|s| {
            while self.bits.len() < bits {
                let before = self.bits.len();
                self.make_bits(s, bits - before)?;
                if self.bits.len() == before {
                    return Err(ClusterError::Usage("reserve: Damgard bit generation made no progress".into()));
                }
            }
            self.deal_doubles(s, doubles)?;
            if s.geo.deg_budget > 2 * s.ctx.d {
                self.deal_zero_masks(s, doubles / 4)?;
            }
            Ok(())
        })
    }

    fn take_bits(&mut self, s: &mut ClusterSession, count: usize) -> Result<Vec<Vec<u64>>, ClusterError> {
        while self.bits.len() < count {
            let before = self.bits.len();
            let want = (count - before).max(1024);
            s.offline(|s| self.make_bits(s, want))?;
            if self.bits.len() == before {
                return Err(ClusterError::Usage("take_bits: Damgard bit generation made no progress".into()));
            }
        }
        let at = self.bits.len() - count;
        Ok(self.bits.split_off(at))
    }

    fn take_trunc(&mut self, s: &mut ClusterSession, f: u32) -> Result<TruncCorr, ClusterError> {
        let bits = self.take_bits(s, 61)?;
        let n = s.ctx.n;
        let mut r = vec![0u64; n];
        let mut r_shift = vec![0u64; n];
        let f_usize = f as usize;
        for i in 0..n {
            let mut acc_r = 0u128;
            let mut acc_rs = 0u128;
            for (k, b) in bits.iter().enumerate() {
                let bi = b[i] as u128;
                acc_r = acc_r.wrapping_add(bi << k);
                if k >= f_usize {
                    acc_rs = acc_rs.wrapping_add(bi << (k - f_usize));
                }
            }
            r[i] = m61_reduce128(acc_r);
            r_shift[i] = m61_reduce128(acc_rs);
        }
        Ok(TruncCorr {
            r,
            r_shift,
            r_msb: bits[60].clone(),
        })
    }

    /// DIK degree reduction of every sharing in `zs` (degree `<= deg`, `deg <= deg_budget`) to degree `d` in
    /// ONE round.
    fn reduce_with(
        &mut self,
        s: &mut ClusterSession,
        zs: &[Vec<u64>],
        deg: usize,
    ) -> Result<Vec<Vec<u64>>, ClusterError> {
        if zs.is_empty() {
            return Ok(Vec::new());
        }
        let ctx = s.ctx.clone();
        if self.doubles.len() < zs.len() {
            let want = zs.len().max(4096);
            s.offline(|s| self.deal_doubles(s, want))?;
        }
        if deg > 2 * ctx.d && self.zero_masks.len() < zs.len() {
            let want = zs.len().max(4096);
            s.offline(|s| self.deal_zero_masks(s, want))?;
        }
        let mut open_deg = 2 * ctx.d;
        let mut pairs = Vec::with_capacity(zs.len());
        let mut masked = Vec::with_capacity(zs.len());
        for z in zs {
            let (rd, r2d) = self.take_double(s)?;
            let mut m = vadd(z, &r2d);
            if deg > 2 * ctx.d {
                let (zm, zdeg) = self.take_zero(s, deg)?;
                m = vadd(&m, &zm);
                open_deg = zdeg;
            }
            masked.push(m);
            pairs.push((rd, r2d));
        }
        let jobs: Vec<OpenJob<'_>> = masked
            .iter()
            .map(|sh| OpenJob {
                shares: sh,
                deg: open_deg,
                delivery: Delivery::Evals(Derive::Identity),
            })
            .collect();
        let out = s.open_round(&jobs)?;
        Ok(out
            .evals
            .iter()
            .zip(&pairs)
            .map(|(ev, (rd, _))| vsub(&ev[0], rd))
            .collect())
    }

    /// 100% multi-dealer MPC generation of `count` [`OneHotGatePreproc`] blocks for any power-of-two ring
    /// (`ring_buckets = 2^m >= 4`). Uses 61 verified Damgard random bits per block (`r_g = sum 2^k b_k`) and
    /// builds `(e_j, e_j * r_g, e_j * r_g^2)` in **3 batched offline rounds** for `ring_buckets = 64` (exact
    /// `ceil(log2(8))` depth lower bound, zero single dealer).
    pub fn take_onehot_gate_batch(
        &mut self,
        s: &mut ClusterSession,
        sw: &OneHotQuadSwiGlu,
        count: usize,
    ) -> Result<Vec<OneHotGatePreproc>, ClusterError> {
        if count == 0 {
            return Ok(Vec::new());
        }
        let ring = sw.ring_buckets;
        if !ring.is_power_of_two() || ring < 4 {
            return Err(ClusterError::Usage(format!(
                "take_onehot_gate_batch: ring_buckets {ring} must be a power of two >= 4 for multi-dealer MPC"
            )));
        }
        let m_bits = ring.trailing_zeros() as usize;
        let fb = sw.fb as usize;
        if fb + m_bits > 61 {
            return Err(ClusterError::Usage(format!(
                "take_onehot_gate_batch: fb ({fb}) + log2(ring) ({m_bits}) > 61"
            )));
        }
        let n = s.ctx.n;
        let d2 = 2 * s.ctx.d;

        s.offline(|s| {
            let all_bits = self.take_bits(s, 61 * count)?;
            let mut rgs = Vec::with_capacity(count);
            let mut idx_bits: Vec<Vec<Vec<u64>>> = Vec::with_capacity(count);
            for ch in 0..count {
                let slice = &all_bits[ch * 61..(ch + 1) * 61];
                rgs.push(combine_bits_u61(slice, n));
                idx_bits.push(slice[fb..fb + m_bits].to_vec());
            }

            // Offline Round 1: pair index bits into 2-bit one-hot groups (1 mult each) + rg^2.
            let n_pairs = m_bits / 2;
            let mut zs = Vec::with_capacity(count * (n_pairs + 1));
            for ch in 0..count {
                for p in 0..n_pairs {
                    zs.push(hadamard(&idx_bits[ch][2 * p], &idx_bits[ch][2 * p + 1]));
                }
                zs.push(hadamard(&rgs[ch], &rgs[ch]));
            }
            let r1 = self.reduce_with(s, &zs, d2)?;
            let mut r1_it = r1.into_iter();
            let mut rg2s = Vec::with_capacity(count);
            let mut groups: Vec<Vec<Vec<Vec<u64>>>> = Vec::with_capacity(count);
            for ch in 0..count {
                let mut gs = Vec::with_capacity(m_bits.div_ceil(2));
                for p in 0..n_pairs {
                    let u0 = &idx_bits[ch][2 * p];
                    let u1 = &idx_bits[ch][2 * p + 1];
                    let b01 = r1_it.next().unwrap();
                    let g3 = b01;
                    let g2 = vsub(u1, &g3);
                    let g1 = vsub(u0, &g3);
                    let g0 = vadd(&sub_from_const(1, &vadd(u0, u1)), &g3);
                    gs.push(vec![g0, g1, g2, g3]);
                }
                if m_bits % 2 == 1 {
                    let u = &idx_bits[ch][m_bits - 1];
                    gs.push(vec![sub_from_const(1, u), u.clone()]);
                }
                rg2s.push(r1_it.next().unwrap());
                groups.push(gs);
            }

            // Special case m_bits == 2 (ring == 4): 1 group already holds sh_one; scale by rg, rg2 in 1 round.
            if groups[0].len() == 1 {
                let mut zs = Vec::with_capacity(count * 2 * (ring - 1));
                for ch in 0..count {
                    let g = &groups[ch][0];
                    for j in 1..ring {
                        zs.push(hadamard(&g[j], &rgs[ch]));
                    }
                    for j in 1..ring {
                        zs.push(hadamard(&g[j], &rg2s[ch]));
                    }
                }
                let prods = self.reduce_with(s, &zs, d2)?;
                let mut pit = prods.into_iter();
                let mut out = Vec::with_capacity(count);
                for ch in 0..count {
                    let sh_one = groups[ch].pop().unwrap();
                    let sh_rg = reconstruct_scaled_onehot(&rgs[ch], ring, &mut pit);
                    let sh_rg2 = reconstruct_scaled_onehot(&rg2s[ch], ring, &mut pit);
                    out.push(OneHotGatePreproc {
                        sh_rg_open: rgs[ch].clone(),
                        sh_one,
                        sh_rg,
                        sh_rg2,
                    });
                }
                return Ok(out);
            }

            // Reduce group count down to 2 via sum-preserving tensor products. When len == 3 (the penultimate
            // step for m = 5, 6), piggyback `right * rg` and `right * rg2` into the same round!
            let mut right_rg: Vec<Vec<Vec<u64>>> = Vec::new();
            let mut right_rg2: Vec<Vec<Vec<u64>>> = Vec::new();
            while groups[0].len() > 2 {
                let k_groups = groups[0].len();
                let piggyback_right = k_groups == 3;
                let n_comb = k_groups / 2;
                let mut zs = Vec::new();
                for ch in 0..count {
                    for p in 0..n_comb {
                        let a = &groups[ch][2 * p];
                        let b = &groups[ch][2 * p + 1];
                        for j in 1..b.len() {
                            for i in 1..a.len() {
                                zs.push(hadamard(&a[i], &b[j]));
                            }
                        }
                    }
                    if piggyback_right {
                        let r = &groups[ch][2];
                        for j in 1..r.len() {
                            zs.push(hadamard(&r[j], &rgs[ch]));
                        }
                        for j in 1..r.len() {
                            zs.push(hadamard(&r[j], &rg2s[ch]));
                        }
                    }
                }
                let prods = self.reduce_with(s, &zs, d2)?;
                let mut pit = prods.into_iter();
                if piggyback_right {
                    right_rg = Vec::with_capacity(count);
                    right_rg2 = Vec::with_capacity(count);
                }
                for ch in 0..count {
                    let mut next_gs = Vec::with_capacity(k_groups.div_ceil(2));
                    for p in 0..n_comb {
                        let a = &groups[ch][2 * p];
                        let b = &groups[ch][2 * p + 1];
                        next_gs.push(reconstruct_tensor_onehot(a, b, &mut pit));
                    }
                    if k_groups % 2 == 1 {
                        next_gs.push(groups[ch][k_groups - 1].clone());
                    }
                    if piggyback_right {
                        let rlen = groups[ch][2].len();
                        right_rg.push(reconstruct_scaled_onehot(&rgs[ch], rlen, &mut pit));
                        right_rg2.push(reconstruct_scaled_onehot(&rg2s[ch], rlen, &mut pit));
                    }
                    groups[ch] = next_gs;
                }
            }

            if right_rg.is_empty() {
                let rlen = groups[0][1].len();
                let mut zs = Vec::with_capacity(count * 2 * (rlen - 1));
                for ch in 0..count {
                    let r = &groups[ch][1];
                    for j in 1..rlen {
                        zs.push(hadamard(&r[j], &rgs[ch]));
                    }
                    for j in 1..rlen {
                        zs.push(hadamard(&r[j], &rg2s[ch]));
                    }
                }
                let prods = self.reduce_with(s, &zs, d2)?;
                let mut pit = prods.into_iter();
                right_rg = Vec::with_capacity(count);
                right_rg2 = Vec::with_capacity(count);
                for ch in 0..count {
                    right_rg.push(reconstruct_scaled_onehot(&rgs[ch], rlen, &mut pit));
                    right_rg2.push(reconstruct_scaled_onehot(&rg2s[ch], rlen, &mut pit));
                }
            }

            // Final round: combine (left, right) -> sh_one, (left, right_rg) -> sh_rg, (left, right_rg2) -> sh_rg2.
            let na = groups[0][0].len();
            let nb = groups[0][1].len();
            let mut zs = Vec::with_capacity(count * ((na - 1) * (nb - 1) + 2 * (na - 1) * nb));
            for ch in 0..count {
                let a = &groups[ch][0];
                let b = &groups[ch][1];
                let b_rg = &right_rg[ch];
                let b_rg2 = &right_rg2[ch];
                for j in 1..nb {
                    for i in 1..na {
                        zs.push(hadamard(&a[i], &b[j]));
                    }
                }
                for j in 0..nb {
                    for i in 1..na {
                        zs.push(hadamard(&a[i], &b_rg[j]));
                    }
                }
                for j in 0..nb {
                    for i in 1..na {
                        zs.push(hadamard(&a[i], &b_rg2[j]));
                    }
                }
            }
            let prods = self.reduce_with(s, &zs, d2)?;
            let mut pit = prods.into_iter();
            let mut out = Vec::with_capacity(count);
            for ch in 0..count {
                let a = &groups[ch][0];
                let b = &groups[ch][1];
                let sh_one = reconstruct_tensor_onehot(a, b, &mut pit);
                let sh_rg = reconstruct_tensor_left_onehot(a, &right_rg[ch], &mut pit);
                let sh_rg2 = reconstruct_tensor_left_onehot(a, &right_rg2[ch], &mut pit);
                out.push(OneHotGatePreproc {
                    sh_rg_open: rgs[ch].clone(),
                    sh_one,
                    sh_rg,
                    sh_rg2,
                });
            }
            Ok(out)
        })
    }

    /// 100% multi-dealer MPC generation of `count` full [`OneHotQuadPreproc`] blocks (for two-open `SwiGLU` in
    /// minimal-budget mode): `take_onehot_gate_batch` + 1 offline round multiplying by uniform `[[r_u]]_d`
    /// (`4` offline rounds total for `ring_buckets = 64`, exact `ceil(log2(9))` lower bound).
    pub fn take_onehot_quad_batch(
        &mut self,
        s: &mut ClusterSession,
        sw: &OneHotQuadSwiGlu,
        count: usize,
    ) -> Result<Vec<OneHotQuadPreproc>, ClusterError> {
        if count == 0 {
            return Ok(Vec::new());
        }
        let gates = self.take_onehot_gate_batch(s, sw, count)?;
        let ring = sw.ring_buckets;
        let d2 = 2 * s.ctx.d;
        s.offline(|s| {
            let mut rus = Vec::with_capacity(count);
            for _ in 0..count {
                rus.push(self.take_double(s)?.0);
            }
            let mut zs = Vec::with_capacity(count * (3 * ring - 1));
            for (g, ru) in gates.iter().zip(&rus) {
                for j in 1..ring {
                    zs.push(hadamard(&g.sh_one[j], ru));
                }
                for j in 0..ring {
                    zs.push(hadamard(&g.sh_rg[j], ru));
                }
                for j in 0..ring {
                    zs.push(hadamard(&g.sh_rg2[j], ru));
                }
            }
            let prods = self.reduce_with(s, &zs, d2)?;
            let mut pit = prods.into_iter();
            let mut out = Vec::with_capacity(count);
            for (g, ru) in gates.into_iter().zip(rus) {
                let sh_ru = reconstruct_scaled_onehot(&ru, ring, &mut pit);
                let sh_rgu: Vec<Vec<u64>> = (0..ring).map(|_| pit.next().unwrap()).collect();
                let sh_rg2u: Vec<Vec<u64>> = (0..ring).map(|_| pit.next().unwrap()).collect();
                out.push(OneHotQuadPreproc {
                    sh_rg_open: g.sh_rg_open,
                    sh_ru_open: ru,
                    sh_one: g.sh_one,
                    sh_ru,
                    sh_rg: g.sh_rg,
                    sh_rgu,
                    sh_rg2: g.sh_rg2,
                    sh_rg2u,
                });
            }
            Ok(out)
        })
    }
}

/// Reconstruct `B * S` from `(B[1..nb] * S)` using `sum_j B[j] = 1`.
fn reconstruct_scaled_onehot(s: &[u64], nb: usize, prods: &mut impl Iterator<Item = Vec<u64>>) -> Vec<Vec<u64>> {
    let mut out = Vec::with_capacity(nb);
    let mut c0 = s.to_vec();
    out.push(Vec::new());
    for _ in 1..nb {
        let v = prods.next().unwrap();
        vsub_assign(&mut c0, &v);
        out.push(v);
    }
    out[0] = c0;
    out
}

/// Reconstruct `A (x) B` (index `i + na * j`) from `(A[1..na] * B[1..nb])` using `sum A = 1, sum B = 1`.
fn reconstruct_tensor_onehot(
    a: &[Vec<u64>],
    b: &[Vec<u64>],
    prods: &mut impl Iterator<Item = Vec<u64>>,
) -> Vec<Vec<u64>> {
    let (na, nb) = (a.len(), b.len());
    let mut out = vec![Vec::new(); na * nb];
    for j in 1..nb {
        let mut col0 = b[j].clone();
        for i in 1..na {
            let v = prods.next().unwrap();
            vsub_assign(&mut col0, &v);
            out[i + na * j] = v;
        }
        out[na * j] = col0;
    }
    for i in 1..na {
        let mut row0 = a[i].clone();
        for j in 1..nb {
            vsub_assign(&mut row0, &out[i + na * j]);
        }
        out[i] = row0;
    }
    let mut c00 = a[0].clone();
    for j in 1..nb {
        vsub_assign(&mut c00, &out[na * j]);
    }
    out[0] = c00;
    out
}

/// Reconstruct `A (x) V` (index `i + na * j`) from `(A[1..na] * V[0..nb])` using `sum A = 1`.
fn reconstruct_tensor_left_onehot(
    a: &[Vec<u64>],
    v: &[Vec<u64>],
    prods: &mut impl Iterator<Item = Vec<u64>>,
) -> Vec<Vec<u64>> {
    let (na, nb) = (a.len(), v.len());
    let mut out = vec![Vec::new(); na * nb];
    for j in 0..nb {
        let mut col0 = v[j].clone();
        for i in 1..na {
            let p = prods.next().unwrap();
            vsub_assign(&mut col0, &p);
            out[i + na * j] = p;
        }
        out[na * j] = col0;
    }
    out
}

// =========================================================================================================
// Projection & Sub-Layer Weight Types (FFN, GDN, GQA Attention)
// =========================================================================================================

/// Ternary projection `y = diag(scale) * W * x` (`W` row-major `rows x cols`, entries in `{-1, 0, 1}`).
#[derive(Clone, Debug)]
pub struct TernaryProj {
    pub rows: usize,
    pub cols: usize,
    pub w: Vec<i8>,
    pub scale: Vec<f64>,
}

impl TernaryProj {
    pub fn random(rows: usize, cols: usize, scale: f64, rng: &mut FountainRng) -> Self {
        Self {
            rows,
            cols,
            w: (0..rows * cols).map(|_| (rng.next_u64() % 3) as i8 - 1).collect(),
            scale: (0..rows).map(|_| scale * (0.75 + 0.5 * rng.next_f64())).collect(),
        }
    }

    pub fn apply_f64(&self, x: &[f64]) -> Vec<f64> {
        (0..self.rows)
            .map(|o| {
                let acc: f64 = (0..self.cols).map(|c| f64::from(self.w[o * self.cols + c]) * x[c]).sum();
                acc * self.scale[o]
            })
            .collect()
    }
}

/// Full-precision small dense projection `y = W * x` (used for GDN scalar gate projections `in_proj_a`, `in_proj_b`).
#[derive(Clone, Debug)]
pub struct DenseProj {
    pub rows: usize,
    pub cols: usize,
    pub w: Vec<f64>,
}

impl DenseProj {
    pub fn random(rows: usize, cols: usize, scale: f64, rng: &mut FountainRng) -> Self {
        Self {
            rows,
            cols,
            w: (0..rows * cols).map(|_| scale * (2.0 * rng.next_f64() - 1.0)).collect(),
        }
    }

    pub fn apply_f64(&self, x: &[f64]) -> Vec<f64> {
        (0..self.rows)
            .map(|o| (0..self.cols).map(|c| self.w[o * self.cols + c] * x[c]).sum())
            .collect()
    }
}

/// Weights of one Bonsai FFN sub-layer: `RMSNorm` gain, fused `[gate | up]`, `down`.
#[derive(Clone, Debug)]
pub struct ClusterFfnWeights {
    pub norm_gain: Vec<f64>,
    pub eps: f64,
    pub gate: TernaryProj,
    pub up: TernaryProj,
    pub down: TernaryProj,
}

impl ClusterFfnWeights {
    pub fn random(hidden: usize, inter: usize, rng: &mut FountainRng) -> Self {
        Self {
            norm_gain: (0..hidden).map(|_| 0.8 + 0.4 * rng.next_f64()).collect(),
            eps: 1e-5,
            gate: TernaryProj::random(inter, hidden, 0.6 / (hidden as f64).sqrt(), rng),
            up: TernaryProj::random(inter, hidden, 0.6 / (hidden as f64).sqrt(), rng),
            down: TernaryProj::random(hidden, inter, 0.6 / (inter as f64).sqrt(), rng),
        }
    }

    /// Cleartext reference of [`ClusterEngine::ffn_forward`] for one token.
    pub fn reference(&self, x: &[f64]) -> Vec<f64> {
        let ms = x.iter().map(|v| v * v).sum::<f64>() / x.len() as f64;
        let inv = 1.0 / (ms + self.eps).sqrt();
        let h: Vec<f64> = x.iter().zip(&self.norm_gain).map(|(v, g)| v * inv * g).collect();
        let g = self.gate.apply_f64(&h);
        let u = self.up.apply_f64(&h);
        let a: Vec<f64> = g.iter().zip(&u).map(|(&gv, &uv)| silu(gv) * uv).collect();
        let y = self.down.apply_f64(&a);
        x.iter().zip(&y).map(|(a, b)| a + b).collect()
    }
}

/// Weights of one Bonsai 2.5 Gated-DeltaNet (GDN) mixer sub-layer.
#[derive(Clone, Debug)]
pub struct ClusterGdnWeights {
    pub hidden: usize,
    pub nk: usize,
    pub nv: usize,
    pub hd: usize,
    pub conv_k: usize,
    pub norm_gain: Vec<f64>,
    pub eps: f64,
    pub in_proj_qkv: TernaryProj,
    pub in_proj_z: TernaryProj,
    pub in_proj_a: DenseProj,
    pub in_proj_b: DenseProj,
    /// Depthwise causal conv taps `[ch * conv_k + j]`, `j = 0` oldest .. `j = conv_k - 1` current.
    pub conv_w: Vec<f64>,
    pub dt_bias: Vec<f64>,
    pub a_log: Vec<f64>,
    pub out_norm_gain: Vec<f64>,
    pub out_proj: TernaryProj,
}

impl ClusterGdnWeights {
    pub fn random(hidden: usize, nk: usize, nv: usize, hd: usize, conv_k: usize, rng: &mut FountainRng) -> Self {
        assert!(nv % nk == 0 && conv_k >= 1);
        let key_dim = nk * hd;
        let val_dim = nv * hd;
        let qkv_dim = 2 * key_dim + val_dim;
        Self {
            hidden,
            nk,
            nv,
            hd,
            conv_k,
            norm_gain: (0..hidden).map(|_| 0.8 + 0.4 * rng.next_f64()).collect(),
            eps: 1e-5,
            in_proj_qkv: TernaryProj::random(qkv_dim, hidden, 0.5 / (hidden as f64).sqrt(), rng),
            in_proj_z: TernaryProj::random(val_dim, hidden, 0.5 / (hidden as f64).sqrt(), rng),
            in_proj_a: DenseProj::random(nv, hidden, 0.4 / (hidden as f64).sqrt(), rng),
            in_proj_b: DenseProj::random(nv, hidden, 0.4 / (hidden as f64).sqrt(), rng),
            conv_w: (0..qkv_dim * conv_k)
                .map(|j| {
                    let tap = j % conv_k;
                    let base = if tap == conv_k - 1 { 0.6 } else { 0.15 };
                    base * (0.7 + 0.6 * rng.next_f64())
                })
                .collect(),
            dt_bias: (0..nv).map(|_| 0.3 + 0.4 * rng.next_f64()).collect(),
            a_log: (0..nv).map(|_| -0.6 + 0.4 * rng.next_f64()).collect(),
            out_norm_gain: (0..hd).map(|_| 0.8 + 0.4 * rng.next_f64()).collect(),
            out_proj: TernaryProj::random(hidden, val_dim, 0.5 / (val_dim as f64).sqrt(), rng),
        }
    }

    pub fn key_dim(&self) -> usize {
        self.nk * self.hd
    }

    pub fn val_dim(&self) -> usize {
        self.nv * self.hd
    }

    pub fn qkv_dim(&self) -> usize {
        2 * self.key_dim() + self.val_dim()
    }

    /// Cleartext reference of one decode step of [`ClusterEngine::gdn_forward`] for a single token stream.
    /// `conv_hist` stores up to `conv_k - 1` previous pre-conv `qkv` frames (oldest first); `state` has `nv`
    /// head matrices of length `hd * hd` (`state[h][i * hd + j]`).
    pub fn reference(&self, x: &[f64], conv_hist: &mut Vec<Vec<f64>>, state: &mut [Vec<f64>]) -> Vec<f64> {
        let ms = x.iter().map(|v| v * v).sum::<f64>() / x.len() as f64;
        let inv = 1.0 / (ms + self.eps).sqrt();
        let h: Vec<f64> = x.iter().zip(&self.norm_gain).map(|(v, g)| v * inv * g).collect();

        let qkv_pre = self.in_proj_qkv.apply_f64(&h);
        let z = self.in_proj_z.apply_f64(&h);
        let a_in = self.in_proj_a.apply_f64(&h);
        let b_in = self.in_proj_b.apply_f64(&h);

        let qkv_dim = self.qkv_dim();
        let mut qkv_conv = vec![0.0f64; qkv_dim];
        let past = conv_hist.len();
        for ch in 0..qkv_dim {
            let mut acc = self.conv_w[ch * self.conv_k + (self.conv_k - 1)] * qkv_pre[ch];
            for age in 1..self.conv_k {
                if age <= past {
                    let tap = self.conv_k - 1 - age;
                    acc += self.conv_w[ch * self.conv_k + tap] * conv_hist[past - age][ch];
                }
            }
            qkv_conv[ch] = silu(acc);
        }
        if self.conv_k > 1 {
            conv_hist.push(qkv_pre);
            if conv_hist.len() > self.conv_k - 1 {
                conv_hist.remove(0);
            }
        }

        let key_dim = self.key_dim();
        let q_raw = &qkv_conv[..key_dim];
        let k_raw = &qkv_conv[key_dim..2 * key_dim];
        let v = &qkv_conv[2 * key_dim..];

        let inv_sqrt_hd = 1.0 / (self.hd as f64).sqrt();
        let mut q_norm = vec![0.0f64; key_dim];
        let mut k_norm = vec![0.0f64; key_dim];
        for kh in 0..self.nk {
            let qs = &q_raw[kh * self.hd..(kh + 1) * self.hd];
            let ks = &k_raw[kh * self.hd..(kh + 1) * self.hd];
            let iq = inv_sqrt_hd / (qs.iter().map(|v| v * v).sum::<f64>() + self.eps).sqrt();
            let ik = 1.0 / (ks.iter().map(|v| v * v).sum::<f64>() + self.eps).sqrt();
            for j in 0..self.hd {
                q_norm[kh * self.hd + j] = qs[j] * iq;
                k_norm[kh * self.hd + j] = ks[j] * ik;
            }
        }

        let gqa = self.nv / self.nk;
        let mut gated = vec![0.0f64; self.val_dim()];
        for vh in 0..self.nv {
            let kh = vh / gqa;
            let beta = sigmoid(b_in[vh]);
            let alpha = (-self.a_log[vh].exp() * softplus(a_in[vh] + self.dt_bias[vh])).exp();
            let st = &mut state[vh];
            let ks = &k_norm[kh * self.hd..(kh + 1) * self.hd];
            let qs = &q_norm[kh * self.hd..(kh + 1) * self.hd];
            let vs = &v[vh * self.hd..(vh + 1) * self.hd];
            let mut o = vec![0.0f64; self.hd];
            for j in 0..self.hd {
                let mut sk = 0.0;
                for i in 0..self.hd {
                    let s_dec = alpha * st[i * self.hd + j];
                    st[i * self.hd + j] = s_dec;
                    sk += s_dec * ks[i];
                }
                let delta = beta * (vs[j] - sk);
                let mut oj = 0.0;
                for i in 0..self.hd {
                    st[i * self.hd + j] += ks[i] * delta;
                    oj += st[i * self.hd + j] * qs[i];
                }
                o[j] = oj;
            }
            let oms = o.iter().map(|v| v * v).sum::<f64>() / self.hd as f64;
            let oinv = 1.0 / (oms + self.eps).sqrt();
            for j in 0..self.hd {
                gated[vh * self.hd + j] = o[j] * oinv * self.out_norm_gain[j] * silu(z[vh * self.hd + j]);
            }
        }
        let y = self.out_proj.apply_f64(&gated);
        x.iter().zip(&y).map(|(a, b)| a + b).collect()
    }
}

/// Secret-shared constant-size recurrent state for [`ClusterEngine::gdn_forward`] across `l` parallel streams.
#[derive(Clone, Debug)]
pub struct ClusterGdnState {
    pub nk: usize,
    pub nv: usize,
    pub hd: usize,
    pub conv_k: usize,
    /// Up to `conv_k - 1` previous pre-conv `qkv` channel frames (oldest first).
    pub conv_buf: Vec<Vec<Vec<u64>>>,
    /// Degree of `conv_buf` sharings.
    pub conv_deg: usize,
    /// `nv * hd * hd` secret-shared recurrent state entries (`s[(h * hd + i) * hd + j]`) at scale `2^CLUSTER_F_X`.
    pub s: Vec<Vec<u64>>,
    /// Degree of `s` sharings.
    pub s_deg: usize,
}

impl ClusterGdnState {
    pub fn zeros(ctx: &PssContext, nk: usize, nv: usize, hd: usize, conv_k: usize) -> Self {
        Self {
            nk,
            nv,
            hd,
            conv_k,
            conv_buf: Vec::new(),
            conv_deg: 0,
            s: vec![vec![0u64; ctx.n]; nv * hd * hd],
            s_deg: 0,
        }
    }
}

/// Output of [`ClusterEngine::gdn_forward`].
#[derive(Clone, Debug)]
pub struct GdnOutput {
    pub channels: Vec<Vec<u64>>,
    pub deg: usize,
    pub stages: Vec<StageCost>,
    pub total: StageCost,
}

/// Weights of one Bonsai 2.5 full-GQA attention mixer sub-layer (matching `Qwen3NextAttention` / `attn_rns`).
#[derive(Clone, Debug)]
pub struct ClusterAttnWeights {
    pub hidden: usize,
    pub nq: usize,
    pub nkv: usize,
    pub hd: usize,
    pub rotary_dim: usize,
    pub rope_theta: f64,
    pub norm_gain: Vec<f64>,
    pub eps: f64,
    pub q_proj: TernaryProj,
    pub gate_proj: TernaryProj,
    pub k_proj: TernaryProj,
    pub v_proj: TernaryProj,
    pub q_norm_gain: Vec<f64>,
    pub k_norm_gain: Vec<f64>,
    pub o_proj: TernaryProj,
}

impl ClusterAttnWeights {
    pub fn random(
        hidden: usize,
        nq: usize,
        nkv: usize,
        hd: usize,
        rotary_dim: usize,
        rng: &mut FountainRng,
    ) -> Self {
        assert!(nq % nkv == 0 && rotary_dim <= hd && rotary_dim % 2 == 0);
        let q_dim = nq * hd;
        let kv_dim = nkv * hd;
        Self {
            hidden,
            nq,
            nkv,
            hd,
            rotary_dim,
            rope_theta: 1e7,
            norm_gain: (0..hidden).map(|_| 0.8 + 0.4 * rng.next_f64()).collect(),
            eps: 1e-5,
            q_proj: TernaryProj::random(q_dim, hidden, 0.5 / (hidden as f64).sqrt(), rng),
            gate_proj: TernaryProj::random(q_dim, hidden, 0.5 / (hidden as f64).sqrt(), rng),
            k_proj: TernaryProj::random(kv_dim, hidden, 0.5 / (hidden as f64).sqrt(), rng),
            v_proj: TernaryProj::random(kv_dim, hidden, 0.5 / (hidden as f64).sqrt(), rng),
            q_norm_gain: (0..hd).map(|_| 0.8 + 0.4 * rng.next_f64()).collect(),
            k_norm_gain: (0..hd).map(|_| 0.8 + 0.4 * rng.next_f64()).collect(),
            o_proj: TernaryProj::random(hidden, q_dim, 0.5 / (q_dim as f64).sqrt(), rng),
        }
    }

    fn apply_partial_rope_f64(&self, v: &mut [f64], pos: usize) {
        let half = self.rotary_dim / 2;
        for i in 0..half {
            let theta = (pos as f64) * self.rope_theta.powf(-((2 * i) as f64) / self.rotary_dim as f64);
            let (s, c) = theta.sin_cos();
            let a = v[i];
            let b = v[i + half];
            v[i] = a * c - b * s;
            v[i + half] = a * s + b * c;
        }
    }

    /// Cleartext reference of one decode step of [`ClusterEngine::attn_forward`] at position `pos`.
    pub fn reference(&self, x: &[f64], pos: usize, kv_k: &mut Vec<Vec<f64>>, kv_v: &mut Vec<Vec<f64>>) -> Vec<f64> {
        let ms = x.iter().map(|v| v * v).sum::<f64>() / x.len() as f64;
        let inv = 1.0 / (ms + self.eps).sqrt();
        let h: Vec<f64> = x.iter().zip(&self.norm_gain).map(|(v, g)| v * inv * g).collect();

        let q_raw = self.q_proj.apply_f64(&h);
        let gate = self.gate_proj.apply_f64(&h);
        let k_raw = self.k_proj.apply_f64(&h);
        let v = self.v_proj.apply_f64(&h);

        let mut qn = vec![0.0f64; self.nq * self.hd];
        for qh in 0..self.nq {
            let s = &q_raw[qh * self.hd..(qh + 1) * self.hd];
            let rms = (s.iter().map(|v| v * v).sum::<f64>() / self.hd as f64 + self.eps).sqrt();
            let dst = &mut qn[qh * self.hd..(qh + 1) * self.hd];
            for j in 0..self.hd {
                dst[j] = s[j] / rms * self.q_norm_gain[j];
            }
            self.apply_partial_rope_f64(dst, pos);
        }
        let mut kn = vec![0.0f64; self.nkv * self.hd];
        for kh in 0..self.nkv {
            let s = &k_raw[kh * self.hd..(kh + 1) * self.hd];
            let rms = (s.iter().map(|v| v * v).sum::<f64>() / self.hd as f64 + self.eps).sqrt();
            let dst = &mut kn[kh * self.hd..(kh + 1) * self.hd];
            for j in 0..self.hd {
                dst[j] = s[j] / rms * self.k_norm_gain[j];
            }
            self.apply_partial_rope_f64(dst, pos);
        }
        kv_k.push(kn);
        kv_v.push(v);

        let seq_len = kv_k.len();
        let gqa = self.nq / self.nkv;
        let inv_sqrt_hd = 1.0 / (self.hd as f64).sqrt();
        let mut gated = vec![0.0f64; self.nq * self.hd];
        for qh in 0..self.nq {
            let kh = qh / gqa;
            let qv = &qn[qh * self.hd..(qh + 1) * self.hd];
            let mut scores = Vec::with_capacity(seq_len);
            let mut max_s = f64::NEG_INFINITY;
            for p in 0..seq_len {
                let kv = &kv_k[p][kh * self.hd..(kh + 1) * self.hd];
                let sc = qv.iter().zip(kv).map(|(a, b)| a * b).sum::<f64>() * inv_sqrt_hd;
                if sc > max_s {
                    max_s = sc;
                }
                scores.push(sc);
            }
            let exps: Vec<f64> = scores.iter().map(|&s| (s - max_s).exp()).collect();
            let z_sum: f64 = exps.iter().sum();
            for j in 0..self.hd {
                let mut acc = 0.0;
                for p in 0..seq_len {
                    acc += exps[p] * kv_v[p][kh * self.hd + j];
                }
                let o = acc / z_sum;
                let idx = qh * self.hd + j;
                gated[idx] = o * sigmoid(gate[idx]);
            }
        }
        let y = self.o_proj.apply_f64(&gated);
        x.iter().zip(&y).map(|(a, b)| a + b).collect()
    }
}

/// Secret-shared KV cache for [`ClusterEngine::attn_forward`] across `l` parallel streams.
#[derive(Clone, Debug, Default)]
pub struct ClusterKvCache {
    /// Cached normalized + RoPE-rotated keys: `k[step][ch]` (`ch < nkv * hd`) at scale `2^CLUSTER_F_X`.
    pub k: Vec<Vec<Vec<u64>>>,
    /// Cached values: `v[step][ch]` (`ch < nkv * hd`) at scale `2^CLUSTER_F_X`.
    pub v: Vec<Vec<Vec<u64>>>,
    pub deg: usize,
}

impl ClusterKvCache {
    pub fn new() -> Self {
        Self::default()
    }

    pub fn seq_len(&self) -> usize {
        self.k.len()
    }
}

/// Output of [`ClusterEngine::attn_forward`].
#[derive(Clone, Debug)]
pub struct AttnOutput {
    pub channels: Vec<Vec<u64>>,
    pub deg: usize,
    pub stages: Vec<StageCost>,
    pub total: StageCost,
}

/// Rounds and traffic of one barrier or sub-layer, measured from the session log.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StageCost {
    pub name: &'static str,
    pub rounds: usize,
    pub openings: usize,
    pub words_up_per_holder: usize,
    pub words_down_per_holder: usize,
}

fn stage_cost(name: &'static str, before: &ClusterLog, after: &ClusterLog) -> StageCost {
    StageCost {
        name,
        rounds: after.rounds - before.rounds,
        openings: after.openings - before.openings,
        words_up_per_holder: after.words_up_per_holder - before.words_up_per_holder,
        words_down_per_holder: after.words_down_per_holder - before.words_down_per_holder,
    }
}

/// Output of [`ClusterEngine::ffn_forward`].
#[derive(Clone, Debug)]
pub struct FfnOutput {
    /// Sharings of the sub-layer output, one per hidden channel, at scale `2^CLUSTER_F_X`.
    pub channels: Vec<Vec<u64>>,
    /// Degree of `channels`.
    pub deg: usize,
    /// Online cost per stage (`RMSNorm`, `[gate | up]`, `SwiGLU`, `down`).
    pub stages: Vec<StageCost>,
    /// Online cost of the whole sub-layer.
    pub total: StageCost,
}

// =========================================================================================================
// Engine: batched barriers & Bonsai 2.5 sub-layers
// =========================================================================================================

/// A cluster session plus its 100% multi-dealer preprocessing pools and 1-hop activation spline tables.
#[derive(Debug)]
pub struct ClusterEngine {
    pub session: ClusterSession,
    pub pre: ClusterPreproc,
    pub swiglu: OneHotQuadSwiGlu,
    pub sigmoid_table: OneHotQuadSwiGlu,
    pub exp_neg_table: OneHotQuadSwiGlu,
    pub softplus_table: OneHotQuadSwiGlu,
    pub relu_table: OneHotQuadSwiGlu,
    pub rsqrt_newton_steps: usize,
}

impl ClusterEngine {
    pub fn new(session: ClusterSession, seed: [u8; 32]) -> Self {
        let n = session.geo.n;
        Self {
            session,
            pre: ClusterPreproc::new(seed, n),
            swiglu: OneHotQuadSwiGlu::k32_pow2(),
            sigmoid_table: OneHotQuadSwiGlu::sigmoid_k32_pow2(),
            exp_neg_table: OneHotQuadSwiGlu::exp_neg_k32_pow2(),
            softplus_table: OneHotQuadSwiGlu::softplus_k32_pow2(),
            relu_table: OneHotQuadSwiGlu::relu_k32_pow2(),
            rsqrt_newton_steps: 1,
        }
    }

    pub fn ctx(&self) -> &PssContext {
        &self.session.ctx
    }

    /// Whether truncation outputs stay at degree `d + l - 1` (degree budget `>= 2 (d + l - 1)`).
    pub fn high_mode(&self) -> bool {
        self.session.geo.deg_budget >= 2 * self.session.geo.deg_high()
    }

    /// Degree of every truncation output: `d + l - 1` in high mode, `d` otherwise.
    pub fn act_deg(&self) -> usize {
        if self.high_mode() {
            self.session.geo.deg_high()
        } else {
            self.session.ctx.d
        }
    }

    fn check_deg(&self, deg: usize, what: &str) -> Result<(), ClusterError> {
        if deg > self.session.geo.deg_budget {
            return Err(ClusterError::Usage(format!(
                "{what}: degree {deg} above the degree budget {}",
                self.session.geo.deg_budget
            )));
        }
        Ok(())
    }

    /// Deal `values[token][channel]` (`token < l`) as one degree-`d` sharing per channel at scale `2^f`.
    pub fn share_tokens(&self, values: &[Vec<f64>], f: u32, rng: &mut FountainRng) -> Vec<Vec<u64>> {
        let ctx = &self.session.ctx;
        let channels = values[0].len();
        (0..channels)
            .map(|c| {
                let slots: Vec<u64> = (0..ctx.l)
                    .map(|s| {
                        let v = values.get(s).map_or(0.0, |row| row[c]);
                        m61_from_i128((v * (1u64 << f) as f64).round() as i128)
                    })
                    .collect();
                ctx.share_d(&slots, rng)
            })
            .collect()
    }

    /// Reduce every sharing in `zs` (degree `<= deg`) to a fresh degree-`d` sharing in ONE round.
    pub fn reduce_batch(&mut self, zs: &[Vec<u64>], deg: usize) -> Result<Vec<Vec<u64>>, ClusterError> {
        if zs.is_empty() {
            return Ok(Vec::new());
        }
        self.check_deg(deg, "reduce_batch")?;
        self.pre.reduce_with(&mut self.session, zs, deg)
    }

    /// Products `a (.) b` of sharings of degree `<= deg_each`, all reduced to degree `d` in ONE round.
    pub fn mul_batch(&mut self, pairs: &[(&[u64], &[u64])], deg_each: usize) -> Result<Vec<Vec<u64>>, ClusterError> {
        let zs: Vec<Vec<u64>> = pairs.iter().map(|(a, b)| hadamard(a, b)).collect();
        self.reduce_batch(&zs, 2 * deg_each)
    }

    /// Inner products `sum_k a_k (.) b_k` of degree-`d` sharings, all reduced in ONE round.
    pub fn dot_batch(&mut self, items: &[(&[Vec<u64>], &[Vec<u64>])]) -> Result<Vec<Vec<u64>>, ClusterError> {
        let n = self.session.ctx.n;
        let d2 = 2 * self.session.ctx.d;
        let zs: Vec<Vec<u64>> = items
            .iter()
            .map(|(xs, ys)| {
                let mut z = vec![0u64; n];
                let len = xs.len().min(ys.len());
                for i in 0..n {
                    let mut off = 0usize;
                    let mut total = 0u64;
                    while off < len {
                        let end = (off + 32).min(len);
                        let mut acc = 0u128;
                        for k in off..end {
                            acc = acc.wrapping_add((xs[k][i] as u128).wrapping_mul(ys[k][i] as u128));
                        }
                        total = m61_add(total, m61_reduce128(acc));
                        off = end;
                    }
                    z[i] = total;
                }
                z
            })
            .collect();
        self.reduce_batch(&zs, d2)
    }

    /// Signed fixed-point truncation `x_j >> f_j` (`|x_j| < 2^59`, degree `<= deg_in`) with per-item shift `f_j`
    /// in ONE opening round (+ 1 reduction round outside high mode).
    pub fn trunc_batch_mixed(
        &mut self,
        items: &[(&[u64], u32)],
        deg_in: usize,
    ) -> Result<Vec<Vec<u64>>, ClusterError> {
        if items.is_empty() {
            return Ok(Vec::new());
        }
        let ctx = self.session.ctx.clone();
        self.check_deg(deg_in, "trunc_batch_mixed")?;
        for &(_, f) in items {
            if f == 0 || f >= 59 {
                return Err(ClusterError::Usage(format!("trunc_batch: shift {f} outside 1..59")));
            }
        }
        let shift_in = 1u64 << 59;
        let mut open_deg = ctx.d;
        let mut corrs = Vec::with_capacity(items.len());
        let mut masked = Vec::with_capacity(items.len());
        for &(x, f) in items {
            let corr = self.pre.take_trunc(&mut self.session, f)?;
            let mut c = add_const(&vadd(x, &corr.r), shift_in);
            if deg_in > ctx.d {
                let (z, zdeg) = self.pre.take_zero(&mut self.session, deg_in)?;
                c = vadd(&c, &z);
                open_deg = zdeg;
            }
            masked.push(c);
            corrs.push(corr);
        }
        let jobs: Vec<OpenJob<'_>> = masked
            .iter()
            .zip(items)
            .map(|(sh, &(_, f))| OpenJob {
                shares: sh,
                deg: open_deg,
                delivery: Delivery::Evals(Derive::TruncCmsb { shift_f: f }),
            })
            .collect();
        let out = self.session.open_round(&jobs)?;
        let highs: Vec<Vec<u64>> = out
            .evals
            .iter()
            .zip(&corrs)
            .zip(items)
            .map(|((ev, corr), &(_, f))| {
                let scale_2bf = 1u64 << (61 - f);
                let offset_out = 1u64 << (59 - f);
                (0..ctx.n)
                    .map(|i| {
                        let wrap = m61_mul(scale_2bf, m61_mul(ev[1][i], corr.r_msb[i]));
                        m61_sub(m61_add(m61_sub(ev[0][i], corr.r_shift[i]), wrap), offset_out)
                    })
                    .collect()
            })
            .collect();
        if self.high_mode() {
            Ok(highs)
        } else {
            self.reduce_batch(&highs, ctx.deg_high())
        }
    }

    /// Signed fixed-point truncation `x >> f` (`|x| < 2^59`) of every sharing in `xs` (degree `<= deg_in`).
    /// Outputs have degree [`Self::act_deg`].
    pub fn trunc_batch(&mut self, xs: &[Vec<u64>], deg_in: usize, f: u32) -> Result<Vec<Vec<u64>>, ClusterError> {
        let items: Vec<(&[u64], u32)> = xs.iter().map(|x| (x.as_slice(), f)).collect();
        self.trunc_batch_mixed(&items, deg_in)
    }

    /// Open `x + mask` (`x` of degree `deg`) as public slots, blinding to the opening degree when `deg > d`.
    fn open_masked_slots(&mut self, xs: &[Vec<u64>], deg: usize) -> Result<Vec<Vec<u64>>, ClusterError> {
        let d = self.session.ctx.d;
        let mut open_deg = d;
        let mut blinded = Vec::with_capacity(xs.len());
        for x in xs {
            if deg > d {
                let (z, zdeg) = self.pre.take_zero(&mut self.session, deg)?;
                blinded.push(vadd(x, &z));
                open_deg = zdeg;
            } else {
                blinded.push(x.clone());
            }
        }
        let jobs: Vec<OpenJob<'_>> = blinded
            .iter()
            .map(|sh| OpenJob {
                shares: sh,
                deg: open_deg,
                delivery: Delivery::Slots,
            })
            .collect();
        Ok(self.session.open_round(&jobs)?.slots)
    }

    /// Batched slot-wise bit decomposition of all sharings `ss` (degree `<= s_deg`, `0 <= s_slot < 2^{n_bits}`).
    ///
    /// - High mode (`deg_budget >= 2 (d + l - 1)`): skips the `gen`/`prop` pre-reduction because
    ///   `deg(prop_raw * gen_raw) = 2 (d + l - 1) <= deg_budget` and `deg((1 - 2c) * r * B) = 2 (d + l - 1)`
    ///   -> **8 rounds** for `60` bits regardless of batch size `ss.len()`.
    /// - Minimal-budget mode (`deg_budget == 2d`): **10 rounds** for `60` bits.
    fn bit_decompose_batch(
        &mut self,
        ss: &[Vec<u64>],
        s_deg: usize,
        n_bits: usize,
    ) -> Result<Vec<Vec<Vec<u64>>>, ClusterError> {
        if ss.is_empty() {
            return Ok(Vec::new());
        }
        let ctx = self.session.ctx.clone();
        let n = ctx.n;
        let m_ch = ss.len();
        let high = self.high_mode();
        let deg_high = ctx.deg_high();

        let all_bits = self.pre.take_bits(&mut self.session, 61 * m_ch)?;
        let mut bits_per_ch: Vec<Vec<Vec<u64>>> = Vec::with_capacity(m_ch);
        let mut masked_s = Vec::with_capacity(m_ch);
        for ch in 0..m_ch {
            let slice = &all_bits[ch * 61..(ch + 1) * 61];
            let r = combine_bits_u61(slice, n);
            masked_s.push(vadd(&ss[ch], &r));
            bits_per_ch.push(slice.to_vec());
        }
        let cs = self.open_masked_slots(&masked_s, s_deg)?;

        let not = |v: &[u64]| -> Vec<u64> { v.iter().map(|&b| 1 - b).collect() };
        let len = n_bits + 1;

        let mut gens: Vec<Vec<Vec<u64>>> = Vec::with_capacity(m_ch);
        let mut props: Vec<Vec<Option<Vec<u64>>>> = Vec::with_capacity(m_ch);
        if high {
            // Skip gen/prop pre-reduction: raw degree is d + l - 1, so span-1 products have degree 2(d+l-1) <= budget.
            for ch in 0..m_ch {
                let c = &cs[ch];
                let cbit = |k: u32| -> Vec<u64> { c.iter().map(|&v| (v >> k) & 1).collect() };
                let mut g = Vec::with_capacity(len);
                let mut p: Vec<Option<Vec<u64>>> = Vec::with_capacity(len);
                g.push(mul_public(&ctx, &bits_per_ch[ch][60], &not(&cbit(60))));
                p.push(None);
                for k in 0..n_bits {
                    let ck = cbit(k as u32);
                    let not_ck = not(&ck);
                    g.push(mul_public(&ctx, &bits_per_ch[ch][k], &not_ck));
                    let two_c_minus_1: Vec<u64> = ck.iter().map(|&b| if b == 1 { 1 } else { M61 - 1 }).collect();
                    p.push(Some(vadd(
                        &mul_public(&ctx, &bits_per_ch[ch][k], &two_c_minus_1),
                        &ctx.encode_public(&not_ck),
                    )));
                }
                gens.push(g);
                props.push(p);
            }
        } else {
            let mut raw: Vec<Vec<u64>> = Vec::with_capacity(m_ch * (2 * n_bits + 1));
            for ch in 0..m_ch {
                let c = &cs[ch];
                let cbit = |k: u32| -> Vec<u64> { c.iter().map(|&v| (v >> k) & 1).collect() };
                raw.push(mul_public(&ctx, &bits_per_ch[ch][60], &not(&cbit(60))));
                for k in 0..n_bits {
                    raw.push(mul_public(&ctx, &bits_per_ch[ch][k], &not(&cbit(k as u32))));
                }
                for k in 0..n_bits {
                    let ck = cbit(k as u32);
                    let two_c_minus_1: Vec<u64> = ck.iter().map(|&b| if b == 1 { 1 } else { M61 - 1 }).collect();
                    raw.push(vadd(
                        &mul_public(&ctx, &bits_per_ch[ch][k], &two_c_minus_1),
                        &ctx.encode_public(&not(&ck)),
                    ));
                }
            }
            let reduced = self.reduce_batch(&raw, deg_high)?;
            let stride = 2 * n_bits + 1;
            for ch in 0..m_ch {
                let base = ch * stride;
                gens.push(reduced[base..base + len].to_vec());
                props.push(
                    std::iter::once(None)
                        .chain(reduced[base + len..base + stride].iter().cloned().map(Some))
                        .collect(),
                );
            }
        }

        // Kogge-Stone parallel borrow prefix across all `m_ch` channels in parallel.
        let mut span = 1usize;
        while span < len {
            let mut targets: Vec<(usize, usize, bool)> = Vec::new();
            let mut zs: Vec<Vec<u64>> = Vec::new();
            for ch in 0..m_ch {
                for i in span..len {
                    if let Some(p_i) = &props[ch][i] {
                        zs.push(hadamard(p_i, &gens[ch][i - span]));
                        targets.push((ch, i, true));
                        if let Some(p_lo) = &props[ch][i - span] {
                            zs.push(hadamard(p_i, p_lo));
                            targets.push((ch, i, false));
                        }
                    }
                }
            }
            let mul_deg = if high {
                if span == 1 {
                    2 * deg_high
                } else {
                    ctx.d + deg_high
                }
            } else {
                2 * ctx.d
            };
            let prods = self.reduce_batch(&zs, mul_deg)?;
            let mut next_gens = gens.clone();
            let mut next_props = props.clone();
            for ch in 0..m_ch {
                for i in span..len {
                    if props[ch][i].is_some() && props[ch][i - span].is_none() {
                        next_props[ch][i] = None;
                    }
                }
            }
            for ((ch, i, is_gen), prod) in targets.into_iter().zip(prods) {
                if is_gen {
                    next_gens[ch][i] = vadd(&gens[ch][i], &prod);
                } else {
                    next_props[ch][i] = Some(prod);
                }
            }
            gens = next_gens;
            props = next_props;
            span <<= 1;
        }

        // Final bit extraction: s_k = c_k + (1 - 2 c_k) (r_k + B_k - 2 r_k B_k).
        // When high_mode is active, deg(B_k) = deg_high so deg((1-2c) r_k B_k) = 2 * deg_high <= deg_budget.
        let final_deg = if high { 2 * deg_high } else { 2 * ctx.d + ctx.l - 1 };
        let fold_public = self.session.geo.deg_budget >= final_deg;
        let mut raw_bits = Vec::with_capacity(m_ch * n_bits);
        let mut later = Vec::new();
        for ch in 0..m_ch {
            let c = &cs[ch];
            let cbit = |k: u32| -> Vec<u64> { c.iter().map(|&v| (v >> k) & 1).collect() };
            for k in 0..n_bits {
                let ck = cbit(k as u32);
                let one_minus_2c: Vec<u64> = ck.iter().map(|&b| if b == 1 { M61 - 1 } else { 1 }).collect();
                let rb = hadamard(&bits_per_ch[ch][k], &gens[ch][k]);
                let lin = vadd(&bits_per_ch[ch][k], &gens[ch][k]);
                if fold_public {
                    let x = vsub(&lin, &vadd(&rb, &rb));
                    raw_bits.push(vadd(&mul_public(&ctx, &x, &one_minus_2c), &ctx.encode_public(&ck)));
                } else {
                    raw_bits.push(rb);
                    later.push((lin, one_minus_2c, ck));
                }
            }
        }
        let flat = if fold_public {
            self.reduce_batch(&raw_bits, final_deg)?
        } else {
            let prods = self.reduce_batch(&raw_bits, 2 * ctx.d)?;
            let raw: Vec<Vec<u64>> = prods
                .iter()
                .zip(later)
                .map(|(p, (lin, one_minus_2c, ck))| {
                    let x = vsub(&lin, &vadd(p, p));
                    vadd(&mul_public(&ctx, &x, &one_minus_2c), &ctx.encode_public(&ck))
                })
                .collect();
            self.reduce_batch(&raw, deg_high)?
        };
        Ok(flat.chunks_exact(n_bits).map(|ch| ch.to_vec()).collect())
    }

    /// Batched slot-wise `extra_scales[ch] / sqrt(ss[ch])` for all sharings `ss` (degree `<= s_deg`,
    /// scale `2^F_S`, `1 <= s < 2^60`), returned at scale `2^F_OUT` and degree [`Self::act_deg`].
    ///
    /// Round count is independent of batch size `ss.len()`:
    /// - High mode: `8 (bit_decompose) + 6 (suffix-OR + adj_and) + 1 (dot_batch with q11) + 1 (c1u) + 3 (fused Newton + pow_scale) = 19 rounds`!
    /// - Minimal-budget mode: `10 + 6 + 1 + 2 + 6 = 25 rounds`!
    pub fn rsqrt_slots_batch(
        &mut self,
        ss: &[Vec<u64>],
        s_deg: usize,
        extra_scales: &[f64],
    ) -> Result<Vec<Vec<u64>>, ClusterError> {
        if ss.is_empty() {
            return Ok(Vec::new());
        }
        if ss.len() != extra_scales.len() {
            return Err(ClusterError::Usage("rsqrt_slots_batch: extra_scales length mismatch".into()));
        }
        let n = self.session.ctx.n;
        let d = self.session.ctx.d;
        let a = self.act_deg();
        let nb = RSQRT_BITS;
        let m_ch = ss.len();

        let bits_all = self.bit_decompose_batch(ss, s_deg, nb)?;

        // Parallel suffix-OR across all channels; piggyback `adj_and[ch][k] = bits[ch][k+1] * bits[ch][k]`
        // into the final Suffix-OR round so `q11` folds into `dot_batch` (saving 1 round).
        let mut prefs = bits_all.clone();
        let mut adj_and_all: Vec<Vec<Vec<u64>>> = Vec::new();
        let mut span = 1usize;
        while span < nb {
            let is_last = (span << 1) >= nb;
            let n_or = nb - span;
            let mut pairs: Vec<(&[u64], &[u64])> =
                Vec::with_capacity(m_ch * (n_or + if is_last { nb - 1 } else { 0 }));
            for ch in 0..m_ch {
                for k in 0..n_or {
                    pairs.push((prefs[ch][k].as_slice(), prefs[ch][k + span].as_slice()));
                }
            }
            if is_last {
                for ch in 0..m_ch {
                    for k in 0..nb - 1 {
                        pairs.push((bits_all[ch][k + 1].as_slice(), bits_all[ch][k].as_slice()));
                    }
                }
            }
            let prods = self.mul_batch(&pairs, d)?;
            let mut pit = prods.into_iter();
            let mut next_prefs = prefs.clone();
            for ch in 0..m_ch {
                for k in 0..n_or {
                    let prod = pit.next().unwrap();
                    next_prefs[ch][k] = vsub(&vadd(&prefs[ch][k], &prefs[ch][k + span]), &prod);
                }
            }
            if is_last {
                adj_and_all = (0..m_ch)
                    .map(|_| (0..nb - 1).map(|_| pit.next().unwrap()).collect())
                    .collect();
            }
            prefs = next_prefs;
            span <<= 1;
        }

        let mut msbs = Vec::with_capacity(m_ch);
        let mut windows_all = Vec::with_capacity(m_ch);
        for ch in 0..m_ch {
            let mut msb = vec![vec![0u64; n]; nb];
            msb[nb - 1] = prefs[ch][nb - 1].clone();
            for k in 0..nb - 1 {
                msb[k] = vsub(&prefs[ch][k], &prefs[ch][k + 1]);
            }
            let mut windows = vec![vec![0u64; n]; nb];
            for k in 0..nb {
                let lim = k.min(F_WORK as usize);
                for i in 0..n {
                    let mut acc = 0u128;
                    for r in 0..=lim {
                        let w_pow = 1u128 << (F_WORK as usize - r);
                        acc = acc.wrapping_add((bits_all[ch][k - r][i] as u128).wrapping_mul(w_pow));
                    }
                    windows[k][i] = m61_reduce128(acc);
                }
            }
            msbs.push(msb);
            windows_all.push(windows);
        }

        // Compute (u_fp, sub1, sub0, q11) for all channels in ONE dot_batch round!
        let mut dot_items: Vec<(&[Vec<u64>], &[Vec<u64>])> = Vec::with_capacity(4 * m_ch);
        for ch in 0..m_ch {
            dot_items.push((&msbs[ch][..], &windows_all[ch][..]));
            dot_items.push((&msbs[ch][1..], &bits_all[ch][..nb - 1]));
            dot_items.push((&msbs[ch][2..], &bits_all[ch][..nb - 2]));
            dot_items.push((&msbs[ch][2..], &adj_and_all[ch][..nb - 2]));
        }
        let dots = self.dot_batch(&dot_items)?;

        let scale_f = (1u64 << F_WORK) as f64;
        let polys: Vec<[u64; 2]> = (0..4)
            .map(|q| {
                let lo = 1.0 + 0.25 * q as f64;
                let poly = fit_cheb_poly(lo, lo + 0.25, 1, |x| 1.0 / x.sqrt());
                [
                    m61_from_i128((poly[0] * scale_f).round() as i128),
                    m61_from_i128((poly[1] * scale_f).round() as i128),
                ]
            })
            .collect();

        let mut u_fps = Vec::with_capacity(m_ch);
        let mut c0s = Vec::with_capacity(m_ch);
        let mut c1u_raw = Vec::with_capacity(m_ch);
        for ch in 0..m_ch {
            let u_fp = &dots[4 * ch];
            let sub1 = &dots[4 * ch + 1];
            let sub0 = &dots[4 * ch + 2];
            let q11 = &dots[4 * ch + 3];
            let q10 = vsub(sub1, q11);
            let q01 = vsub(sub0, q11);
            let q00 = add_const(&vsub(&vsub(q11, sub1), sub0), 1);

            let mut c0 = vec![0u64; n];
            let mut c1 = vec![0u64; n];
            for (q, sel) in [&q00, &q01, &q10, q11].into_iter().enumerate() {
                vadd_assign(&mut c0, &scale(sel, polys[q][0]));
                vadd_assign(&mut c1, &scale(sel, polys[q][1]));
            }
            c1u_raw.push(hadamard(&c1, u_fp));
            c0s.push(c0);
            u_fps.push(u_fp.clone());
        }

        let c1us = self.trunc_batch(&c1u_raw, 2 * d, F_WORK)?;
        let mut ys: Vec<Vec<u64>> = c0s.iter().zip(&c1us).map(|(c0, c1u)| vadd(c0, c1u)).collect();

        // Precompute pow_scale locally (degree d, scale 2^F_OUT) so the final Newton step computes
        // `yp = trunc(y * pow_scale, F_WORK)` in parallel with `uy2 = trunc(u_fp * y2, F_WORK)`!
        let scale_out = (1u64 << F_OUT) as f64;
        let mut pow_scales = Vec::with_capacity(m_ch);
        for ch in 0..m_ch {
            let extra = extra_scales[ch];
            let mut ps = vec![0u64; n];
            for (k, m) in msbs[ch].iter().enumerate() {
                let fac = extra * 2.0f64.powf((F_S as f64 - k as f64) * 0.5);
                vadd_assign(&mut ps, &scale(m, m61_from_i128((fac * scale_out).round() as i128)));
            }
            pow_scales.push(ps);
        }

        let three_f = 3u64 << F_WORK;
        let steps = self.rsqrt_newton_steps.max(1);
        for step in 0..steps {
            let y2_raw: Vec<Vec<u64>> = ys.iter().map(|y| hadamard(y, y)).collect();
            let y2s = self.trunc_batch(&y2_raw, 2 * a, F_WORK)?;
            let is_last = step + 1 == steps;
            if is_last {
                let mut par_raw = Vec::with_capacity(2 * m_ch);
                for ch in 0..m_ch {
                    par_raw.push(hadamard(&u_fps[ch], &y2s[ch]));
                }
                for ch in 0..m_ch {
                    par_raw.push(hadamard(&ys[ch], &pow_scales[ch]));
                }
                let par_out = self.trunc_batch(&par_raw, d + a, F_WORK)?;
                let (uy2s, yps) = par_out.split_at(m_ch);
                let final_raw: Vec<Vec<u64>> = (0..m_ch)
                    .map(|ch| {
                        let corr = sub_from_const(three_f, &uy2s[ch]);
                        hadamard(&yps[ch], &corr)
                    })
                    .collect();
                return self.trunc_batch(&final_raw, 2 * a, F_WORK + 1);
            } else {
                let uy2_raw: Vec<Vec<u64>> = (0..m_ch).map(|ch| hadamard(&u_fps[ch], &y2s[ch])).collect();
                let uy2s = self.trunc_batch(&uy2_raw, d + a, F_WORK)?;
                let next_raw: Vec<Vec<u64>> = (0..m_ch)
                    .map(|ch| {
                        let corr = sub_from_const(three_f, &uy2s[ch]);
                        hadamard(&ys[ch], &corr)
                    })
                    .collect();
                ys = self.trunc_batch(&next_raw, 2 * a, F_WORK + 1)?;
            }
        }
        unreachable!()
    }

    /// Slot-wise `rsqrt(s)` of `[[s]]` (degree `s_deg`, scale `2^F_S`, `1 <= s < 2^60`), returned at scale
    /// `2^F_OUT` and degree [`Self::act_deg`].
    pub fn rsqrt_slots(&mut self, s: &[u64], s_deg: usize) -> Result<Vec<u64>, ClusterError> {
        Ok(self.rsqrt_slots_batch(&[s.to_vec()], s_deg, &[1.0])?.remove(0))
    }

    /// Slot-wise `RMSNorm` of all tokens: `x_c / sqrt(mean_c x_c^2 + eps) * gain_c` for every channel sharing
    /// (degree `x_deg`). Requires `|x| < 64` at scale `2^CLUSTER_F_X`.
    ///
    /// Scales `sumsq` left locally by `F_S - 2 * CLUSTER_F_X = 10` bits and folds `sqrt(dim)` into `rsqrt`'s
    /// `pow_scale` table — **zero pre-truncation round** (`20` rounds high / `27` rounds low)!
    pub fn rmsnorm(&mut self, xs: &[Vec<u64>], x_deg: usize, gain: &[f64], eps: f64) -> Result<Vec<Vec<u64>>, ClusterError> {
        let n = self.session.ctx.n;
        let dim = xs.len();
        if dim == 0 || gain.len() != dim {
            return Err(ClusterError::Usage("rmsnorm: gain length must equal channel count".into()));
        }
        let sumsq = self.sum_squares(xs, n);
        let sumsq_shift = 1u64 << (F_S - 2 * CLUSTER_F_X);
        let eps_fp = ((dim as f64 * eps * (1u64 << F_S) as f64).round() as u64).max(1);
        let s_scaled = add_const(&scale(&sumsq, sumsq_shift), eps_fp);
        let inv = self
            .rsqrt_slots_batch(&[s_scaled], 2 * x_deg, &[(dim as f64).sqrt()])?
            .remove(0);
        let a = self.act_deg();
        let prods: Vec<Vec<u64>> = xs
            .iter()
            .zip(gain)
            .map(|(x, &g)| {
                let g_fp = m61_from_i128((g * (1u64 << CLUSTER_F_W) as f64).round() as i128);
                scale(&hadamard(x, &inv), g_fp)
            })
            .collect();
        self.trunc_batch(&prods, x_deg + a, F_OUT + CLUSTER_F_W)
    }

    fn sum_squares(&self, xs: &[Vec<u64>], n: usize) -> Vec<u64> {
        let mut sumsq = vec![0u64; n];
        for i in 0..n {
            let mut off = 0usize;
            let mut total = 0u64;
            while off < xs.len() {
                let end = (off + 32).min(xs.len());
                let mut acc = 0u128;
                for x in &xs[off..end] {
                    let v = x[i] as u128;
                    acc = acc.wrapping_add(v.wrapping_mul(v));
                }
                total = m61_add(total, m61_reduce128(acc));
                off = end;
            }
            sumsq[i] = total;
        }
        sumsq
    }

    /// Local ternary matmul `diag(scale) * W * xs` (scale `2^{CLUSTER_F_X + CLUSTER_F_W}`, zero rounds).
    fn local_ternary_raw(&self, p: &TernaryProj, xs: &[Vec<u64>]) -> Result<Vec<Vec<u64>>, ClusterError> {
        if p.cols != xs.len() {
            return Err(ClusterError::Usage(format!(
                "projection has {} cols, input {}",
                p.cols,
                xs.len()
            )));
        }
        let n = self.session.ctx.n;
        let mut out = Vec::with_capacity(p.rows);
        for o in 0..p.rows {
            let mut acc = vec![0u64; n];
            let row = &p.w[o * p.cols..(o + 1) * p.cols];
            for (c, &w) in row.iter().enumerate() {
                match w {
                    1 => vadd_assign(&mut acc, &xs[c]),
                    -1 => vsub_assign(&mut acc, &xs[c]),
                    _ => {}
                }
            }
            let s_fp = m61_from_i64((p.scale[o] * (1u64 << CLUSTER_F_W) as f64).round() as i64);
            out.push(scale(&acc, s_fp));
        }
        Ok(out)
    }

    /// Local dense matmul `W * xs` (weights quantized at `2^CLUSTER_F_W`, zero rounds).
    fn local_dense_raw(&self, p: &DenseProj, xs: &[Vec<u64>]) -> Result<Vec<Vec<u64>>, ClusterError> {
        if p.cols != xs.len() {
            return Err(ClusterError::Usage(format!(
                "dense projection has {} cols, input {}",
                p.cols,
                xs.len()
            )));
        }
        let n = self.session.ctx.n;
        let w_scale = (1u64 << CLUSTER_F_W) as f64;
        let mut out = Vec::with_capacity(p.rows);
        for o in 0..p.rows {
            let mut acc = vec![0u64; n];
            let row = &p.w[o * p.cols..(o + 1) * p.cols];
            for (c, &wf) in row.iter().enumerate() {
                let w_fp = m61_from_i128((wf * w_scale).round() as i128);
                vadd_assign(&mut acc, &scale(&xs[c], w_fp));
            }
            out.push(acc);
        }
        Ok(out)
    }

    /// Ternary projections of the same input (degree `x_deg`), local at every holder, then ONE truncation batch
    /// for all output rows of all `projs`. Outputs have degree [`Self::act_deg`].
    pub fn project(
        &mut self,
        projs: &[&TernaryProj],
        xs: &[Vec<u64>],
        x_deg: usize,
    ) -> Result<Vec<Vec<Vec<u64>>>, ClusterError> {
        let mut raw = Vec::new();
        for p in projs {
            raw.extend(self.local_ternary_raw(p, xs)?);
        }
        let mut flat = self.trunc_batch(&raw, x_deg, CLUSTER_F_W)?.into_iter();
        Ok(projs.iter().map(|p| flat.by_ref().take(p.rows).collect()).collect())
    }

    /// Evaluate multiple independent univariate 1-hop activation spline groups in **ONE opening round + ONE
    /// mixed-shift truncation round** (`2` rounds high / `3` rounds low) using 100% multi-dealer one-hot
    /// preprocessing. Each group is `(table, inputs, trunc_shift, optional_post_scales)`.
    #[allow(clippy::type_complexity)]
    pub fn eval_splines_multi(
        &mut self,
        groups: &[(&OneHotQuadSwiGlu, &[Vec<u64>], u32, Option<&[u64]>)],
        deg: usize,
    ) -> Result<Vec<Vec<Vec<u64>>>, ClusterError> {
        let ctx = self.session.ctx.clone();
        let total: usize = groups.iter().map(|g| g.1.len()).sum();
        if total == 0 {
            return Ok(groups.iter().map(|_| Vec::new()).collect());
        }
        let mut all_pres = Vec::with_capacity(groups.len());
        let mut masked = Vec::with_capacity(total);
        for &(sw, xs, _, post) in groups {
            if let Some(ps) = post {
                if ps.len() != xs.len() {
                    return Err(ClusterError::Usage("eval_splines_multi: post_scales length mismatch".into()));
                }
            }
            let pres = self.pre.take_onehot_gate_batch(&mut self.session, sw, xs.len())?;
            for (x, pre) in xs.iter().zip(&pres) {
                masked.push(add_const(&vadd(x, &pre.sh_rg_open), sw.x_min_ticks));
            }
            all_pres.push(pres);
        }
        let opened = self.open_masked_slots(&masked, deg)?;
        let mut highs = Vec::with_capacity(total);
        let mut shifts = Vec::with_capacity(total);
        let mut cursor = 0usize;
        for (&(sw, xs, shift, post), pres) in groups.iter().zip(&all_pres) {
            for (idx, pre) in pres.iter().enumerate() {
                let fg = sw
                    .eval_gate_local(&ctx, &opened[cursor], pre)
                    .map_err(|e| ClusterError::Usage(format!("eval_splines_multi: {e}")))?;
                let sh = if let Some(ps) = post {
                    scale(fg.shares(), ps[idx])
                } else {
                    fg.shares().to_vec()
                };
                highs.push(sh);
                shifts.push(shift);
                cursor += 1;
            }
            let _ = xs;
        }
        let trunc_items: Vec<(&[u64], u32)> = highs.iter().zip(&shifts).map(|(h, &f)| (h.as_slice(), f)).collect();
        let mut flat = self.trunc_batch_mixed(&trunc_items, ctx.deg_high())?.into_iter();
        Ok(groups.iter().map(|g| flat.by_ref().take(g.1.len()).collect()).collect())
    }

    /// `SwiGLU` of every channel (inputs of degree `deg`) with ONE opening round for the whole layer, using
    /// **100% multi-dealer one-hot preprocessing** (zero single dealer):
    /// - when `d + l - 1 + deg <= deg_budget` only `c_g = g + r_g` is opened, `[[SiLU(g)]]_{d+l-1}` is
    ///   multiplied by the secret `[[u]]`, and one truncation follows (`l` slot words down per channel);
    /// - otherwise both `c_g` and `c_u = u + r_u` are opened (`2l` words down per channel) and the one-hot
    ///   evaluation yields `SwiGLU` directly before the truncation.
    ///
    /// Outputs have degree [`Self::act_deg`].
    pub fn swiglu(&mut self, gates: &[Vec<u64>], ups: &[Vec<u64>], deg: usize) -> Result<Vec<Vec<u64>>, ClusterError> {
        let ctx = self.session.ctx.clone();
        if gates.len() != ups.len() {
            return Err(ClusterError::Usage("swiglu: gate / up channel count mismatch".into()));
        }
        let sw = self.swiglu.clone();
        if sw.f_g != CLUSTER_F_X || sw.f_u != CLUSTER_F_X {
            return Err(ClusterError::Usage("swiglu: f_g and f_u must equal CLUSTER_F_X".into()));
        }
        if ctx.deg_high() + deg <= self.session.geo.deg_budget {
            let pres = self.pre.take_onehot_gate_batch(&mut self.session, &sw, gates.len())?;
            let masked: Vec<Vec<u64>> = gates
                .iter()
                .zip(&pres)
                .map(|(g, pre)| add_const(&vadd(g, &pre.sh_rg_open), sw.x_min_ticks))
                .collect();
            let opened = self.open_masked_slots(&masked, deg)?;
            let mut prods = Vec::with_capacity(gates.len());
            for ((cg, pre), u) in opened.iter().zip(&pres).zip(ups) {
                let f_g = sw
                    .eval_gate_local(&ctx, cg, pre)
                    .map_err(|e| ClusterError::Usage(format!("swiglu gate evaluation: {e}")))?;
                prods.push(hadamard(f_g.shares(), u));
            }
            return self.trunc_batch(&prods, ctx.deg_high() + deg, sw.gate_frac_bits() + sw.f_u - CLUSTER_F_X);
        }
        let pres = self.pre.take_onehot_quad_batch(&mut self.session, &sw, gates.len())?;
        let mut masked = Vec::with_capacity(2 * gates.len());
        for ((g, u), pre) in gates.iter().zip(ups).zip(&pres) {
            masked.push(add_const(&vadd(g, &pre.sh_rg_open), sw.x_min_ticks));
            masked.push(vadd(u, &pre.sh_ru_open));
        }
        let opened = self.open_masked_slots(&masked, deg)?;
        let mut highs = Vec::with_capacity(gates.len());
        for (c, pre) in pres.iter().enumerate() {
            let h = sw
                .eval_local(&ctx, &opened[2 * c], &opened[2 * c + 1], pre)
                .map_err(|e| ClusterError::Usage(format!("swiglu local evaluation: {e}")))?;
            highs.push(h.shares().to_vec());
        }
        self.trunc_batch(&highs, ctx.deg_high(), sw.out_frac_bits() - CLUSTER_F_X)
    }

    /// Bonsai FFN sub-layer `x + down(SwiGLU(gate(h), up(h)))`, `h = RMSNorm(x)`, entirely in `(d, N)` packed
    /// Shamir on the cluster with zero single dealer (`24` online rounds high / `34` low).
    pub fn ffn_forward(&mut self, w: &ClusterFfnWeights, xs: &[Vec<u64>], x_deg: usize) -> Result<FfnOutput, ClusterError> {
        let start = self.session.log.clone();
        let mut stages = Vec::new();
        let mut mark = self.session.log.clone();
        let mut stage = |name, this: &Self, mark: &mut ClusterLog| {
            stages.push(stage_cost(name, mark, &this.session.log));
            *mark = this.session.log.clone();
        };
        let a = self.act_deg();
        let h = self.rmsnorm(xs, x_deg, &w.norm_gain, w.eps)?;
        stage("rmsnorm", self, &mut mark);
        let mut gu = self.project(&[&w.gate, &w.up], &h, a)?;
        stage("gate|up", self, &mut mark);
        let up = gu.pop().unwrap();
        let gate = gu.pop().unwrap();
        let act = self.swiglu(&gate, &up, a)?;
        stage("swiglu", self, &mut mark);
        let y = self.project(&[&w.down], &act, a)?.remove(0);
        stage("down", self, &mut mark);
        let channels: Vec<Vec<u64>> = xs.iter().zip(&y).map(|(x, y)| vadd(x, y)).collect();
        let total = stage_cost("ffn", &start, &self.session.log);
        Ok(FfnOutput {
            channels,
            deg: x_deg.max(a),
            stages,
            total,
        })
    }

    /// Bonsai 2.5 Gated-DeltaNet (GDN) mixer sub-layer on the native `(d, N)` cluster (100% multi-dealer,
    /// constant-size recurrent state `S` across `l` parallel token streams).
    ///
    /// Uses a 3-round algebraic fusion of the delta-rule recurrence (`o = alpha * (S^T q) + (k . q) * delta`
    /// computed alongside `S_next = alpha * S + k (x) delta`), fused 4-activation spline stage (`SiLU(qkv) |
    /// sigmoid(b) | -exp(A_log) * softplus(a + dt_bias) | SiLU(z)`), and batched multi-head `rsqrt` (`71` online
    /// rounds high / `101` low).
    pub fn gdn_forward(
        &mut self,
        w: &ClusterGdnWeights,
        xs: &[Vec<u64>],
        x_deg: usize,
        state: &mut ClusterGdnState,
    ) -> Result<GdnOutput, ClusterError> {
        let start = self.session.log.clone();
        let mut stages = Vec::new();
        let mut mark = self.session.log.clone();
        let mut stage = |name, this: &Self, mark: &mut ClusterLog| {
            stages.push(stage_cost(name, mark, &this.session.log));
            *mark = this.session.log.clone();
        };
        let n = self.session.ctx.n;
        let a = self.act_deg();
        let (nk, nv, hd, conv_k) = (w.nk, w.nv, w.hd, w.conv_k);
        let key_dim = w.key_dim();
        let val_dim = w.val_dim();
        let qkv_dim = w.qkv_dim();
        let gqa = nv / nk;

        // 1. Input RMSNorm (20r high / 27r low).
        let h = self.rmsnorm(xs, x_deg, &w.norm_gain, w.eps)?;
        stage("rmsnorm", self, &mut mark);

        // 2. Fused input projections [qkv | z | a + dt_bias | b] (1r high / 2r low).
        let mut raw_in = Vec::with_capacity(qkv_dim + val_dim + 2 * nv);
        raw_in.extend(self.local_ternary_raw(&w.in_proj_qkv, &h)?);
        raw_in.extend(self.local_ternary_raw(&w.in_proj_z, &h)?);
        let a_raw = self.local_dense_raw(&w.in_proj_a, &h)?;
        let bias_scale = (1u64 << (CLUSTER_F_X + CLUSTER_F_W)) as f64;
        for (vh, ar) in a_raw.into_iter().enumerate() {
            let b_fp = m61_from_i128((w.dt_bias[vh] * bias_scale).round() as i128);
            raw_in.push(add_const(&ar, b_fp));
        }
        raw_in.extend(self.local_dense_raw(&w.in_proj_b, &h)?);
        let mut in_tr = self.trunc_batch(&raw_in, a, CLUSTER_F_W)?.into_iter();
        let qkv_pre: Vec<Vec<u64>> = in_tr.by_ref().take(qkv_dim).collect();
        let z: Vec<Vec<u64>> = in_tr.by_ref().take(val_dim).collect();
        let a_plus_bias: Vec<Vec<u64>> = in_tr.by_ref().take(nv).collect();
        let b_in: Vec<Vec<u64>> = in_tr.by_ref().take(nv).collect();
        stage("in_proj", self, &mut mark);

        // 3. Causal depthwise conv1d (1r high / 2r low).
        let past = state.conv_buf.len();
        let cw_scale = (1u64 << CLUSTER_F_W) as f64;
        let mut conv_raw = Vec::with_capacity(qkv_dim);
        for ch in 0..qkv_dim {
            let cur_w = m61_from_i128((w.conv_w[ch * conv_k + (conv_k - 1)] * cw_scale).round() as i128);
            let mut acc = scale(&qkv_pre[ch], cur_w);
            for age in 1..conv_k {
                if age <= past {
                    let tap = conv_k - 1 - age;
                    let tw = m61_from_i128((w.conv_w[ch * conv_k + tap] * cw_scale).round() as i128);
                    vadd_assign(&mut acc, &scale(&state.conv_buf[past - age][ch], tw));
                }
            }
            conv_raw.push(acc);
        }
        if conv_k > 1 {
            state.conv_buf.push(qkv_pre);
            if state.conv_buf.len() > conv_k - 1 {
                state.conv_buf.remove(0);
            }
            state.conv_deg = a;
        }
        let qkv_conv = self.trunc_batch(&conv_raw, a.max(state.conv_deg), CLUSTER_F_W)?;
        stage("conv1d", self, &mut mark);

        // 4. Fused 1-hop activations: SiLU(qkv_conv) | sigmoid(b) | -exp(a_log)*softplus(a+dt_bias) | SiLU(z) (2r / 3r).
        let sw_silu = self.swiglu.clone();
        let sw_sig = self.sigmoid_table.clone();
        let sw_sp = self.softplus_table.clone();
        let neg_exp_a: Vec<u64> = w
            .a_log
            .iter()
            .map(|&al| m61_from_i128((-al.exp() * (1u64 << CLUSTER_F_W) as f64).round() as i128))
            .collect();
        let mut acts = self.eval_splines_multi(
            &[
                (&sw_silu, &qkv_conv, sw_silu.gate_frac_bits() - CLUSTER_F_X, None),
                (&sw_sig, &b_in, sw_sig.gate_frac_bits() - F_GATE, None),
                (
                    &sw_sp,
                    &a_plus_bias,
                    sw_sp.gate_frac_bits() + CLUSTER_F_W - CLUSTER_F_X,
                    Some(&neg_exp_a),
                ),
                (&sw_silu, &z, sw_silu.gate_frac_bits() - CLUSTER_F_X, None),
            ],
            a,
        )?;
        let z_silu = acts.pop().unwrap();
        let neg_g = acts.pop().unwrap();
        let beta = acts.pop().unwrap();
        let qkv_act = acts.pop().unwrap();
        stage("acts1", self, &mut mark);

        // 5. Decay alpha = exp(neg_g) at 2^F_GATE (2r high / 3r low).
        let sw_exp = self.exp_neg_table.clone();
        let alpha = self
            .eval_splines_multi(&[(&sw_exp, &neg_g, sw_exp.gate_frac_bits() - F_GATE, None)], a)?
            .remove(0);
        stage("decay", self, &mut mark);

        // 6. Batched per-head L2-norm for all `nk` query heads (with 1/sqrt(hd)) + `nk` key heads (20r / 27r).
        let q_raw = &qkv_act[..key_dim];
        let k_raw = &qkv_act[key_dim..2 * key_dim];
        let v = &qkv_act[2 * key_dim..];
        let sumsq_shift = 1u64 << (F_S - 2 * CLUSTER_F_X);
        let eps_fp = ((w.eps * (1u64 << F_S) as f64).round() as u64).max(1);
        let mut l2_ss = Vec::with_capacity(2 * nk);
        let mut l2_scales = Vec::with_capacity(2 * nk);
        let inv_sqrt_hd = 1.0 / (hd as f64).sqrt();
        for kh in 0..nk {
            let ss = self.sum_squares(&q_raw[kh * hd..(kh + 1) * hd], n);
            l2_ss.push(add_const(&scale(&ss, sumsq_shift), eps_fp));
            l2_scales.push(inv_sqrt_hd);
        }
        for kh in 0..nk {
            let ss = self.sum_squares(&k_raw[kh * hd..(kh + 1) * hd], n);
            l2_ss.push(add_const(&scale(&ss, sumsq_shift), eps_fp));
            l2_scales.push(1.0);
        }
        let inv_qk = self.rsqrt_slots_batch(&l2_ss, 2 * a, &l2_scales)?;
        let mut qk_prods = Vec::with_capacity(2 * key_dim);
        for kh in 0..nk {
            let iq = &inv_qk[kh];
            for j in 0..hd {
                qk_prods.push(hadamard(&q_raw[kh * hd + j], iq));
            }
        }
        for kh in 0..nk {
            let ik = &inv_qk[nk + kh];
            for j in 0..hd {
                qk_prods.push(hadamard(&k_raw[kh * hd + j], ik));
            }
        }
        // q_raw/k_raw at 2^8, inv_qk at 2^22 -> product at 2^30 -> shift by (30 - F_GATE = 18) -> 2^F_GATE.
        let qk_norm = self.trunc_batch(&qk_prods, 2 * a, CLUSTER_F_X + F_OUT - F_GATE)?;
        let (q_norm, k_norm) = qk_norm.split_at(key_dim);
        stage("l2norm", self, &mut mark);

        // 7. Fused 3-round delta-rule recurrence across all `nv` heads (3r high / 6r low).
        // Round 7a: [S_dec = S*alpha, sk = S^T k, sq = S^T q, beta_v = beta*v, ab = alpha*beta, kq = k.q]
        let s_len = nv * hd * hd;
        let mut r7a_raw = Vec::with_capacity(s_len + 3 * val_dim + nv + nk);
        for vh in 0..nv {
            let al = &alpha[vh];
            for idx in 0..hd * hd {
                r7a_raw.push(hadamard(&state.s[vh * hd * hd + idx], al));
            }
        }
        for vh in 0..nv {
            let kh = vh / gqa;
            for j in 0..hd {
                let mut acc = vec![0u64; n];
                for i in 0..hd {
                    vadd_assign(&mut acc, &hadamard(&state.s[(vh * hd + i) * hd + j], &k_norm[kh * hd + i]));
                }
                r7a_raw.push(acc);
            }
        }
        for vh in 0..nv {
            let kh = vh / gqa;
            for j in 0..hd {
                let mut acc = vec![0u64; n];
                for i in 0..hd {
                    vadd_assign(&mut acc, &hadamard(&state.s[(vh * hd + i) * hd + j], &q_norm[kh * hd + i]));
                }
                r7a_raw.push(acc);
            }
        }
        for vh in 0..nv {
            let bt = &beta[vh];
            for j in 0..hd {
                r7a_raw.push(hadamard(bt, &v[vh * hd + j]));
            }
        }
        for vh in 0..nv {
            r7a_raw.push(hadamard(&alpha[vh], &beta[vh]));
        }
        for kh in 0..nk {
            let mut acc = vec![0u64; n];
            for i in 0..hd {
                vadd_assign(&mut acc, &hadamard(&k_norm[kh * hd + i], &q_norm[kh * hd + i]));
            }
            r7a_raw.push(acc);
        }
        let mut r7a = self.trunc_batch(&r7a_raw, a + a.max(state.s_deg), F_GATE)?.into_iter();
        let s_dec: Vec<Vec<u64>> = r7a.by_ref().take(s_len).collect();
        let sk: Vec<Vec<u64>> = r7a.by_ref().take(val_dim).collect();
        let sq: Vec<Vec<u64>> = r7a.by_ref().take(val_dim).collect();
        let beta_v: Vec<Vec<u64>> = r7a.by_ref().take(val_dim).collect();
        let ab: Vec<Vec<u64>> = r7a.by_ref().take(nv).collect();
        let kq: Vec<Vec<u64>> = r7a.by_ref().take(nk).collect();

        // Round 7b: [ab * sk, alpha * sq] -> delta = beta_v - ab*sk, sq_dec = alpha*sq.
        let mut r7b_raw = Vec::with_capacity(2 * val_dim);
        for vh in 0..nv {
            let abh = &ab[vh];
            for j in 0..hd {
                r7b_raw.push(hadamard(abh, &sk[vh * hd + j]));
            }
        }
        for vh in 0..nv {
            let al = &alpha[vh];
            for j in 0..hd {
                r7b_raw.push(hadamard(al, &sq[vh * hd + j]));
            }
        }
        let r7b = self.trunc_batch(&r7b_raw, 2 * a, F_GATE)?;
        let (ab_sk, sq_dec) = r7b.split_at(val_dim);
        let delta: Vec<Vec<u64>> = beta_v.iter().zip(ab_sk).map(|(bv, u)| vsub(bv, u)).collect();

        // Round 7c: [k (x) delta, kq * delta] -> S_next = S_dec + k(x)delta, o = sq_dec + kq*delta.
        let mut r7c_raw = Vec::with_capacity(s_len + val_dim);
        for vh in 0..nv {
            let kh = vh / gqa;
            for i in 0..hd {
                let ki = &k_norm[kh * hd + i];
                for j in 0..hd {
                    r7c_raw.push(hadamard(ki, &delta[vh * hd + j]));
                }
            }
        }
        for vh in 0..nv {
            let kqh = &kq[vh / gqa];
            for j in 0..hd {
                r7c_raw.push(hadamard(kqh, &delta[vh * hd + j]));
            }
        }
        let r7c = self.trunc_batch(&r7c_raw, 2 * a, F_GATE)?;
        let (k_delta, kq_delta) = r7c.split_at(s_len);
        state.s = s_dec.iter().zip(k_delta).map(|(sd, kd)| vadd(sd, kd)).collect();
        state.s_deg = a;
        let o: Vec<Vec<u64>> = sq_dec.iter().zip(kq_delta).map(|(sqd, kd)| vadd(sqd, kd)).collect();
        stage("delta", self, &mut mark);

        // 8. Batched per-head gated output RMSNorm: RMSNorm(o_h) * out_norm_gain * SiLU(z_h) (21r / 29r).
        let eps_head_fp = ((hd as f64 * w.eps * (1u64 << F_S) as f64).round() as u64).max(1);
        let mut o_ss = Vec::with_capacity(nv);
        for vh in 0..nv {
            let ss = self.sum_squares(&o[vh * hd..(vh + 1) * hd], n);
            o_ss.push(add_const(&scale(&ss, sumsq_shift), eps_head_fp));
        }
        let inv_o = self.rsqrt_slots_batch(&o_ss, 2 * a, &vec![(hd as f64).sqrt(); nv])?;
        let gain_fp: Vec<u64> = w
            .out_norm_gain
            .iter()
            .map(|&g| m61_from_i128((g * (1u64 << CLUSTER_F_W) as f64).round() as i128))
            .collect();
        let mut on_raw = Vec::with_capacity(val_dim);
        for vh in 0..nv {
            let io = &inv_o[vh];
            for j in 0..hd {
                on_raw.push(scale(&hadamard(&o[vh * hd + j], io), gain_fp[j]));
            }
        }
        let o_norm = self.trunc_batch(&on_raw, 2 * a, F_OUT + CLUSTER_F_W)?;
        let gated_raw: Vec<Vec<u64>> = o_norm.iter().zip(&z_silu).map(|(on, zs)| hadamard(on, zs)).collect();
        let gated = self.trunc_batch(&gated_raw, 2 * a, CLUSTER_F_X)?;
        stage("out_norm", self, &mut mark);

        // 9. Ternary out_proj + residual (1r high / 2r low).
        let y = self.project(&[&w.out_proj], &gated, a)?.remove(0);
        stage("out_proj", self, &mut mark);
        let channels: Vec<Vec<u64>> = xs.iter().zip(&y).map(|(x, y)| vadd(x, y)).collect();
        let total = stage_cost("gdn", &start, &self.session.log);
        Ok(GdnOutput {
            channels,
            deg: x_deg.max(a),
            stages,
            total,
        })
    }

    /// Bonsai 2.5 full-GQA attention mixer sub-layer on the native `(d, N)` cluster (100% multi-dealer):
    /// `RMSNorm` -> `[q | gate | k | v]` -> batched per-head `q_norm`/`k_norm` with zero-round folded partial RoPE
    /// -> secret KV cache -> `Q K^T / sqrt(hd)` -> oblivious `ceil(log2 T)` max-tree softmax (`relu` + fused
    /// `[exp_neg | sigmoid(gate)]` + batched `rsqrt` `1/Z`) -> gated `P V` -> `o_proj` + residual.
    pub fn attn_forward(
        &mut self,
        w: &ClusterAttnWeights,
        xs: &[Vec<u64>],
        x_deg: usize,
        pos: usize,
        cache: &mut ClusterKvCache,
    ) -> Result<AttnOutput, ClusterError> {
        let start = self.session.log.clone();
        let mut stages = Vec::new();
        let mut mark = self.session.log.clone();
        let mut stage = |name, this: &Self, mark: &mut ClusterLog| {
            stages.push(stage_cost(name, mark, &this.session.log));
            *mark = this.session.log.clone();
        };
        let n = self.session.ctx.n;
        let a = self.act_deg();
        let (nq, nkv, hd) = (w.nq, w.nkv, w.hd);
        let gqa = nq / nkv;
        let q_dim = nq * hd;
        let kv_dim = nkv * hd;

        // 1. Input RMSNorm (20r high / 27r low).
        let h = self.rmsnorm(xs, x_deg, &w.norm_gain, w.eps)?;
        stage("rmsnorm", self, &mut mark);

        // 2. Fused ternary [q | gate | k | v] projections (1r high / 2r low).
        let mut qgkv = self.project(&[&w.q_proj, &w.gate_proj, &w.k_proj, &w.v_proj], &h, a)?;
        let v = qgkv.pop().unwrap();
        let k_raw = qgkv.pop().unwrap();
        let gate = qgkv.pop().unwrap();
        let q_raw = qgkv.pop().unwrap();
        stage("qkv_proj", self, &mut mark);

        // 3. Batched per-head q_norm + k_norm with zero-round folded partial RoPE (20r high / 27r low).
        let sumsq_shift = 1u64 << (F_S - 2 * CLUSTER_F_X);
        let eps_head_fp = ((hd as f64 * w.eps * (1u64 << F_S) as f64).round() as u64).max(1);
        let mut qk_ss = Vec::with_capacity(nq + nkv);
        for qh in 0..nq {
            let ss = self.sum_squares(&q_raw[qh * hd..(qh + 1) * hd], n);
            qk_ss.push(add_const(&scale(&ss, sumsq_shift), eps_head_fp));
        }
        for kh in 0..nkv {
            let ss = self.sum_squares(&k_raw[kh * hd..(kh + 1) * hd], n);
            qk_ss.push(add_const(&scale(&ss, sumsq_shift), eps_head_fp));
        }
        let inv_qk = self.rsqrt_slots_batch(&qk_ss, 2 * a, &vec![(hd as f64).sqrt(); nq + nkv])?;

        let half = w.rotary_dim / 2;
        let rope_sc: Vec<(f64, f64)> = (0..half)
            .map(|i| {
                let theta = (pos as f64) * w.rope_theta.powf(-((2 * i) as f64) / w.rotary_dim as f64);
                theta.sin_cos()
            })
            .collect();
        let w_scale = (1u64 << CLUSTER_F_W) as f64;
        let fold_norm_rope = |raw: &[Vec<u64>], inv: &[u64], gain: &[f64], out: &mut Vec<Vec<u64>>| {
            let mut head_out = vec![Vec::new(); hd];
            for i in 0..half {
                let (s, c) = rope_sc[i];
                let gi = gain[i];
                let gj = gain[i + half];
                let gc_i = m61_from_i128((gi * c * w_scale).round() as i128);
                let gs_j = m61_from_i128((gj * s * w_scale).round() as i128);
                let gs_i = m61_from_i128((gi * s * w_scale).round() as i128);
                let gc_j = m61_from_i128((gj * c * w_scale).round() as i128);
                let ri = vsub(&scale(&raw[i], gc_i), &scale(&raw[i + half], gs_j));
                let rj = vadd(&scale(&raw[i], gs_i), &scale(&raw[i + half], gc_j));
                head_out[i] = hadamard(&ri, inv);
                head_out[i + half] = hadamard(&rj, inv);
            }
            for j in w.rotary_dim..hd {
                let gj = m61_from_i128((gain[j] * w_scale).round() as i128);
                head_out[j] = scale(&hadamard(&raw[j], inv), gj);
            }
            out.extend(head_out);
        };
        let mut qk_rot_raw = Vec::with_capacity(q_dim + kv_dim);
        for qh in 0..nq {
            fold_norm_rope(&q_raw[qh * hd..(qh + 1) * hd], &inv_qk[qh], &w.q_norm_gain, &mut qk_rot_raw);
        }
        for kh in 0..nkv {
            fold_norm_rope(
                &k_raw[kh * hd..(kh + 1) * hd],
                &inv_qk[nq + kh],
                &w.k_norm_gain,
                &mut qk_rot_raw,
            );
        }
        let mut qk_rot = self.trunc_batch(&qk_rot_raw, 2 * a, F_OUT + CLUSTER_F_W)?;
        let kn = qk_rot.split_off(q_dim);
        let qn = qk_rot;
        cache.k.push(kn);
        cache.v.push(v);
        cache.deg = a;
        let seq_len = cache.seq_len();
        stage("qk_norm", self, &mut mark);

        // 4. Scaled dot-product scores Q K^T / sqrt(hd) against secret KV cache (1r high / 2r low).
        let inv_sqrt_hd_fp = m61_from_i128((w_scale / (hd as f64).sqrt()).round() as i128);
        let mut score_raw = Vec::with_capacity(nq * seq_len);
        for qh in 0..nq {
            let kh = qh / gqa;
            for p in 0..seq_len {
                let mut acc = vec![0u64; n];
                for j in 0..hd {
                    vadd_assign(&mut acc, &hadamard(&qn[qh * hd + j], &cache.k[p][kh * hd + j]));
                }
                score_raw.push(scale(&acc, inv_sqrt_hd_fp));
            }
        }
        let scores = self.trunc_batch(&score_raw, 2 * a, CLUSTER_F_X + CLUSTER_F_W)?;
        stage("scores", self, &mut mark);

        // 5. Oblivious secret-shared softmax: ceil(log2 seq_len) max-tree levels -> fused [exp_neg | sigmoid(gate)]
        //    -> batched rsqrt(Z) -> [E V | 1/Z] -> o_un -> gated.
        let mut cur: Vec<Vec<Vec<u64>>> = (0..nq)
            .map(|qh| scores[qh * seq_len..(qh + 1) * seq_len].to_vec())
            .collect();
        let sw_relu = self.relu_table.clone();
        let mut levels = 0usize;
        while cur[0].len() > 1 {
            let width = cur[0].len();
            let n_pairs = width / 2;
            let mut diffs = Vec::with_capacity(nq * n_pairs);
            for qh in 0..nq {
                for p in 0..n_pairs {
                    diffs.push(vsub(&cur[qh][2 * p], &cur[qh][2 * p + 1]));
                }
            }
            let relus = self
                .eval_splines_multi(&[(&sw_relu, &diffs, sw_relu.gate_frac_bits() - CLUSTER_F_X, None)], a)?
                .remove(0);
            let mut rit = relus.into_iter();
            for qh in 0..nq {
                let mut next = Vec::with_capacity(width.div_ceil(2));
                for p in 0..n_pairs {
                    next.push(vadd(&cur[qh][2 * p + 1], &rit.next().unwrap()));
                }
                if width % 2 == 1 {
                    next.push(cur[qh][width - 1].clone());
                }
                cur[qh] = next;
            }
            levels += 1;
        }
        // Shift s - max_s down by a small margin covering max-tree relu kink error so inputs stay <= 0.
        let shift_margin = ((0.08 * levels as f64) * (1u64 << CLUSTER_F_X) as f64).ceil() as u64;
        let mut shifted = Vec::with_capacity(nq * seq_len);
        for qh in 0..nq {
            let max_h = add_const(&cur[qh][0], shift_margin);
            for p in 0..seq_len {
                shifted.push(vsub(&scores[qh * seq_len + p], &max_h));
            }
        }
        let sw_exp = self.exp_neg_table.clone();
        let sw_sig = self.sigmoid_table.clone();
        let mut exp_sig = self.eval_splines_multi(
            &[
                (&sw_exp, &shifted, sw_exp.gate_frac_bits() - F_GATE, None),
                (&sw_sig, &gate, sw_sig.gate_frac_bits() - F_GATE, None),
            ],
            a,
        )?;
        let sig_gate = exp_sig.pop().unwrap();
        let exps = exp_sig.pop().unwrap();

        // Z[qh] = sum_p exps[qh, p] at 2^F_GATE, shifted left to 2^F_S (0 rounds), batched rsqrt across all nq heads.
        let z_shift = 1u64 << (F_S - F_GATE);
        let mut z_scaled = Vec::with_capacity(nq);
        for qh in 0..nq {
            let mut z = vec![0u64; n];
            for p in 0..seq_len {
                vadd_assign(&mut z, &exps[qh * seq_len + p]);
            }
            z_scaled.push(scale(&z, z_shift));
        }
        let inv_sqrt_z = self.rsqrt_slots_batch(&z_scaled, a, &vec![1.0; nq])?;

        // Parallel [E V (shift F_GATE -> 2^8), inv_z = inv_sqrt_z^2 (shift 2*F_OUT - F_INV = 24 -> 2^F_INV)].
        let mut ev_and_invz = Vec::with_capacity(q_dim + nq);
        for qh in 0..nq {
            let kh = qh / gqa;
            for j in 0..hd {
                let mut acc = vec![0u64; n];
                for p in 0..seq_len {
                    vadd_assign(&mut acc, &hadamard(&exps[qh * seq_len + p], &cache.v[p][kh * hd + j]));
                }
                ev_and_invz.push(acc);
            }
        }
        for qh in 0..nq {
            ev_and_invz.push(hadamard(&inv_sqrt_z[qh], &inv_sqrt_z[qh]));
        }
        let invz_shift = 2 * F_OUT - F_INV;
        let mix_items: Vec<(&[u64], u32)> = ev_and_invz
            .iter()
            .enumerate()
            .map(|(idx, sh)| (sh.as_slice(), if idx < q_dim { F_GATE } else { invz_shift }))
            .collect();
        let mut ev_invz_out = self.trunc_batch_mixed(&mix_items, 2 * a)?;
        let inv_z = ev_invz_out.split_off(q_dim);
        let ev = ev_invz_out;

        let mut o_un_raw = Vec::with_capacity(q_dim);
        for qh in 0..nq {
            let iz = &inv_z[qh];
            for j in 0..hd {
                o_un_raw.push(hadamard(&ev[qh * hd + j], iz));
            }
        }
        let o_un = self.trunc_batch(&o_un_raw, 2 * a, F_INV)?;
        let gated_raw: Vec<Vec<u64>> = o_un.iter().zip(&sig_gate).map(|(o, sg)| hadamard(o, sg)).collect();
        let gated = self.trunc_batch(&gated_raw, 2 * a, F_GATE)?;
        stage("softmax", self, &mut mark);

        // 6. Ternary o_proj + residual (1r high / 2r low).
        let y = self.project(&[&w.o_proj], &gated, a)?.remove(0);
        stage("o_proj", self, &mut mark);
        let channels: Vec<Vec<u64>> = xs.iter().zip(&y).map(|(x, y)| vadd(x, y)).collect();
        let total = stage_cost("attn", &start, &self.session.log);
        Ok(AttnOutput {
            channels,
            deg: x_deg.max(a),
            stages,
            total,
        })
    }

    /// Test / audit helper: open `channels` (degree `deg`, verified, centrally) into `values[token][channel]`.
    pub fn reveal_tokens(&self, channels: &[Vec<u64>], deg: usize, f: u32, tokens: usize) -> Vec<Vec<f64>> {
        let ctx = &self.session.ctx;
        let opened: Vec<Vec<u64>> = channels
            .iter()
            .map(|c| ctx.open_verified(c, deg).expect("verified opening").slots)
            .collect();
        (0..tokens)
            .map(|s| {
                opened
                    .iter()
                    .map(|slots| crate::packed_pss::m61_to_signed(slots[s]) as f64 / (1u64 << f) as f64)
                    .collect()
            })
            .collect()
    }
}

// =========================================================================================================
// Bandwidth models (FFN & full hybrid Bonsai-27B trunk)
// =========================================================================================================

/// Per-holder traffic and rounds of the cluster FFN sub-layer at full model width, extrapolated from a measured
/// [`ClusterEngine::ffn_forward`] run.
#[derive(Clone, Debug, PartialEq)]
pub struct ClusterFfnBandwidth {
    pub hidden: usize,
    pub inter: usize,
    pub l: usize,
    pub hedge: usize,
    pub high_mode: bool,
    pub rounds_per_layer: usize,
    /// Field words per holder per token (all channels of one token, up + down).
    pub words_per_token_per_layer: f64,
    /// The `SwiGLU` share of [`Self::words_per_token_per_layer`].
    pub swiglu_words_per_token_per_layer: f64,
    /// Bytes per holder per token over `layers` layers with bit-packed 61-bit words.
    pub mb_per_token: f64,
    pub layers: usize,
}

impl ClusterFfnBandwidth {
    pub fn extrapolate(
        measured: &FfnOutput,
        measured_hidden: usize,
        measured_l: usize,
        geo: &crate::cluster::ClusterGeometry,
        hidden: usize,
        inter: usize,
        l: usize,
        layers: usize,
    ) -> Self {
        let high_mode = geo.deg_budget >= 2 * geo.deg_high();
        let h = geo.hedge as f64;
        let (trunc_up, trunc_down) = if high_mode { (h, 2.0) } else { (2.0 * h, 3.0) };
        let rms = &measured.stages[0];
        let scalar_up = rms.words_up_per_holder as f64 - measured_hidden as f64 * trunc_up;
        let scalar_down = rms.words_down_per_holder as f64 - measured_hidden as f64 * trunc_down - measured_l as f64
            + l as f64;
        let rms_words = scalar_up + scalar_down + hidden as f64 * (trunc_up + trunc_down);
        let proj_words = (2 * inter + hidden) as f64 * (trunc_up + trunc_down);
        let swiglu_per_channel = if high_mode {
            h + l as f64 + trunc_up + trunc_down
        } else {
            2.0 * h + 2.0 * l as f64 + trunc_up + trunc_down
        };
        let swiglu_words = inter as f64 * swiglu_per_channel;
        let per_layer = rms_words + proj_words + swiglu_words;
        let words_per_token = per_layer / l as f64;
        Self {
            hidden,
            inter,
            l,
            hedge: geo.hedge,
            high_mode,
            rounds_per_layer: measured.total.rounds,
            words_per_token_per_layer: words_per_token,
            swiglu_words_per_token_per_layer: swiglu_words / l as f64,
            mb_per_token: words_per_token * layers as f64 * 61.0 / 8.0 / 1e6,
            layers,
        }
    }
}

/// Full hybrid Bonsai-27B (`48` GDN + `16` GQA + `64` FFN) online round and per-holder traffic model on the native
/// `(d, N)` cluster, parameterized by sequence context `seq_len` and cross-token packing width `l`.
#[derive(Clone, Debug, PartialEq)]
pub struct ClusterModelBandwidth {
    pub l: usize,
    pub seq_len: usize,
    pub high_mode: bool,
    pub gdn_rounds_per_layer: usize,
    pub attn_rounds_per_layer: usize,
    pub ffn_rounds_per_layer: usize,
    pub total_rounds_per_step: usize,
    pub gdn_mb_per_token: f64,
    pub attn_mb_per_token: f64,
    pub ffn_mb_per_token: f64,
    pub total_mb_per_token: f64,
}

impl ClusterModelBandwidth {
    pub fn extrapolate_bonsai(
        cfg: &bonsai_model::config::BonsaiConfig,
        ffn: &FfnOutput,
        measured_hidden: usize,
        measured_l: usize,
        geo: &crate::cluster::ClusterGeometry,
        l: usize,
        seq_len: usize,
    ) -> Self {
        let high_mode = geo.deg_budget >= 2 * geo.deg_high();
        let h = geo.hedge as f64;
        let (trunc_up, trunc_down) = if high_mode { (h, 2.0) } else { (2.0 * h, 3.0) };
        let tw = trunc_up + trunc_down;
        let spline_w = h + l as f64 + tw;
        let rms = &ffn.stages[0];
        let rsqrt_scalar_w = (rms.words_up_per_holder as f64 - measured_hidden as f64 * trunc_up)
            + (rms.words_down_per_holder as f64 - measured_hidden as f64 * trunc_down - measured_l as f64 + l as f64);

        let ffn_bw = ClusterFfnBandwidth::extrapolate(
            ffn,
            measured_hidden,
            measured_l,
            geo,
            cfg.hidden_size,
            cfg.intermediate_size,
            l,
            cfg.num_layers,
        );

        let n_gdn = cfg.num_gdn_layers();
        let n_attn = cfg.num_full_attention_layers();
        let (nk, nv) = (cfg.linear_num_key_heads, cfg.linear_num_value_heads);
        let qkv_dim = cfg.qkv_dim();
        let val_dim = cfg.val_dim();
        let s_elems = cfg.gdn_state_elems();

        let gdn_rounds = if high_mode { 71 } else { 101 };
        let gdn_words_layer = (rsqrt_scalar_w + cfg.hidden_size as f64 * tw) // rmsnorm
            + (qkv_dim + val_dim + 2 * nv) as f64 * tw // in_proj
            + qkv_dim as f64 * tw // conv1d
            + (qkv_dim + val_dim + 2 * nv) as f64 * spline_w // acts1
            + nv as f64 * spline_w // decay
            + (2 * nk) as f64 * rsqrt_scalar_w + (2 * cfg.key_dim()) as f64 * tw // l2norm
            + (2 * s_elems + 6 * val_dim + nv + nk) as f64 * tw // fused 3-step delta rule
            + nv as f64 * rsqrt_scalar_w + (2 * val_dim) as f64 * tw // out_norm_gate
            + cfg.hidden_size as f64 * tw; // out_proj
        let gdn_mb = (gdn_words_layer / l as f64) * n_gdn as f64 * 61.0 / 8.0 / 1e6;

        let (nq, nkv, ahd) = (cfg.num_attention_heads, cfg.num_key_value_heads, cfg.head_dim);
        let q_dim = nq * ahd;
        let kv_dim = nkv * ahd;
        let levels = if seq_len <= 1 { 0 } else { (seq_len - 1).ilog2() as usize + 1 };
        let attn_rounds = if high_mode { 67 + 2 * levels } else { 94 + 3 * levels };
        let attn_words_layer = (rsqrt_scalar_w + cfg.hidden_size as f64 * tw) // rmsnorm
            + (2 * q_dim + 2 * kv_dim) as f64 * tw // qkv_proj
            + (nq + nkv) as f64 * rsqrt_scalar_w + (q_dim + kv_dim) as f64 * tw // qk_norm + rope
            + (nq * seq_len) as f64 * tw // scores
            + (nq * seq_len.saturating_sub(1)) as f64 * spline_w // max-tree relu
            + (nq * seq_len + q_dim) as f64 * spline_w // exp + sigmoid(gate)
            + nq as f64 * rsqrt_scalar_w + (3 * q_dim + nq) as f64 * tw // inv_z + pv + gate
            + cfg.hidden_size as f64 * tw; // o_proj
        let attn_mb = (attn_words_layer / l as f64) * n_attn as f64 * 61.0 / 8.0 / 1e6;

        Self {
            l,
            seq_len,
            high_mode,
            gdn_rounds_per_layer: gdn_rounds,
            attn_rounds_per_layer: attn_rounds,
            ffn_rounds_per_layer: ffn_bw.rounds_per_layer,
            total_rounds_per_step: n_gdn * gdn_rounds + n_attn * attn_rounds + cfg.num_layers * ffn_bw.rounds_per_layer,
            gdn_mb_per_token: gdn_mb,
            attn_mb_per_token: attn_mb,
            ffn_mb_per_token: ffn_bw.mb_per_token,
            total_mb_per_token: gdn_mb + attn_mb + ffn_bw.mb_per_token,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cluster::{ClusterGeometry, KingBehavior, VendorDiversity};

    fn engine_with_e(seed: u8, high: bool, e: usize) -> ClusterEngine {
        let geo = if high {
            ClusterGeometry::with_slack_high(2, 4, e, 3, 2)
        } else {
            ClusterGeometry::with_slack(2, 4, e, 3, 2)
        };
        let vendors = VendorDiversity::round_robin(geo.n, geo.n.div_ceil(2) as u32, 1, 1);
        let s = ClusterSession::new_m61(geo, vendors, [seed; 32]).unwrap();
        ClusterEngine::new(s, [seed.wrapping_add(100); 32])
    }

    // t = 2, l = 4 -> d = 5, d + l - 1 = 8; e = 2; 3 stragglers.
    fn engine(seed: u8, high: bool) -> ClusterEngine {
        engine_with_e(seed, high, 2)
    }

    fn tokens(l: usize, dim: usize, rng: &mut FountainRng) -> Vec<Vec<f64>> {
        (0..l)
            .map(|_| (0..dim).map(|_| 4.0 * rng.next_f64() - 2.0).collect())
            .collect()
    }

    fn max_err(a: &[Vec<f64>], b: &[Vec<f64>]) -> f64 {
        a.iter()
            .flatten()
            .zip(b.iter().flatten())
            .map(|(x, y)| (x - y).abs())
            .fold(0.0, f64::max)
    }

    fn inject_combined_faults(eng: &mut ClusterEngine) {
        for i in [0, 7, 13] {
            eng.session.faults[i].holder = HolderBehavior::Dead;
        }
        eng.session.faults[5].holder = HolderBehavior::Lie { delta: 1 << 33 };
        eng.session.faults[16].holder = HolderBehavior::Equivocate { delta: 17 };
        eng.session.faults[9].holder = HolderBehavior::BadDealer;
        eng.session.faults[2].king = KingBehavior::Forge { delta: 1 << 20 };
        eng.session.faults[6].king = KingBehavior::Withhold;
    }

    #[test]
    fn cluster_bits_are_verified_binary_and_truncation_is_exact() {
        for high in [false, true] {
            let mut eng = engine(1, high);
            eng.session.faults[3].holder = HolderBehavior::BadDealer;
            eng.pre.reserve(&mut eng.session, 128, 64).unwrap();
            assert_eq!(eng.pre.bits_rejected, 0);
            assert!(eng.session.offline_log.rejected_dealers.contains(&3), "malformed dealer rejected");
            let ctx = eng.ctx().clone();
            for b in &eng.pre.bits {
                for v in ctx.open_d(b).unwrap().slots {
                    assert!(v <= 1);
                }
            }
            let mut rng = FountainRng::new(5);
            let vals: Vec<i64> = vec![123_456_789, -987_654_321, 5, -5];
            let a = ctx.share_d(&vals.iter().map(|&v| m61_from_i64(v)).collect::<Vec<_>>(), &mut rng);
            let one = ctx.share_d(&vec![1u64 << 10; ctx.l], &mut rng);
            let before = eng.session.log.rounds;
            let out = eng.trunc_batch(&[hadamard(&a, &one), a.clone()], 2 * ctx.d, 10).unwrap();
            assert_eq!(eng.session.log.rounds - before, if high { 1 } else { 2 });
            let got = ctx.open_verified(&out[0], eng.act_deg()).unwrap().slots;
            for (g, v) in got.iter().zip(&vals) {
                assert!((crate::packed_pss::m61_to_signed(*g) - v).abs() <= 1, "{g} vs {v}");
            }
        }
    }

    #[test]
    fn cluster_onehot_multi_dealer_preproc_matches_distribution_and_rounds() {
        for high in [false, true] {
            let mut eng = engine(11, high);
            eng.pre.reserve(&mut eng.session, 512, 2048).unwrap();
            let sw = OneHotQuadSwiGlu::k32_pow2();
            let ctx = eng.ctx().clone();

            let r_before = eng.session.offline_log.rounds;
            let gates = eng.pre.take_onehot_gate_batch(&mut eng.session, &sw, 2).unwrap();
            let gate_rounds = eng.session.offline_log.rounds - r_before;
            assert_eq!(gate_rounds, 3, "64-bucket multi-dealer gate preproc must take exactly 3 offline rounds");
            for g in &gates {
                let rg = ctx.open_d(&g.sh_rg_open).unwrap().slots;
                let expected_top: Vec<usize> = rg.iter().map(|&v| ((v & (sw.ring_mod - 1)) >> sw.fb) as usize).collect();
                for j in 0..sw.ring_buckets {
                    let s1 = ctx.open_d(&g.sh_one[j]).unwrap().slots;
                    let srg = ctx.open_d(&g.sh_rg[j]).unwrap().slots;
                    let srg2 = ctx.open_d(&g.sh_rg2[j]).unwrap().slots;
                    for slot in 0..ctx.l {
                        if expected_top[slot] == j {
                            assert_eq!(s1[slot], 1);
                            assert_eq!(srg[slot], rg[slot]);
                            assert_eq!(srg2[slot], m61_mul(rg[slot], rg[slot]));
                        } else {
                            assert_eq!(s1[slot], 0);
                            assert_eq!(srg[slot], 0);
                            assert_eq!(srg2[slot], 0);
                        }
                    }
                }
            }

            let r_before = eng.session.offline_log.rounds;
            let quads = eng.pre.take_onehot_quad_batch(&mut eng.session, &sw, 1).unwrap();
            let quad_rounds = eng.session.offline_log.rounds - r_before;
            assert_eq!(quad_rounds, 4, "64-bucket multi-dealer quad preproc must take exactly 4 offline rounds");
            let q = &quads[0];
            let rg = ctx.open_d(&q.sh_rg_open).unwrap().slots;
            let ru = ctx.open_d(&q.sh_ru_open).unwrap().slots;
            let expected_top: Vec<usize> = rg.iter().map(|&v| ((v & (sw.ring_mod - 1)) >> sw.fb) as usize).collect();
            for j in 0..sw.ring_buckets {
                let sru = ctx.open_d(&q.sh_ru[j]).unwrap().slots;
                let srgu = ctx.open_d(&q.sh_rgu[j]).unwrap().slots;
                let srg2u = ctx.open_d(&q.sh_rg2u[j]).unwrap().slots;
                for slot in 0..ctx.l {
                    if expected_top[slot] == j {
                        let g = rg[slot];
                        let u = ru[slot];
                        assert_eq!(sru[slot], u);
                        assert_eq!(srgu[slot], m61_mul(g, u));
                        assert_eq!(srg2u[slot], m61_mul(m61_mul(g, g), u));
                    } else {
                        assert_eq!(sru[slot], 0);
                        assert_eq!(srgu[slot], 0);
                        assert_eq!(srg2u[slot], 0);
                    }
                }
            }
        }
    }

    #[test]
    fn cluster_rsqrt_per_slot_values() {
        for high in [false, true] {
            let mut eng = engine(2, high);
            let ctx = eng.ctx().clone();
            let mut rng = FountainRng::new(6);
            let vals = [1e-3, 0.37, 2.0, 917.0];
            let slots: Vec<u64> = vals.iter().map(|v| ((v * (1u64 << F_S) as f64).round()) as u64).collect();
            let s = ctx.share_d(&slots, &mut rng);
            let before = eng.session.log.rounds;
            let inv = eng.rsqrt_slots(&s, ctx.d).unwrap();
            let rounds = eng.session.log.rounds - before;
            let got = ctx.open_verified(&inv, eng.act_deg()).unwrap().slots;
            for (g, v) in got.iter().zip(vals) {
                let y = *g as f64 / (1u64 << F_OUT) as f64;
                let rel = (y * v.sqrt() - 1.0).abs();
                assert!(rel < 2e-3, "rsqrt({v}) = {y}, rel err {rel}");
            }
            eprintln!("rsqrt rounds (high = {high}): {rounds}");
            assert_eq!(rounds, if high { 19 } else { 25 }, "slot-wise rsqrt rounds = {rounds}");
        }
    }

    fn run_ffn(eng: &mut ClusterEngine, seed: u64) -> (Vec<Vec<f64>>, Vec<Vec<f64>>, FfnOutput) {
        let (hidden, inter) = (8usize, 16usize);
        let mut rng = FountainRng::new(seed);
        let w = ClusterFfnWeights::random(hidden, inter, &mut rng);
        let l = eng.ctx().l;
        let x = tokens(l, hidden, &mut rng);
        let xs = eng.share_tokens(&x, CLUSTER_F_X, &mut rng);
        let d = eng.ctx().d;
        let out = eng.ffn_forward(&w, &xs, d).unwrap();
        let got = eng.reveal_tokens(&out.channels, out.deg, CLUSTER_F_X, l);
        let want: Vec<Vec<f64>> = x.iter().map(|row| w.reference(row)).collect();
        (got, want, out)
    }

    #[test]
    fn cluster_ffn_sublayer_matches_reference_under_combined_faults() {
        for high in [false, true] {
            let mut honest = engine(3, high);
            let (got, want, out) = run_ffn(&mut honest, 77);
            let err = max_err(&got, &want);
            assert!(err < 0.06, "honest FFN max abs error {err} (high = {high})");
            eprintln!("N = {} (deg budget {}), high = {high}", honest.session.geo.n, honest.session.geo.deg_budget);
            for st in &out.stages {
                eprintln!(
                    "  {:8} rounds {:3} openings {:6} up {:7} down {:7}",
                    st.name, st.rounds, st.openings, st.words_up_per_holder, st.words_down_per_holder
                );
            }
            eprintln!("  ffn total rounds {} (offline rounds {})", out.total.rounds, honest.session.offline_log.rounds);
            assert!(honest.session.log.slashes.is_empty());
            assert_eq!(out.total.rounds, if high { 24 } else { 34 });
            let honest_rounds = out.total.rounds;

            let mut eng = engine(3, high);
            inject_combined_faults(&mut eng);
            let (got_f, want_f, out_f) = run_ffn(&mut eng, 77);
            let err_f = max_err(&got_f, &want_f);
            assert!(err_f < 0.06, "faulty FFN max abs error {err_f}");
            let mut all = eng.session.offline_log.slashes.clone();
            all.extend(eng.session.log.slashes.iter().cloned());
            let convicted: std::collections::BTreeSet<usize> = all.iter().map(|r| r.offender()).collect();
            eprintln!(
                "  faulty: online rounds {} (failover online {} / offline {}), convicted {:?}, evicted kings {:?}, rejected dealers {:?}",
                out_f.total.rounds,
                eng.session.log.failover_rounds,
                eng.session.offline_log.failover_rounds,
                convicted,
                eng.session.evicted_kings(),
                eng.session.offline_log.rejected_dealers
            );
            assert_eq!(convicted, [2usize, 5, 16].into_iter().collect(), "exactly the liars and the forger");
            assert!(eng.session.evicted_kings().contains(&6), "silent King evicted");
            assert!(eng.session.offline_log.rejected_dealers.contains(&9));
            for r in &all {
                assert!(matches!(
                    r,
                    crate::cluster::SlashReceipt::HolderOffCodeword { .. }
                        | crate::cluster::SlashReceipt::HolderEquivocation { .. }
                        | crate::cluster::SlashReceipt::KingForgedRoot { .. }
                ));
            }
            assert!(out_f.total.rounds <= honest_rounds + 2, "faults cost at most a couple of failover rounds");

            let cfg = bonsai_model::config::BonsaiConfig::bonsai_27b();
            let bw = ClusterFfnBandwidth::extrapolate(
                &out,
                8,
                honest.ctx().l,
                &honest.session.geo,
                cfg.hidden_size,
                cfg.intermediate_size,
                128,
                cfg.num_layers,
            );
            let full = ClusterModelBandwidth::extrapolate_bonsai(&cfg, &out, 8, honest.ctx().l, &honest.session.geo, 128, 1024);
            eprintln!(
                "  Bonsai-27B FFN: {} rounds/layer, {:.0} words/holder/token/layer ({:.0} SwiGLU), {:.2} MB/holder/token over {} layers",
                bw.rounds_per_layer, bw.words_per_token_per_layer, bw.swiglu_words_per_token_per_layer, bw.mb_per_token, bw.layers
            );
            eprintln!(
                "  Bonsai-27B FULL (l=128, T=1024): {} rounds/step (GDN {}, Attn {}, FFN {}), {:.2} MB/holder/tok (GDN {:.2}, Attn {:.2}, FFN {:.2})",
                full.total_rounds_per_step, full.gdn_rounds_per_layer, full.attn_rounds_per_layer, full.ffn_rounds_per_layer,
                full.total_mb_per_token, full.gdn_mb_per_token, full.attn_mb_per_token, full.ffn_mb_per_token
            );
            let per_ch = bw.swiglu_words_per_token_per_layer / cfg.intermediate_size as f64;
            if high {
                assert!(per_ch > 1.0 && per_ch < 1.1, "{per_ch}");
            } else {
                assert!(per_ch > 2.0 && per_ch < 2.1, "{per_ch}");
            }
        }
    }

    #[test]
    fn cluster_gdn_mixer_matches_reference_under_combined_faults() {
        for high in [false, true] {
            let (hidden, nk, nv, hd, conv_k) = (8usize, 1usize, 2usize, 4usize, 4usize);
            for faulty in [false, true] {
                let mut eng = engine_with_e(21, high, if faulty { 3 } else { 2 });
                if faulty {
                    inject_combined_faults(&mut eng);
                }
                let mut rng = FountainRng::new(101);
                let w = ClusterGdnWeights::random(hidden, nk, nv, hd, conv_k, &mut rng);
                let l = eng.ctx().l;
                let d = eng.ctx().d;

                let mut state = ClusterGdnState::zeros(eng.ctx(), nk, nv, hd, conv_k);
                let mut ref_conv: Vec<Vec<Vec<f64>>> = vec![Vec::new(); l];
                let mut ref_state: Vec<Vec<Vec<f64>>> = vec![vec![vec![0.0; hd * hd]; nv]; l];

                for step in 0..3 {
                    let x = tokens(l, hidden, &mut rng);
                    let xs = eng.share_tokens(&x, CLUSTER_F_X, &mut rng);
                    let out = eng.gdn_forward(&w, &xs, d, &mut state).unwrap();
                    let got = eng.reveal_tokens(&out.channels, out.deg, CLUSTER_F_X, l);
                    let want: Vec<Vec<f64>> = (0..l)
                        .map(|s| w.reference(&x[s], &mut ref_conv[s], &mut ref_state[s]))
                        .collect();
                    let err = max_err(&got, &want);
                    assert!(err < 0.08, "GDN step {step} (high={high}, faulty={faulty}) max abs err {err}");
                    if !faulty {
                        assert_eq!(out.total.rounds, if high { 71 } else { 101 });
                    }
                    if step == 2 && !faulty {
                        eprintln!("GDN (high={high}) total rounds {}:", out.total.rounds);
                        for st in &out.stages {
                            eprintln!("  {:10} rounds {:3} openings {:6}", st.name, st.rounds, st.openings);
                        }
                    }
                }
                if faulty {
                    let mut all = eng.session.offline_log.slashes.clone();
                    all.extend(eng.session.log.slashes.iter().cloned());
                    let convicted: std::collections::BTreeSet<usize> = all.iter().map(|r| r.offender()).collect();
                    assert_eq!(convicted, [2usize, 5, 16].into_iter().collect());
                    assert!(eng.session.evicted_kings().contains(&6));
                    assert!(eng.session.offline_log.rejected_dealers.contains(&9));
                }
            }
        }
    }

    #[test]
    fn cluster_attn_mixer_matches_reference_under_combined_faults() {
        for high in [false, true] {
            let (hidden, nq, nkv, hd, rotary_dim) = (8usize, 2usize, 1usize, 4usize, 2usize);
            for faulty in [false, true] {
                let mut eng = engine_with_e(31, high, if faulty { 3 } else { 2 });
                if faulty {
                    inject_combined_faults(&mut eng);
                }
                let mut rng = FountainRng::new(202);
                let w = ClusterAttnWeights::random(hidden, nq, nkv, hd, rotary_dim, &mut rng);
                let l = eng.ctx().l;
                let d = eng.ctx().d;

                let mut cache = ClusterKvCache::new();
                let mut ref_k: Vec<Vec<Vec<f64>>> = vec![Vec::new(); l];
                let mut ref_v: Vec<Vec<Vec<f64>>> = vec![Vec::new(); l];

                for pos in 0..4 {
                    let x = tokens(l, hidden, &mut rng);
                    let xs = eng.share_tokens(&x, CLUSTER_F_X, &mut rng);
                    let out = eng.attn_forward(&w, &xs, d, pos, &mut cache).unwrap();
                    let got = eng.reveal_tokens(&out.channels, out.deg, CLUSTER_F_X, l);
                    let want: Vec<Vec<f64>> = (0..l)
                        .map(|s| w.reference(&x[s], pos, &mut ref_k[s], &mut ref_v[s]))
                        .collect();
                    let err = max_err(&got, &want);
                    assert!(err < 0.08, "Attn pos {pos} (high={high}, faulty={faulty}) max abs err {err}");
                    let levels = if pos == 0 { 0 } else { (pos as u32).ilog2() as usize + 1 };
                    if !faulty {
                        assert_eq!(out.total.rounds, if high { 67 + 2 * levels } else { 94 + 3 * levels });
                    }
                    if pos == 3 && !faulty {
                        eprintln!("Attn (high={high}, T=4) total rounds {}:", out.total.rounds);
                        for st in &out.stages {
                            eprintln!("  {:10} rounds {:3} openings {:6}", st.name, st.rounds, st.openings);
                        }
                    }
                }
                if faulty {
                    let mut all = eng.session.offline_log.slashes.clone();
                    all.extend(eng.session.log.slashes.iter().cloned());
                    let convicted: std::collections::BTreeSet<usize> = all.iter().map(|r| r.offender()).collect();
                    assert_eq!(convicted, [2usize, 5, 16].into_iter().collect());
                    assert!(eng.session.evicted_kings().contains(&6));
                    assert!(eng.session.offline_log.rejected_dealers.contains(&9));
                }
            }
        }
    }
}
