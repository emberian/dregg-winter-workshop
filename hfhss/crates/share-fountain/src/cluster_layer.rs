// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pure `(d, N)` layer execution on a [`ClusterSession`]: multi-dealer preprocessing, batched barriers and the
//! Bonsai FFN sub-layer.
//!
//! Packing is cross-token: slot `s` of every sharing belongs to token (user x MTP draft) `s`, and each hidden
//! channel is one degree-`d` sharing. Ternary projections are then local at every holder (`0` rounds), and every
//! barrier is slot-wise. All channels of a layer step go through each barrier together, so a barrier's round
//! count does not depend on the width of the layer.
//!
//! Preprocessing has no single dealer:
//! - Double sharings `([[r]]_d, [[r]]_{2d})` come from every live holder, are filtered by `mu`-quotient `SCRAPE`
//!   ([`crate::ceremony::extract_verified_double_sharings`], malformed dealers are rejected, never aborted on) and
//!   mixed by a Cauchy hyper-invertible matrix, so they stay uniform while at most `t` dealers are corrupt.
//! - Random bits use Damgard's square-root method: `[[a^2]]_{2d}`, blinded by the zero-slot sharing
//!   `[[r]]_{2d} - [[r]]_d`, is opened in a hedged King round (degree `2d` with `2e` redundancy, so `e` liars can
//!   neither steer nor stall it), reduced to degree `d`, and every bit sharing passes the in-field check
//!   `b (1 - b) = 0` (opened under a fresh zero-slot blind) before use.
//! - The truncation correlation `(r, r >> f, r_msb)` is assembled linearly from 61 such bits.
//!
//! - Zero-slot blinds above degree `2d` are dealt by every holder as `mu(X) U_i(X)`, checked by `SCRAPE` on
//!   `z_i / mu` (degree `<= deg_budget - l`) and Cauchy-mixed like the double sharings.
//!
//! One part still comes from a dealer: the one-hot `SwiGLU` payloads ([`OneHotQuadSwiGlu::preprocess_block`]).
//!
//! **Degree budget.** With [`crate::cluster::ClusterGeometry::deg_budget`] `>= 2 (d + l - 1)` every truncation
//! output stays at degree `d + l - 1` and feeds the next product directly, so a truncation costs ONE round
//! instead of two, and `SwiGLU` multiplies `[[SiLU(g)]]_{d+l-1}` by the secret `[[u]]` instead of opening
//! `u + r_u`, which halves its download. With the minimal budget `2d` the engine reduces after every truncation
//! and opens both `SwiGLU` inputs.

use crate::barriers::{fit_cheb_poly, silu, OneHotQuadSwiGlu};
use crate::ceremony::{apply_cauchy_vec_m61, build_cauchy_m61, extract_verified_double_sharings};
use crate::cluster::{ClusterError, ClusterLog, ClusterSession, Delivery, Derive, HolderBehavior, OpenJob};
use crate::packed_pss::{
    m61_add, m61_from_i128, m61_from_i64, m61_mul, m61_sub, scrape_dual_check, scrape_rho, FountainRng, PssContext, M61,
};

/// Fixed-point fraction bits of activations on the cluster path (equal to the `SwiGLU` input scale).
pub const CLUSTER_F_X: u32 = 8;
/// Fraction bits of projection and norm-gain scales.
pub const CLUSTER_F_W: u32 = 12;
const F_S: u32 = 26;
const F_OUT: u32 = 22;
const F_WORK: u32 = 22;
const RSQRT_BITS: usize = 60;

fn add_const(x: &[u64], c: u64) -> Vec<u64> {
    x.iter().map(|&v| m61_add(v, c)).collect()
}

fn scale(x: &[u64], c: u64) -> Vec<u64> {
    x.iter().map(|&v| m61_mul(v, c)).collect()
}

fn hadamard(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| m61_mul(x, y)).collect()
}

fn vadd(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| m61_add(x, y)).collect()
}

fn vsub(a: &[u64], b: &[u64]) -> Vec<u64> {
    a.iter().zip(b).map(|(&x, &y)| m61_sub(x, y)).collect()
}

/// `public_slots (.) x`: multiply a sharing by the public degree-`(l - 1)` polynomial through `public_slots`
/// (degree grows by `l - 1`).
fn mul_public(ctx: &PssContext, x: &[u64], public_slots: &[u64]) -> Vec<u64> {
    hadamard(x, &ctx.encode_public(public_slots))
}

// =========================================================================================================
// Multi-dealer preprocessing
// =========================================================================================================

/// Truncation correlation `([[r]]_d, [[r >> f]]_d, [[r_60]]_d)` built from 61 verified random bits.
struct TruncCorr {
    r: Vec<u64>,
    r_shift: Vec<u64>,
    r_msb: Vec<u64>,
}

/// Preprocessing pools filled by every live holder (see the module docs).
pub struct ClusterPreproc {
    dealer_rngs: Vec<FountainRng>,
    doubles: Vec<(Vec<u64>, Vec<u64>)>,
    bits: Vec<Vec<u64>>,
    /// Zero-slot sharings of degree `deg_budget` (only used when `deg_budget > 2d`).
    zero_masks: Vec<Vec<u64>>,
    swiglu_rng: FountainRng,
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
            swiglu_rng: FountainRng::from_seed_with_domain(&seed, b"DRG-SF-CLUSTER-onehot", 0),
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
    fn deal_doubles(&mut self, s: &mut ClusterSession, want: usize) {
        if self.doubles.len() >= want {
            return;
        }
        let ctx = s.ctx.clone();
        let dealers: Vec<usize> = (0..ctx.n)
            .filter(|i| !s.convicted().contains(i) && s.faults[*i].holder != HolderBehavior::Dead)
            .collect();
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
            self.doubles.extend(out.shares_d.into_iter().zip(out.shares_2d));
            batches += 1;
        }
        self.extraction_batches += batches;
        s.log.rounds += 2;
        s.log.words_down_per_holder += 2 * dealers.len() * batches;
        s.log.words_up_per_holder += 2 * ctx.n * batches;
    }

    fn take_double(&mut self, s: &mut ClusterSession) -> (Vec<u64>, Vec<u64>) {
        if self.doubles.is_empty() {
            s.offline(|s| self.deal_doubles(s, 4096));
        }
        self.doubles.pop().unwrap()
    }

    /// Every live holder deals a zero-slot sharing `mu(X) U_i(X)` of degree `deg_budget`; `SCRAPE` on
    /// `z_i(alpha) / mu(alpha)` (degree `<= deg_budget - l`) rejects malformed dealers; Cauchy extraction keeps
    /// `m - t` uniform outputs per batch. 1 dealing round + 1 challenge round.
    fn deal_zero_masks(&mut self, s: &mut ClusterSession, want: usize) {
        if self.zero_masks.len() >= want {
            return;
        }
        let ctx = s.ctx.clone();
        let deg = s.geo.deg_budget;
        let dealers: Vec<usize> = (0..ctx.n)
            .filter(|i| !s.convicted().contains(i) && s.faults[*i].holder != HolderBehavior::Dead)
            .collect();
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
            assert!(m > ctx.t, "need more than t = {} valid zero-mask dealers (got {m})", ctx.t);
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
    }

    /// Fresh uniform zero-slot blind of degree `>= deg` and its degree: `[[r]]_{2d} - [[r]]_d` when
    /// `deg <= 2d`, otherwise a dealt degree-`deg_budget` mask.
    fn take_zero(&mut self, s: &mut ClusterSession, deg: usize) -> (Vec<u64>, usize) {
        let d2 = 2 * s.ctx.d;
        if deg <= d2 {
            let (rd, r2d) = self.take_double(s);
            return (vsub(&r2d, &rd), d2);
        }
        if self.zero_masks.is_empty() {
            s.offline(|s| self.deal_zero_masks(s, 4096));
        }
        (self.zero_masks.pop().unwrap(), s.geo.deg_budget)
    }

    /// Damgard random bits, `count` sharings of `l` bits each, in 3 batched rounds.
    fn make_bits(&mut self, s: &mut ClusterSession, count: usize) -> Result<(), ClusterError> {
        self.deal_doubles(s, 3 * count);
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
                let z = {
                    let (rd, r2d) = self.doubles.pop().unwrap();
                    vsub(&r2d, &rd)
                };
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
            if self.bits.len() < bits {
                self.make_bits(s, bits - self.bits.len())?;
            }
            self.deal_doubles(s, doubles);
            if s.geo.deg_budget > 2 * s.ctx.d {
                self.deal_zero_masks(s, doubles / 4);
            }
            Ok(())
        })
    }

    fn take_bits(&mut self, s: &mut ClusterSession, count: usize) -> Result<Vec<Vec<u64>>, ClusterError> {
        if self.bits.len() < count {
            let want = (count - self.bits.len()).max(1024);
            s.offline(|s| self.make_bits(s, want))?;
        }
        let at = self.bits.len() - count;
        Ok(self.bits.split_off(at))
    }

    fn take_trunc(&mut self, s: &mut ClusterSession, f: u32) -> Result<TruncCorr, ClusterError> {
        let bits = self.take_bits(s, 61)?;
        let n = s.ctx.n;
        let mut r = vec![0u64; n];
        let mut r_shift = vec![0u64; n];
        for (k, b) in bits.iter().enumerate() {
            let w = 1u64 << k;
            for i in 0..n {
                r[i] = m61_add(r[i], m61_mul(b[i], w));
            }
            if k as u32 >= f {
                let ws = 1u64 << (k as u32 - f);
                for i in 0..n {
                    r_shift[i] = m61_add(r_shift[i], m61_mul(b[i], ws));
                }
            }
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
        let ctx = s.ctx.clone();
        let mut open_deg = 2 * ctx.d;
        let mut pairs = Vec::with_capacity(zs.len());
        let mut masked = Vec::with_capacity(zs.len());
        for z in zs {
            let (rd, r2d) = self.take_double(s);
            let mut m = vadd(z, &r2d);
            if deg > 2 * ctx.d {
                let (zm, zdeg) = self.take_zero(s, deg);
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
}

// =========================================================================================================
// Engine: batched barriers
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

/// A cluster session plus its preprocessing pools.
#[derive(Debug)]
pub struct ClusterEngine {
    pub session: ClusterSession,
    pub pre: ClusterPreproc,
    pub swiglu: OneHotQuadSwiGlu,
    pub rsqrt_newton_steps: usize,
}

impl ClusterEngine {
    pub fn new(session: ClusterSession, seed: [u8; 32]) -> Self {
        let n = session.geo.n;
        Self {
            session,
            pre: ClusterPreproc::new(seed, n),
            swiglu: OneHotQuadSwiGlu::k32_default(),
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
                for (x, y) in xs.iter().zip(ys.iter()) {
                    for i in 0..n {
                        z[i] = m61_add(z[i], m61_mul(x[i], y[i]));
                    }
                }
                z
            })
            .collect();
        self.reduce_batch(&zs, d2)
    }

    /// Signed fixed-point truncation `x >> f` (`|x| < 2^59`) of every sharing in `xs` (degree `<= deg_in`).
    /// One opening of `c = x + 2^59 + r` (blinded to the opening degree when `deg_in > d`; the King ships each
    /// holder its `(C >> f, 1 - C_msb)` evaluations) gives a degree-`(d + l - 1)` result. In high mode that is
    /// the output (1 round); otherwise one DIK round brings it to degree `d`. Outputs have degree
    /// [`Self::act_deg`].
    pub fn trunc_batch(&mut self, xs: &[Vec<u64>], deg_in: usize, f: u32) -> Result<Vec<Vec<u64>>, ClusterError> {
        if xs.is_empty() {
            return Ok(Vec::new());
        }
        let ctx = self.session.ctx.clone();
        self.check_deg(deg_in, "trunc_batch")?;
        if f == 0 || f >= 59 {
            return Err(ClusterError::Usage(format!("trunc_batch: shift {f} outside 1..59")));
        }
        let shift_in = 1u64 << 59;
        let mut open_deg = ctx.d;
        let mut corrs = Vec::with_capacity(xs.len());
        let mut masked = Vec::with_capacity(xs.len());
        for x in xs {
            let corr = self.pre.take_trunc(&mut self.session, f)?;
            let mut c = add_const(&vadd(x, &corr.r), shift_in);
            if deg_in > ctx.d {
                let (z, zdeg) = self.pre.take_zero(&mut self.session, deg_in);
                c = vadd(&c, &z);
                open_deg = zdeg;
            }
            masked.push(c);
            corrs.push(corr);
        }
        let jobs: Vec<OpenJob<'_>> = masked
            .iter()
            .map(|sh| OpenJob {
                shares: sh,
                deg: open_deg,
                delivery: Delivery::Evals(Derive::TruncCmsb { shift_f: f }),
            })
            .collect();
        let out = self.session.open_round(&jobs)?;
        let scale_2bf = 1u64 << (61 - f);
        let offset_out = 1u64 << (59 - f);
        let highs: Vec<Vec<u64>> = out
            .evals
            .iter()
            .zip(&corrs)
            .map(|(ev, corr)| {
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

    /// Open `x + mask` (`x` of degree `deg`) as public slots, blinding to the opening degree when `deg > d`.
    fn open_masked_slots(&mut self, xs: &[Vec<u64>], deg: usize) -> Result<Vec<Vec<u64>>, ClusterError> {
        let d = self.session.ctx.d;
        let mut open_deg = d;
        let mut blinded = Vec::with_capacity(xs.len());
        for x in xs {
            if deg > d {
                let (z, zdeg) = self.pre.take_zero(&mut self.session, deg);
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

    /// Slot-wise bit decomposition of `[[s]]` (degree `s_deg`, `0 <= s_slot < 2^{n_bits}`): ONE opening of
    /// uniform `c = s + r`, one reduction of the per-slot generate / propagate signals (public per-slot `c` bits
    /// times `[[r_k]]`), a Kogge-Stone borrow prefix (one round per level) and one round to form the bits.
    /// Returns degree-`d` bit sharings.
    fn bit_decompose(&mut self, s: &[u64], s_deg: usize, n_bits: usize) -> Result<Vec<Vec<u64>>, ClusterError> {
        let ctx = self.session.ctx.clone();
        let n = ctx.n;
        let bits = self.pre.take_bits(&mut self.session, 61)?;
        let mut r = vec![0u64; n];
        for (k, b) in bits.iter().enumerate() {
            let w = 1u64 << k;
            for i in 0..n {
                r[i] = m61_add(r[i], m61_mul(b[i], w));
            }
        }
        let c = self.open_masked_slots(&[vadd(s, &r)], s_deg)?.remove(0);
        let cbit = |k: u32| -> Vec<u64> { c.iter().map(|&v| (v >> k) & 1).collect() };
        let not = |v: &[u64]| -> Vec<u64> { v.iter().map(|&b| 1 - b).collect() };

        // gen[0] = (1 - c_60) r_60 (Mersenne wrap borrow-in); gen[k+1] = (1 - c_k) r_k;
        // prop[k+1] = (1 - c_k) + (2 c_k - 1) r_k. All at degree d + l - 1, reduced together.
        let mut raw: Vec<Vec<u64>> = Vec::with_capacity(2 * n_bits + 1);
        raw.push(mul_public(&ctx, &bits[60], &not(&cbit(60))));
        for k in 0..n_bits {
            raw.push(mul_public(&ctx, &bits[k], &not(&cbit(k as u32))));
        }
        for k in 0..n_bits {
            let ck = cbit(k as u32);
            let two_c_minus_1: Vec<u64> = ck.iter().map(|&b| if b == 1 { 1 } else { M61 - 1 }).collect();
            raw.push(vadd(&mul_public(&ctx, &bits[k], &two_c_minus_1), &ctx.encode_public(&not(&ck))));
        }
        let reduced = self.reduce_batch(&raw, ctx.deg_high())?;
        let mut gen: Vec<Vec<u64>> = reduced[..=n_bits].to_vec();
        let mut prop: Vec<Option<Vec<u64>>> = std::iter::once(None)
            .chain(reduced[n_bits + 1..].iter().cloned().map(Some))
            .collect();

        let len = n_bits + 1;
        let mut span = 1usize;
        while span < len {
            let mut targets: Vec<(usize, bool)> = Vec::new();
            let mut zs: Vec<Vec<u64>> = Vec::new();
            for i in span..len {
                if let Some(p_i) = &prop[i] {
                    zs.push(hadamard(p_i, &gen[i - span]));
                    targets.push((i, true));
                    if let Some(p_lo) = &prop[i - span] {
                        zs.push(hadamard(p_i, p_lo));
                        targets.push((i, false));
                    }
                }
            }
            let prods = self.reduce_batch(&zs, 2 * ctx.d)?;
            let mut next_gen = gen.clone();
            let mut next_prop = prop.clone();
            for i in span..len {
                if prop[i].is_some() && prop[i - span].is_none() {
                    next_prop[i] = None;
                }
            }
            for ((i, is_gen), prod) in targets.into_iter().zip(prods) {
                if is_gen {
                    next_gen[i] = vadd(&gen[i], &prod);
                } else {
                    next_prop[i] = Some(prod);
                }
            }
            gen = next_gen;
            prop = next_prop;
            span <<= 1;
        }

        // s_k = c_k XOR (r_k XOR B_k) = c_k + (1 - 2 c_k) (r_k + B_k - 2 r_k B_k). The public per-slot factor is
        // applied before the reduction (degree 2d + l - 1) when the budget allows, saving a round.
        let fold_public = self.session.geo.deg_budget >= 2 * ctx.d + ctx.l - 1;
        let mut raw_bits = Vec::with_capacity(n_bits);
        let mut later = Vec::new();
        for k in 0..n_bits {
            let ck = cbit(k as u32);
            let one_minus_2c: Vec<u64> = ck.iter().map(|&b| if b == 1 { M61 - 1 } else { 1 }).collect();
            let rb = hadamard(&bits[k], &gen[k]);
            let lin = vadd(&bits[k], &gen[k]);
            if fold_public {
                let x = vsub(&lin, &vadd(&rb, &rb));
                raw_bits.push(vadd(&mul_public(&ctx, &x, &one_minus_2c), &ctx.encode_public(&ck)));
            } else {
                raw_bits.push(rb);
                later.push((lin, one_minus_2c, ck));
            }
        }
        if fold_public {
            return self.reduce_batch(&raw_bits, 2 * ctx.d + ctx.l - 1);
        }
        let prods = self.reduce_batch(&raw_bits, 2 * ctx.d)?;
        let raw: Vec<Vec<u64>> = prods
            .iter()
            .zip(later)
            .map(|(p, (lin, one_minus_2c, ck))| {
                let x = vsub(&lin, &vadd(p, p));
                vadd(&mul_public(&ctx, &x, &one_minus_2c), &ctx.encode_public(&ck))
            })
            .collect();
        self.reduce_batch(&raw, ctx.deg_high())
    }

    /// Slot-wise `rsqrt(s)` of `[[s]]` (degree `s_deg`, scale `2^F_S`, `1 <= s < 2^60`), returned at scale
    /// `2^F_OUT` and degree [`Self::act_deg`].
    pub fn rsqrt_slots(&mut self, s: &[u64], s_deg: usize) -> Result<Vec<u64>, ClusterError> {
        let n = self.session.ctx.n;
        let d = self.session.ctx.d;
        let a = self.act_deg();
        let nb = RSQRT_BITS;
        let bits = self.bit_decompose(s, s_deg, nb)?;

        // Parallel suffix-OR -> MSB one-hot.
        let mut pref = bits.clone();
        let mut span = 1usize;
        while span < nb {
            let pairs: Vec<(&[u64], &[u64])> =
                (0..nb - span).map(|k| (pref[k].as_slice(), pref[k + span].as_slice())).collect();
            let prods = self.mul_batch(&pairs, d)?;
            let mut next = pref.clone();
            for (k, prod) in prods.iter().enumerate() {
                next[k] = vsub(&vadd(&pref[k], &pref[k + span]), prod);
            }
            pref = next;
            span <<= 1;
        }
        let mut msb = vec![vec![0u64; n]; nb];
        msb[nb - 1] = pref[nb - 1].clone();
        for k in 0..nb - 1 {
            msb[k] = vsub(&pref[k], &pref[k + 1]);
        }

        // Mantissa u in [2^22, 2^23) and the 4 sub-bucket selectors in ONE round.
        let mut windows = vec![vec![0u64; n]; nb];
        for k in 0..nb {
            for r in 0..=k.min(F_WORK as usize) {
                let w_pow = 1u64 << (F_WORK as usize - r);
                windows[k] = vadd(&windows[k], &scale(&bits[k - r], w_pow));
            }
        }
        let dots = self.dot_batch(&[
            (&msb[..], &windows[..]),
            (&msb[1..], &bits[..nb - 1]),
            (&msb[2..], &bits[..nb - 2]),
        ])?;
        let (u_fp, sub1, sub0) = (&dots[0], &dots[1], &dots[2]);
        let q11 = self.mul_batch(&[(sub1, sub0)], d)?.remove(0);
        let q10 = vsub(sub1, &q11);
        let q01 = vsub(sub0, &q11);
        let q00 = add_const(&vsub(&vsub(&q11, sub1), sub0), 1);

        let scale_f = (1u64 << F_WORK) as f64;
        let mut c0 = vec![0u64; n];
        let mut c1 = vec![0u64; n];
        for (q, sel) in [&q00, &q01, &q10, &q11].into_iter().enumerate() {
            let lo = 1.0 + 0.25 * q as f64;
            let poly = fit_cheb_poly(lo, lo + 0.25, 1, |x| 1.0 / x.sqrt());
            c0 = vadd(&c0, &scale(sel, m61_from_i128((poly[0] * scale_f).round() as i128)));
            c1 = vadd(&c1, &scale(sel, m61_from_i128((poly[1] * scale_f).round() as i128)));
        }
        // y has degree a = act_deg from here on; every product below has degree <= 2a <= deg_budget.
        let c1u = self.trunc_batch(&[hadamard(&c1, u_fp)], 2 * d, F_WORK)?.remove(0);
        let mut y = vadd(&c0, &c1u);
        let three_f = 3u64 << F_WORK;
        for _ in 0..self.rsqrt_newton_steps.max(1) {
            let y2 = self.trunc_batch(&[hadamard(&y, &y)], 2 * a, F_WORK)?.remove(0);
            let uy2 = self.trunc_batch(&[hadamard(u_fp, &y2)], d + a, F_WORK)?.remove(0);
            let corr: Vec<u64> = uy2.iter().map(|&v| m61_sub(three_f, v)).collect();
            y = self.trunc_batch(&[hadamard(&y, &corr)], 2 * a, F_WORK + 1)?.remove(0);
        }
        let scale_out = (1u64 << F_OUT) as f64;
        let mut pow_scale = vec![0u64; n];
        for (k, m) in msb.iter().enumerate() {
            let fac = 2.0f64.powf((F_S as f64 - k as f64) * 0.5);
            pow_scale = vadd(&pow_scale, &scale(m, m61_from_i128((fac * scale_out).round() as i128)));
        }
        Ok(self.trunc_batch(&[hadamard(&y, &pow_scale)], a + d, F_WORK)?.remove(0))
    }

    /// Slot-wise `RMSNorm` of all tokens: `x_c / sqrt(mean_c x_c^2 + eps) * gain_c` for every channel sharing
    /// (degree `x_deg`). Requires `|x| < 64` at scale `2^CLUSTER_F_X`. Outputs have degree [`Self::act_deg`].
    pub fn rmsnorm(&mut self, xs: &[Vec<u64>], x_deg: usize, gain: &[f64], eps: f64) -> Result<Vec<Vec<u64>>, ClusterError> {
        let n = self.session.ctx.n;
        let dim = xs.len();
        if dim == 0 || gain.len() != dim {
            return Err(ClusterError::Usage("rmsnorm: gain length must equal channel count".into()));
        }
        let mul_frac = 16 + (dim as f64).log2().ceil() as u32;
        let inv_d = ((1u64 << mul_frac) as f64 / dim as f64).round() as u64;
        let mut sumsq = vec![0u64; n];
        for x in xs {
            sumsq = vadd(&sumsq, &hadamard(x, x));
        }
        let shift = 2 * CLUSTER_F_X + mul_frac - F_S;
        let s = self.trunc_batch(&[scale(&sumsq, inv_d)], 2 * x_deg, shift)?.remove(0);
        let eps_fp = ((eps * (1u64 << F_S) as f64).round() as u64).max(1);
        let a = self.act_deg();
        let inv = self.rsqrt_slots(&add_const(&s, eps_fp), a)?;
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

    /// Ternary projections of the same input (degree `x_deg`), local at every holder, then ONE truncation batch
    /// for all output rows of all `projs`. Outputs have degree [`Self::act_deg`].
    pub fn project(
        &mut self,
        projs: &[&TernaryProj],
        xs: &[Vec<u64>],
        x_deg: usize,
    ) -> Result<Vec<Vec<Vec<u64>>>, ClusterError> {
        let n = self.session.ctx.n;
        let mut raw = Vec::new();
        for p in projs {
            if p.cols != xs.len() {
                return Err(ClusterError::Usage(format!("projection has {} cols, input {}", p.cols, xs.len())));
            }
            for o in 0..p.rows {
                let mut acc = vec![0u64; n];
                for (c, x) in xs.iter().enumerate() {
                    match p.w[o * p.cols + c] {
                        1 => acc = vadd(&acc, x),
                        -1 => acc = vsub(&acc, x),
                        _ => {}
                    }
                }
                let s_fp = m61_from_i64((p.scale[o] * (1u64 << CLUSTER_F_W) as f64).round() as i64);
                raw.push(scale(&acc, s_fp));
            }
        }
        let mut flat = self.trunc_batch(&raw, x_deg, CLUSTER_F_W)?.into_iter();
        Ok(projs.iter().map(|p| flat.by_ref().take(p.rows).collect()).collect())
    }

    /// `SwiGLU` of every channel (inputs of degree `deg`) with ONE opening round for the whole layer:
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
            let pres: Vec<_> = gates
                .iter()
                .map(|_| sw.preprocess_gate_block(&ctx, &mut self.pre.swiglu_rng))
                .collect();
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
        let pres: Vec<_> = gates.iter().map(|_| sw.preprocess_block(&ctx, &mut self.pre.swiglu_rng)).collect();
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
    /// Shamir on the cluster, for input channels of degree `x_deg`. Every channel of every barrier shares its
    /// rounds.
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
// Bandwidth model
// =========================================================================================================

/// Per-holder traffic and rounds of the cluster FFN sub-layer at full model width, extrapolated from a measured
/// [`ClusterEngine::ffn_forward`] run. Rounds do not depend on the width. Words are affine in the channel
/// counts: the per-channel terms follow from the engine's openings (one word up per sharing per hedge King;
/// `l` words down for public slots, 2 for a truncation, 1 for a reduction), and the width-independent `rsqrt`
/// part is taken from the measurement (its one public-slot opening rescaled to `l`).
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
        // One truncated sharing: opening (+ reduction outside high mode).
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cluster::{ClusterGeometry, KingBehavior, VendorDiversity};

    // t = 2, l = 4 -> d = 5, d + l - 1 = 8; e = 2; 3 stragglers.
    fn engine(seed: u8, high: bool) -> ClusterEngine {
        let geo = if high {
            ClusterGeometry::with_slack_high(2, 4, 2, 3, 2)
        } else {
            ClusterGeometry::with_slack(2, 4, 2, 3, 2)
        };
        let vendors = VendorDiversity::round_robin(geo.n, geo.n.div_ceil(2) as u32, 1, 1);
        let s = ClusterSession::new_m61(geo, vendors, [seed; 32]).unwrap();
        ClusterEngine::new(s, [seed.wrapping_add(100); 32])
    }

    fn tokens(l: usize, dim: usize, rng: &mut FountainRng) -> Vec<Vec<f64>> {
        (0..l)
            .map(|_| (0..dim).map(|_| 4.0 * rng.next_f64() - 2.0).collect())
            .collect()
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
            assert!(rounds <= if high { 22 } else { 28 }, "slot-wise rsqrt rounds = {rounds}");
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

    fn max_err(a: &[Vec<f64>], b: &[Vec<f64>]) -> f64 {
        a.iter()
            .flatten()
            .zip(b.iter().flatten())
            .map(|(x, y)| (x - y).abs())
            .fold(0.0, f64::max)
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
            assert_eq!(out.total.rounds, if high { 28 } else { 39 });
            let honest_rounds = out.total.rounds;

            // 3 dead stragglers, a lying and an equivocating holder, a bad dealer, a forging and a silent King.
            let mut eng = engine(3, high);
            let n = eng.session.geo.n;
            for i in [0, 7, 13] {
                eng.session.faults[i].holder = HolderBehavior::Dead;
            }
            eng.session.faults[5].holder = HolderBehavior::Lie { delta: 1 << 33 };
            eng.session.faults[16].holder = HolderBehavior::Equivocate { delta: 17 };
            eng.session.faults[9].holder = HolderBehavior::BadDealer;
            eng.session.faults[2].king = KingBehavior::Forge { delta: 1 << 20 };
            eng.session.faults[6].king = KingBehavior::Withhold;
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
            let _ = n;

            // Bonsai-27B FFN width (hidden 5120, intermediate 17408, 64 layers), l = 128 tokens per sharing.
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
            eprintln!(
                "  Bonsai-27B FFN: {} rounds/layer, {:.0} words/holder/token/layer ({:.0} SwiGLU), {:.2} MB/holder/token over {} layers",
                bw.rounds_per_layer, bw.words_per_token_per_layer, bw.swiglu_words_per_token_per_layer, bw.mb_per_token, bw.layers
            );
            // SwiGLU: 2 public slot words per token per channel at budget 2d, 1 in high mode (plus O(1/l) terms).
            let per_ch = bw.swiglu_words_per_token_per_layer / cfg.intermediate_size as f64;
            if high {
                assert!(per_ch > 1.0 && per_ch < 1.1, "{per_ch}");
            } else {
                assert!(per_ch > 2.0 && per_ch < 2.1, "{per_ch}");
            }
        }
    }
}
