//! Log-domain ε-scaled Sinkhorn for the assignment problem, in `f64` and in a fixed-point
//! integer form, with an exact polish that turns its potentials into a gap-0 [`LpCertificate`].
//!
//! **Iteration.** Potentials `f` (rows) and `g` (columns) in cost units; one iteration at inverse
//! temperature `β` is the row half followed by the column half:
//!
//! ```text
//! m_i = min_j (c_ij − g_j)
//! f_i = m_i − (1/β) · ln Σ_j exp(−β (c_ij − g_j − m_i))
//! ```
//!
//! and symmetrically for `g_j` over `i` with `f`. Subtracting the row minimum first keeps every
//! exponent in `[−∞, 0]` with one term equal to `1`, so the sum never underflows to zero and never
//! overflows; this is the stabilization the 60-bit `(+,×)` kernel `exp(−βc)` lacks. `β` follows a
//! public geometric schedule ([`Schedule`]) from `1/C` to `κ · ln n`, and potentials carry across
//! stages (ε-scaling).
//!
//! **Fixed-point form** ([`LogFixed`]). Costs and potentials are integers in units of
//! `2^-FRAC` cost. With `λ = β / ln 2` (so `exp(−βd) = 2^{−λd}`), every stage has two public
//! integers `Λ = round(λ · 2^P)` and `Inv = round(2^{FRAC−B+P+QB} / Λ)` ([`stage_constants`]).
//! Costs, `Λ` and potentials have stated domains ([`MAX_COST`], [`MAX_BIG`], [`MAX_POTENTIAL`]);
//! leaving one is a [`SinkhornError`]. Per entry:
//!
//! 1. `w_ij = c_ij − g_j` once, `m_i = min_j w_ij` (`n` comparisons per row), `d = w_ij − m_i ≥ 0`
//!    (two subtractions per entry);
//! 2. `t = (d · Λ) >> (FRAC + P − B)`: `λd` in units of `2^-B` (one public-constant product and
//!    one truncation);
//! 3. split `t = k · 2^B + φ` (bit decomposition), `term = EXP2[φ] >> k`, zero when `k ≥ W`
//!    (`EXP2[φ] = round(2^W · 2^{−φ/2^B})`, a public `2^B`-entry table; the shift is a product by
//!    a secret power of two, `2^{−k}` from a second public `W`-entry table);
//! 4. `S_i = Σ_j term` (additions, `S_i ∈ [2^W, n·2^W]`).
//!
//! Per row: `L = (⌊log₂ S⌋ − W) · 2^B + LOG2[mantissa]` (leading-bit position plus a public
//! `2^B`-entry table on the next `B` bits) and `f_i = m_i − (L · Inv) >> Q`. Rounding is floor
//! throughout. So a 3PC runs, per iteration, `2n²` secret comparisons (row and column minima),
//! `2n²` public-constant products with truncation, `2n²` bit decompositions of `t` into `(k, φ)`,
//! `4n²` public-table lookups at secret indices (`EXP2[φ]`, `2^{−k}`), `2n²` secret×secret
//! products (`EXP2[φ] · 2^{−k}`), and `2n` leading-bit extractions, `2n` table lookups and `2n`
//! public-constant products for the logarithms. The `f64` form ([`LogF64`]) is the same
//! iteration with `exp`/`ln` in hardware.
//!
//! **Certificate** ([`certify`]). Round `f` to integers `u`; the polish
//! ([`super::assignment::solve_from`]) sets `v = column_min(u)`, raises `u` to `row_min(v)`,
//! greedily matches tight pairs and runs one augmenting search per row left free. Its output is
//! an exact optimal permutation with exact integer duals, whatever the Sinkhorn stage computed;
//! Sinkhorn only decides how much search the polish needs. The certificate is checked with
//! [`super::assignment::check_optimal`] before it is returned.

use super::assignment::{self, Assignment, Pot, check_optimal, qp};
use super::lp::{CertError, LpCertificate, Verified};

/// Fraction bits of fixed-point costs and potentials.
pub const FRAC: u32 = 24;
/// Index bits of the `EXP2` and `LOG2` tables (`λd` and `log₂ S` resolved to `2^-B`).
pub const B: u32 = 12;
/// Fraction bits of the public `Λ` multiplier.
pub const P: u32 = 32;
/// Fraction bits of the public `Inv` multiplier.
pub const QB: u32 = 20;
/// Bits of an `EXP2` entry; terms with `λd ≥ W` vanish. `n · 2^W < 2^64` needs `n < 2^(64−W)`.
pub const W: u32 = 52;
/// The cost domain of both engines: `|c_ij| ≤ 2^28`, so `c · 2^FRAC` (plus a perturbation below
/// one cost unit) is below `2^53` and exact in `f64` as well as in `i64`.
pub const MAX_COST: i64 = 1 << 28;
/// The `Λ` domain: `1 ≤ Λ ≤ 2^40` (`λ ≤ 2^8`, i.e. `β ≤ 177`).
pub const MAX_BIG: i128 = 1 << 40;
/// The fixed-point potentials' domain, `|f|, |g| < 2^80` (units `2^-FRAC`). With `Λ ≤ 2^40`
/// every `d · Λ` is below `2^122` and every `L · Inv` below `2^83`, inside `i128`.
pub const MAX_POTENTIAL: i128 = 1 << 80;

/// Inputs and states the engines refuse rather than wrap, saturate, or clamp.
#[derive(Clone, Debug, PartialEq)]
pub enum SinkhornError {
    /// A cost outside `[−MAX_COST, MAX_COST]`.
    CostOutOfRange { index: usize, cost: i64 },
    /// More than [`MAX_N`] rows: a fixed-point row sum would not fit 64 bits.
    TooManyRows { n: usize },
    /// `β` rounds to a multiplier `Λ` outside `[1, MAX_BIG]` (or is not finite and positive).
    BetaOutOfRange { beta: f64 },
    /// A fixed-point potential reached `MAX_POTENTIAL`, or an `f64` potential is not finite or
    /// does not round into `i64`.
    PotentialOutOfRange,
}

/// The public `β` schedule: `β_k = min(β₀ · growth^k, β_max)`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Schedule {
    pub beta0: f64,
    pub growth: f64,
    pub beta_max: f64,
}

impl Schedule {
    /// `β₀ = 1/C` with `C = max |c_ij|`, `β_max = κ · ln n`.
    pub fn for_instance(n: usize, c_abs_max: i64, growth: f64, kappa: f64) -> Self {
        Self { beta0: 1.0 / c_abs_max.max(1) as f64, growth, beta_max: kappa * (n.max(2) as f64).ln() }
    }

    pub fn beta(&self, k: usize) -> f64 {
        (self.beta0 * self.growth.powi(k.min(i32::MAX as usize) as i32)).min(self.beta_max)
    }
}

/// Rows the engines take: row sums of `W`-bit terms fit `u64`, and a perturbation of `2^-FRAC / n²`
/// is not zero.
pub const MAX_N: usize = (1 << (64 - W)) - 1;

/// `max |c_ij|`, after checking every cost lies in the engines' domain.
pub fn cost_domain(a: &Assignment) -> Result<i64, SinkhornError> {
    match a.c.iter().position(|c| c.unsigned_abs() > MAX_COST as u64) {
        Some(index) => Err(SinkhornError::CostOutOfRange { index, cost: a.c[index] }),
        None => Ok(a.c.iter().map(|c| c.abs()).max().unwrap_or(0)),
    }
}

/// Costs in units of `2^-FRAC`, plus an optional public perturbation: `δ · p_ij` with
/// `p_ij ∈ [0, n)` from the seed and `δ = ⌊2^FRAC / n²⌋`, so any permutation's perturbation sums
/// to less than one cost unit and an optimum of the perturbed costs is an optimum of `c`.
pub fn scaled_costs(a: &Assignment, perturb: Option<u64>) -> Result<Vec<i64>, SinkhornError> {
    cost_domain(a)?;
    let n = a.n;
    if n > MAX_N {
        return Err(SinkhornError::TooManyRows { n });
    }
    let mut c: Vec<i64> = a.c.iter().map(|&v| v << FRAC).collect();
    if let Some(seed) = perturb {
        let delta = (1i64 << FRAC) / (n * n).max(1) as i64;
        let p = Assignment::generate(n, assignment::Family::Uniform { c_max: n as i64 - 1 }, seed ^ 0x7065_7274_7572_62);
        for (ci, pi) in c.iter_mut().zip(&p.c) {
            *ci += delta * pi;
        }
    }
    Ok(c)
}

/// One Sinkhorn engine: an iteration at a given `β`, and the rounded row potentials.
pub trait Engine {
    fn step(&mut self, beta: f64) -> Result<(), SinkhornError>;
    fn rounded_u(&self) -> Result<Vec<i64>, SinkhornError>;
    /// `f_i + g_j − c_ij` (row-major, cost units): the log of the entropic plan up to `β` and a
    /// constant, on the engine's own (possibly perturbed) costs.
    fn log_plan(&self) -> Vec<f64>;
}

fn transpose<T: Copy>(n: usize, c: &[T]) -> Vec<T> {
    let mut t = c.to_vec();
    for i in 0..n {
        for j in 0..n {
            t[j * n + i] = c[i * n + j];
        }
    }
    t
}

/// `f64` log-domain Sinkhorn.
pub struct LogF64 {
    n: usize,
    c: Vec<f64>,
    ct: Vec<f64>,
    pub f: Vec<f64>,
    pub g: Vec<f64>,
    w: Vec<f64>,
}

impl LogF64 {
    /// `costs_fx` from [`scaled_costs`] (units `2^-FRAC`, below `2^53`, so exact here).
    pub fn new(n: usize, costs_fx: &[i64]) -> Self {
        let scale = (FRAC as f64).exp2();
        let c: Vec<f64> = costs_fx.iter().map(|&v| v as f64 / scale).collect();
        let ct = transpose(n, &c);
        Self { n, c, ct, f: vec![0.0; n], g: vec![0.0; n], w: vec![0.0; n] }
    }

    /// One half: `w = c_i − g` once per entry, `m = min w`, then `exp(−β(w − m))`.
    fn half(n: usize, c: &[f64], other: &[f64], out: &mut [f64], w: &mut [f64], beta: f64) -> Result<(), SinkhornError> {
        for (i, o) in out.iter_mut().enumerate() {
            let row = &c[i * n..(i + 1) * n];
            for ((wj, c), g) in w.iter_mut().zip(row).zip(other) {
                *wj = c - g;
            }
            let m = w.iter().copied().fold(f64::INFINITY, f64::min);
            let s: f64 = w.iter().map(|wj| (-beta * (wj - m)).exp()).sum();
            *o = m - s.ln() / beta;
            if !o.is_finite() {
                return Err(SinkhornError::PotentialOutOfRange);
            }
        }
        Ok(())
    }
}

impl Engine for LogF64 {
    fn step(&mut self, beta: f64) -> Result<(), SinkhornError> {
        if !(beta.is_finite() && beta > 0.0) {
            return Err(SinkhornError::BetaOutOfRange { beta });
        }
        Self::half(self.n, &self.c, &self.g, &mut self.f, &mut self.w, beta)?;
        Self::half(self.n, &self.ct, &self.f, &mut self.g, &mut self.w, beta)
    }

    fn rounded_u(&self) -> Result<Vec<i64>, SinkhornError> {
        let limit = 2f64.powi(62);
        self.f
            .iter()
            .map(|&x| if x.is_finite() && x.abs() < limit { Ok(x.round() as i64) } else { Err(SinkhornError::PotentialOutOfRange) })
            .collect()
    }

    fn log_plan(&self) -> Vec<f64> {
        let n = self.n;
        (0..n * n).map(|k| self.f[k / n] + self.g[k % n] - self.c[k]).collect()
    }
}

/// The public constants of the fixed-point form.
pub struct Tables {
    /// `EXP2[φ] = round(2^W · 2^{−φ/2^B})`.
    pub exp2: Vec<u64>,
    /// `LOG2[m] = round(2^B · log₂(1 + m/2^B))`.
    pub log2: Vec<i64>,
}

impl Tables {
    pub fn new() -> Self {
        let size = 1usize << B;
        let exp2 = (0..size).map(|p| ((W as f64) - p as f64 / size as f64).exp2().round() as u64).collect();
        let log2 = (0..size).map(|m| (size as f64 * (1.0 + m as f64 / size as f64).log2()).round() as i64).collect();
        Self { exp2, log2 }
    }
}

impl Default for Tables {
    fn default() -> Self {
        Self::new()
    }
}

/// Per-stage public multipliers: `Λ = round(λ · 2^P)` with `λ = β / ln 2`, and
/// `Inv = round(2^{FRAC−B+P+QB} / Λ)`, the reciprocal of the *rounded* `Λ`, so the exponent and
/// the logarithm of one stage use the same `λ' = Λ / 2^P`. Refuses a `Λ` outside `[1, MAX_BIG]`.
pub fn stage_constants(beta: f64) -> Result<(i128, i128), SinkhornError> {
    let lambda = beta / std::f64::consts::LN_2;
    let big_f = (lambda * (P as f64).exp2()).round();
    if !(big_f >= 1.0 && big_f <= MAX_BIG as f64) {
        return Err(SinkhornError::BetaOutOfRange { beta });
    }
    let big = big_f as i128;
    let num: i128 = 1 << (FRAC - B + P + QB);
    Ok((big, (num + big / 2) / big))
}

/// Fixed-point log-domain Sinkhorn: integer potentials in units of `2^-FRAC`, carried in `i128`
/// and kept below [`MAX_POTENTIAL`].
pub struct LogFixed {
    n: usize,
    c: Vec<i64>,
    ct: Vec<i64>,
    pub f: Vec<i128>,
    pub g: Vec<i128>,
    w: Vec<i128>,
    tables: Tables,
}

impl LogFixed {
    /// `costs_fx` from [`scaled_costs`].
    fn new(n: usize, costs_fx: &[i64]) -> Self {
        assert!(n <= MAX_N, "costs come from scaled_costs, which bounds n");
        Self { n, c: costs_fx.to_vec(), ct: transpose(n, costs_fx), f: vec![0; n], g: vec![0; n], w: vec![0; n], tables: Tables::new() }
    }

    /// `(⌊log₂ S⌋ − W) · 2^B + LOG2[next B bits]`, for `S ≥ 2^W`.
    fn log2_fx(&self, s: u64) -> i64 {
        let lead = 63 - s.leading_zeros();
        let mant = ((s >> (lead - B)) & ((1 << B) - 1)) as usize;
        ((lead - W) as i64) * (1 << B) + self.tables.log2[mant]
    }

    /// One half: `w = c_i − g` once per entry, `m = min w`, `d = w − m`: `2n` subtractions per
    /// row, `4n²` per iteration over both halves.
    fn half(&self, c: &[i64], other: &[i128], out: &mut [i128], w: &mut [i128], big: i128, inv: i128) -> Result<(), SinkhornError> {
        let n = self.n;
        let shift = FRAC + P - B;
        let mask = (1u64 << B) - 1;
        for (i, o) in out.iter_mut().enumerate() {
            let row = &c[i * n..(i + 1) * n];
            for ((wj, &c), g) in w.iter_mut().zip(row).zip(other) {
                *wj = c as i128 - g;
            }
            let m = *w.iter().min().unwrap();
            let mut s: u64 = 0;
            for wj in w.iter() {
                let t = ((wj - m) * big) >> shift;
                let k = t >> B;
                if k < W as i128 {
                    s += self.tables.exp2[(t as u64 & mask) as usize] >> k;
                }
            }
            let l = self.log2_fx(s) as i128;
            *o = m - ((l * inv) >> QB);
            if o.abs() >= MAX_POTENTIAL {
                return Err(SinkhornError::PotentialOutOfRange);
            }
        }
        Ok(())
    }
}

impl Engine for LogFixed {
    fn step(&mut self, beta: f64) -> Result<(), SinkhornError> {
        let (big, inv) = stage_constants(beta)?;
        let mut f = std::mem::take(&mut self.f);
        let mut w = std::mem::take(&mut self.w);
        let r = self.half(&self.c, &self.g, &mut f, &mut w, big, inv);
        self.f = f;
        r?;
        let mut g = std::mem::take(&mut self.g);
        let r = self.half(&self.ct, &self.f, &mut g, &mut w, big, inv);
        self.g = g;
        self.w = w;
        r
    }

    fn rounded_u(&self) -> Result<Vec<i64>, SinkhornError> {
        self.f.iter().map(|&x| i64::try_from((x + (1 << (FRAC - 1))) >> FRAC).map_err(|_| SinkhornError::PotentialOutOfRange)).collect()
    }

    fn log_plan(&self) -> Vec<f64> {
        let n = self.n;
        let scale = (FRAC as f64).exp2();
        (0..n * n).map(|k| (self.f[k / n] + self.g[k % n] - self.c[k] as i128) as f64 / scale).collect()
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Arith {
    F64,
    Fixed,
}

impl Arith {
    pub fn label(&self) -> &'static str {
        match self {
            Arith::F64 => "f64",
            Arith::Fixed => "fixed",
        }
    }
}

pub fn engine(arith: Arith, n: usize, costs_fx: &[i64]) -> Box<dyn Engine> {
    match arith {
        Arith::F64 => Box::new(LogF64::new(n, costs_fx)),
        Arith::Fixed => Box::new(LogFixed::new(n, costs_fx)),
    }
}

/// `Σu + Σ column_min(u)`: the value of the integer dual extracted from row potentials `u`.
pub fn extracted_dual_value(a: &Assignment, u: &[i64]) -> Pot {
    let u: Vec<Pot> = u.iter().map(|&x| x as Pot).collect();
    u.iter().sum::<Pot>() + a.column_min(&u).iter().sum::<Pot>()
}

/// Measurement only (needs the optimum): the first iteration count at which the rounded row
/// potentials extract an exact optimal dual, or `None` within `cap` iterations.
pub fn iterations_to_exact_dual(a: &Assignment, e: &mut dyn Engine, s: &Schedule, opt: Pot, cap: usize) -> Result<Option<usize>, SinkhornError> {
    for k in 0..cap {
        e.step(s.beta(k))?;
        if extracted_dual_value(a, &e.rounded_u()?) == opt {
            return Ok(Some(k + 1));
        }
    }
    Ok(None)
}

/// Backend parameters.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Params {
    pub arith: Arith,
    /// Sinkhorn iterations before the polish (`0`: a cold polish).
    pub iters: usize,
    pub growth: f64,
    pub kappa: f64,
    /// Seed of the public tie-breaking perturbation, if any.
    pub perturb: Option<u64>,
    /// Order the polish's initial matching by the Sinkhorn plan
    /// ([`assignment::solve_guided`]) instead of row order.
    pub guided: bool,
}

impl Params {
    pub fn schedule(&self, a: &Assignment) -> Result<Schedule, SinkhornError> {
        Ok(Schedule::for_instance(a.n, cost_domain(a)?, self.growth, self.kappa))
    }
}

/// A checked gap-0 assignment certificate and what producing it took.
#[derive(Clone, Debug)]
pub struct Certified {
    pub perm: Vec<usize>,
    pub u: Vec<Pot>,
    pub v: Vec<Pot>,
    pub cost: Pot,
    pub certificate: LpCertificate,
    pub verified: Verified,
    pub sinkhorn_iters: usize,
    /// Whether the rounded Sinkhorn potentials already extracted an optimal dual.
    pub exact_before_polish: bool,
    pub augmentations: usize,
    pub dual_steps: usize,
    pub scans: usize,
    pub timing: Timing,
}

/// Wall time of the three stages of [`certify`].
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Timing {
    pub sinkhorn: std::time::Duration,
    pub polish: std::time::Duration,
    pub check: std::time::Duration,
}

#[derive(Clone, Debug, PartialEq)]
pub enum CertifyError {
    /// The instance or a Sinkhorn state left the engines' domain.
    Sinkhorn(SinkhornError),
    /// The polished certificate failed the exact check (a solver bug, never returned silently).
    Check(CertError),
    /// The check passed at a value other than the polish's own permutation cost.
    ValueMismatch,
}

/// Sinkhorn for `p.iters` iterations, round, polish, and check. The returned certificate has
/// passed [`check_optimal`].
pub fn certify(a: &Assignment, p: &Params) -> Result<Certified, CertifyError> {
    let s = p.schedule(a).map_err(CertifyError::Sinkhorn)?;
    let clock = std::time::Instant::now();
    let (u0, plan) = if p.iters == 0 {
        (vec![0; a.n], None)
    } else {
        let costs = scaled_costs(a, p.perturb).map_err(CertifyError::Sinkhorn)?;
        let mut e = engine(p.arith, a.n, &costs);
        for k in 0..p.iters {
            e.step(s.beta(k)).map_err(CertifyError::Sinkhorn)?;
        }
        (e.rounded_u().map_err(CertifyError::Sinkhorn)?, p.guided.then(|| e.log_plan()))
    };
    let sinkhorn = clock.elapsed();
    let clock = std::time::Instant::now();
    let sol = assignment::solve_guided(a, &u0, plan.as_deref());
    let polish = clock.elapsed();
    let clock = std::time::Instant::now();
    let exact_before_polish = p.iters > 0 && extracted_dual_value(a, &u0) == sol.cost;
    let certificate = assignment::certificate(a.n, &sol.perm, &sol.u, &sol.v);
    let verified = check_optimal(&a.to_lp(), &certificate).map_err(CertifyError::Check)?;
    if verified.primal != qp(sol.cost) {
        return Err(CertifyError::ValueMismatch);
    }
    let check = clock.elapsed();
    Ok(Certified {
        perm: sol.perm,
        u: sol.u,
        v: sol.v,
        cost: sol.cost,
        certificate,
        verified,
        sinkhorn_iters: p.iters,
        exact_before_polish,
        augmentations: sol.augmentations,
        dual_steps: sol.dual_steps,
        scans: sol.scans,
        timing: Timing { sinkhorn, polish, check },
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::optcert::assignment::{Family, solve};

    fn params(arith: Arith, iters: usize, perturb: Option<u64>) -> Params {
        Params { arith, iters, growth: 1.03, kappa: 4.0, perturb, guided: perturb.is_some() }
    }

    #[test]
    fn an_instance_past_the_row_bound_is_an_error() {
        let a = Assignment { n: MAX_N + 1, c: Vec::new() };
        assert_eq!(scaled_costs(&a, None), Err(SinkhornError::TooManyRows { n: MAX_N + 1 }));
    }

    #[test]
    fn fixed_point_potentials_track_the_f64_potentials() {
        let a = Assignment::generate(32, Family::Uniform { c_max: 1000 }, 1);
        let costs = scaled_costs(&a, None).unwrap();
        let s = Schedule::for_instance(a.n, a.c_max(), 1.03, 4.0);
        let mut x = LogF64::new(a.n, &costs);
        let mut y = LogFixed::new(a.n, &costs);
        let scale = (FRAC as f64).exp2();
        // potentials are defined up to a common shift of f against g; compare f_i − f_0, once
        // β ≥ 1 (below that the log table's 2^-B step is worth 2^-B / λ cost units, and the
        // rounded dual is nowhere near exact anyway)
        for k in 0..400 {
            x.step(s.beta(k)).unwrap();
            y.step(s.beta(k)).unwrap();
            if s.beta(k) < 1.0 {
                continue;
            }
            let worst = (0..a.n)
                .map(|i| ((x.f[i] - x.f[0]) - (y.f[i] - y.f[0]) as f64 / scale).abs())
                .fold(0.0, f64::max);
            assert!(worst < 0.05, "iteration {k}: fixed and f64 potentials differ by {worst}");
        }
    }

    #[test]
    fn log2_of_the_fixed_form_is_within_two_table_steps() {
        let e = LogFixed::new(4, &[0; 16]);
        for s in [1u64 << W, (1 << W) + 1, 3 << (W - 1), (1 << W) * 255 + 12345, u64::MAX] {
            let exact = (s as f64).log2() - W as f64;
            let got = e.log2_fx(s) as f64 / (1 << B) as f64;
            assert!((got - exact).abs() <= 2.0 / (1 << B) as f64, "S={s}: {got} vs {exact}");
        }
    }

    #[test]
    fn both_engines_reach_an_exact_dual_before_the_cap() {
        for arith in [Arith::F64, Arith::Fixed] {
            for seed in 0..3 {
                let a = Assignment::generate(32, Family::Uniform { c_max: 100 }, seed);
                let opt = solve(&a).cost;
                let s = Schedule::for_instance(a.n, a.c_max(), 1.03, 4.0);
                let mut e = engine(arith, a.n, &scaled_costs(&a, None).unwrap());
                assert!(iterations_to_exact_dual(&a, e.as_mut(), &s, opt, 2048).unwrap().is_some(), "{arith:?} seed={seed}");
            }
        }
    }

    #[test]
    fn certify_returns_the_exact_optimum_for_every_variant() {
        let fams = [Family::Uniform { c_max: 100 }, Family::Uniform { c_max: 10_000 }, Family::Tied { levels: 3, step: 1 }];
        for fam in fams {
            let a = Assignment::generate(32, fam, 2);
            let opt = solve(&a).cost;
            for arith in [Arith::F64, Arith::Fixed] {
                for iters in [0, 20, 400] {
                    for perturb in [None, Some(5)] {
                        let c = certify(&a, &params(arith, iters, perturb)).unwrap();
                        assert_eq!(c.cost, opt, "{fam:?} {arith:?} iters={iters} perturb={perturb:?}");
                        assert_eq!(c.verified.dual, qp(opt));
                    }
                }
            }
        }
    }

    #[test]
    fn a_converged_warm_start_needs_fewer_augmentations_than_a_cold_one() {
        let a = Assignment::generate(64, Family::Uniform { c_max: 1000 }, 3);
        let cold = certify(&a, &params(Arith::F64, 0, None)).unwrap();
        let warm = certify(&a, &params(Arith::F64, 600, None)).unwrap();
        assert!(warm.augmentations < cold.augmentations, "warm {} vs cold {}", warm.augmentations, cold.augmentations);
    }

    #[test]
    fn perturbation_keeps_every_permutation_sum_below_one_cost_unit() {
        let a = Assignment::generate(64, Family::Tied { levels: 2, step: 1 }, 0);
        let c = scaled_costs(&a, Some(1)).unwrap();
        let worst: i64 = (0..a.n).map(|i| (0..a.n).map(|j| c[i * a.n + j] - (a.cost(i, j) << FRAC)).max().unwrap()).sum();
        assert!(worst < 1 << FRAC);
    }

    #[test]
    fn stage_constants_refuse_a_beta_whose_multiplier_rounds_to_zero() {
        // λ · 2^P < 1/2
        let beta = 0.25 * std::f64::consts::LN_2 / (P as f64).exp2();
        assert_eq!(stage_constants(beta), Err(SinkhornError::BetaOutOfRange { beta }));
        assert!(matches!(stage_constants(f64::NAN), Err(SinkhornError::BetaOutOfRange { .. })));
        assert!(matches!(stage_constants(1e9), Err(SinkhornError::BetaOutOfRange { .. })));
    }

    #[test]
    fn the_log_multiplier_is_the_reciprocal_of_the_rounded_exp_multiplier() {
        let num: i128 = 1 << (FRAC - B + P + QB);
        // from a multiplier of 3 (coarse) to the top of the schedule
        let coarse = 3.0 * std::f64::consts::LN_2 / (P as f64).exp2();
        for beta in [coarse, 1.0 / (MAX_COST as f64), 1e-3, 1.0, 22.0] {
            let (big, inv) = stage_constants(beta).unwrap();
            assert!((big * inv - num).abs() <= big / 2 + 1, "β={beta}: Λ={big} Inv={inv}");
        }
    }

    #[test]
    fn certify_refuses_a_cost_outside_the_engine_domain() {
        let mut a = Assignment::generate(4, Family::Uniform { c_max: 100 }, 0);
        a.c[5] = MAX_COST + 1;
        let err = certify(&a, &params(Arith::Fixed, 10, None)).unwrap_err();
        assert_eq!(err, CertifyError::Sinkhorn(SinkhornError::CostOutOfRange { index: 5, cost: MAX_COST + 1 }));
        a.c[5] = -MAX_COST - 1;
        assert!(matches!(certify(&a, &params(Arith::F64, 10, None)), Err(CertifyError::Sinkhorn(SinkhornError::CostOutOfRange { index: 5, .. }))));
    }

    #[test]
    fn certify_is_exact_at_the_edge_of_the_cost_domain() {
        let a = Assignment::new(3, vec![MAX_COST, -MAX_COST, 0, -MAX_COST, MAX_COST, 7, 5, 0, -MAX_COST]);
        let opt = solve(&a).cost;
        for arith in [Arith::F64, Arith::Fixed] {
            for iters in [1, 50, 400] {
                assert_eq!(certify(&a, &params(arith, iters, None)).unwrap().cost, opt, "{arith:?} iters={iters}");
            }
        }
    }
}
