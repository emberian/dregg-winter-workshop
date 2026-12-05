//! Primal–dual hybrid gradient (Chambolle–Pock) with PDLP's heuristics, and exact certificate
//! extraction from its iterates.
//!
//! **Iteration** on `min cᵀx + ι_box(x)` with multipliers `y` (`y ≥ 0` on inequality rows), in
//! the problem rescaled by a public diagonal preconditioner:
//! `x⁺ = proj_box(x − τ(c + Aᵀy))`, `y⁺ = proj_Y(y + σ(A(2x⁺ − x) − b))`, `τ = η/ω`, `σ = ηω`.
//!
//! **Heuristics** (Applegate et al., PDLP), each switchable for measurement:
//! * preconditioner: Ruiz equilibration then Pock–Chambolle (`α = 1`), computed from `A` only, so
//!   it is public whenever `A` is; [`Arith::Fixed`] rounds it to powers of two;
//! * adaptive steps: `η` shrinks until `η ≤ ‖Δz‖²_ω / (2|ΔyᵀAΔx|)` and otherwise grows slowly;
//! * restarts: every [`EVAL_EVERY`] iterations to the current or the averaged iterate,
//!   whichever has the smaller KKT error, when that error fell by `β_suff = 0.2`, or by
//!   `β_nec = 0.8` and stopped falling, or after `β_art = 0.36` of all iterations;
//! * primal weight `ω` updated at each restart from the primal and dual movement.
//!
//! **Fixed-point variant** ([`Arith::Fixed`]): the preconditioner is rounded to powers of two,
//! so `Ã` has dyadic entries when `A` does, and `Ãx` on grid points is exact. Iterates live on
//! the grid `2^-frac_bits` (in preconditioned units); the step `η` and weight `ω` are public
//! powers of two, so `τ` and `σ` are shifts; every gradient is rounded to the grid before the
//! shift and every projected iterate after it. The average is the running sum of grid points
//! divided by the public iteration count since the restart, rounded to the grid. Restarts go to
//! the average at doubling intervals, a public schedule. No step depends on a secret comparison
//! except the clamps themselves, which is the arithmetic a 3PC would run on shares. The
//! simulation runs in `f64`: grid values times the few-bit dyadic entries of `Ã` stay well
//! inside the 53-bit mantissa for `frac_bits ≤ 32` at these magnitudes, so it is the integer
//! computation, except that non-dyadic data (`b`, box bounds) enter as their nearest `f64`
//! where a 3PC would round them to the grid at input.
//!
//! **Certificate** ([`extract`]): `y` rounded to dyadics and clipped to the sign its row allows
//! (always a valid dual for the *true* LP, the box absorbs the residual); `x` rounded to dyadics
//! and then *repaired*: the equality rows are re-solved exactly for a set of basic columns
//! chosen to sit far from their bounds, by [`super::exact::solve`]. The backend runs against a
//! tightened copy of the LP ([`Lp::tightened`]) so that the repaired point lands inside the true
//! one. Nothing is returned unless [`LpCertificate::check`] accepts it against the true LP.

use super::exact;
use super::lp::{GapBound, Lp, LpCertificate, Q, Sense, dyadic, to_f64};
use num_bigint::BigInt;
use num_traits::Zero;

pub const EVAL_EVERY: usize = 64;

#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Arith {
    F64,
    /// Integer iterates with `frac_bits` fractional bits at power-of-two public scales.
    Fixed { frac_bits: u32 },
}

#[derive(Clone, Debug)]
pub struct Options {
    pub arith: Arith,
    pub adaptive_step: bool,
    pub restarts: bool,
    pub primal_weight_updates: bool,
    pub ruiz_iters: usize,
    /// `None`: PDLP's default `‖c̃‖₂ / ‖b̃‖₂` in the preconditioned problem (1 if either is 0).
    pub initial_primal_weight: Option<f64>,
    pub max_iters: usize,
    /// attempt certificate extraction every this many iterations
    pub check_every: usize,
    /// dyadic bits for the rounded certificate
    pub cert_bits: u32,
}

impl Default for Options {
    fn default() -> Self {
        Self {
            arith: Arith::F64,
            adaptive_step: true,
            restarts: true,
            primal_weight_updates: true,
            ruiz_iters: 10,
            initial_primal_weight: None,
            max_iters: 20_000,
            check_every: 16,
            cert_bits: 24,
        }
    }
}

impl Lp {
    /// The same LP with every box `[lo, hi]` of a variable selected by `which` shrunk to
    /// `[lo + δw, hi − δw]` (`w` the width), and every inequality right-hand side lowered by
    /// `row_delta`. A point of the tightened LP is a point of this one. `δ` must lie in
    /// `[0, 1/2)` and `row_delta` be nonnegative, or the result would not be a tightening.
    pub fn tightened(&self, delta: &Q, which: impl Fn(usize) -> bool, row_delta: &Q) -> Result<Lp, super::lp::LpError> {
        let half = Q::new(1.into(), 2.into());
        if delta < &Q::zero() || delta >= &half || row_delta < &Q::zero() {
            return Err(super::lp::LpError::Shape);
        }
        let mut t = self.clone();
        for j in 0..self.vars() {
            if which(j) {
                let w = &self.hi[j] - &self.lo[j];
                t.lo[j] = &self.lo[j] + delta * &w;
                t.hi[j] = &self.hi[j] - delta * &w;
            }
        }
        for r in t.rows.iter_mut().filter(|r| r.sense == Sense::Le) {
            r.rhs -= row_delta;
        }
        Ok(t)
    }
}

/// `A` in row-major and column-major sparse form, `f64`.
#[derive(Clone)]
struct Sparse {
    rows: Vec<Vec<(usize, f64)>>,
    cols: Vec<Vec<(usize, f64)>>,
}

impl Sparse {
    fn ax(&self, x: &[f64], out: &mut [f64]) {
        for (o, r) in out.iter_mut().zip(&self.rows) {
            *o = r.iter().map(|&(j, a)| a * x[j]).sum();
        }
    }
    fn aty(&self, y: &[f64], out: &mut [f64]) {
        for (o, c) in out.iter_mut().zip(&self.cols) {
            *o = c.iter().map(|&(i, a)| a * y[i]).sum();
        }
    }
    fn from_rows(rows: Vec<Vec<(usize, f64)>>, n: usize) -> Self {
        let mut cols = vec![Vec::new(); n];
        for (i, r) in rows.iter().enumerate() {
            for &(j, a) in r {
                cols[j].push((i, a));
            }
        }
        Self { rows, cols }
    }
}

/// The scaled problem: `Ã = D_r A D_c`, `x = D_c x̃`, `ỹ = y / D_r`.
struct Scaled {
    a: Sparse,
    dr: Vec<f64>,
    dc: Vec<f64>,
    b: Vec<f64>,
    c: Vec<f64>,
    lo: Vec<f64>,
    hi: Vec<f64>,
    le: Vec<bool>,
}

fn pow2_round(v: f64) -> f64 {
    f64::powi(2.0, v.log2().round() as i32)
}

fn precondition(lp: &Lp, ruiz_iters: usize, pow2: bool) -> Scaled {
    let (n, m) = (lp.vars(), lp.rows.len());
    let raw: Vec<Vec<(usize, f64)>> = lp.rows.iter().map(|r| r.coeffs.iter().map(|(j, a)| (*j, to_f64(a))).collect()).collect();
    let mut dr = vec![1.0; m];
    let mut dc = vec![1.0; n];
    let cur = |dr: &[f64], dc: &[f64]| -> Vec<Vec<(usize, f64)>> { raw.iter().enumerate().map(|(i, r)| r.iter().map(|&(j, a)| (j, a * dr[i] * dc[j])).collect()).collect() };
    for _ in 0..ruiz_iters {
        let s = cur(&dr, &dc);
        let mut colmax = vec![0.0f64; n];
        for r in &s {
            for &(j, a) in r {
                colmax[j] = colmax[j].max(a.abs());
            }
        }
        for (i, r) in s.iter().enumerate() {
            let rm = r.iter().map(|&(_, a)| a.abs()).fold(0.0, f64::max);
            if rm > 0.0 {
                dr[i] /= rm.sqrt();
            }
        }
        for j in 0..n {
            if colmax[j] > 0.0 {
                dc[j] /= colmax[j].sqrt();
            }
        }
    }
    // Pock–Chambolle, α = 1
    let s = cur(&dr, &dc);
    let mut colsum = vec![0.0f64; n];
    for (i, r) in s.iter().enumerate() {
        let rs: f64 = r.iter().map(|&(_, a)| a.abs()).sum();
        if rs > 0.0 {
            dr[i] /= rs.sqrt();
        }
        for &(j, a) in r {
            colsum[j] += a.abs();
        }
    }
    for j in 0..n {
        if colsum[j] > 0.0 {
            dc[j] /= colsum[j].sqrt();
        }
    }
    if pow2 {
        dr.iter_mut().for_each(|v| *v = pow2_round(*v));
        dc.iter_mut().for_each(|v| *v = pow2_round(*v));
    }
    let a = Sparse::from_rows(cur(&dr, &dc), n);
    Scaled {
        a,
        b: lp.rows.iter().zip(&dr).map(|(r, d)| to_f64(&r.rhs) * d).collect(),
        c: lp.c.iter().zip(&dc).map(|(c, d)| to_f64(c) * d).collect(),
        lo: lp.lo.iter().zip(&dc).map(|(l, d)| to_f64(l) / d).collect(),
        hi: lp.hi.iter().zip(&dc).map(|(h, d)| to_f64(h) / d).collect(),
        le: lp.rows.iter().map(|r| r.sense == Sense::Le).collect(),
        dr,
        dc,
    }
}

fn norm(v: &[f64]) -> f64 {
    v.iter().map(|x| x * x).sum::<f64>().sqrt()
}

/// Largest singular value of `Ã` by power iteration on `ÃᵀÃ`.
fn spectral_norm(a: &Sparse, n: usize, m: usize) -> f64 {
    let mut x = vec![1.0 / (n as f64).sqrt(); n];
    let mut y = vec![0.0; m];
    let mut s = 0.0;
    for _ in 0..64 {
        a.ax(&x, &mut y);
        a.aty(&y, &mut x);
        s = norm(&x);
        if s == 0.0 {
            return 0.0;
        }
        x.iter_mut().for_each(|v| *v /= s);
    }
    s.sqrt()
}

/// `√(‖Ã‖₁ ‖Ã‖∞)`, an upper bound on the spectral norm.
fn operator_bound(a: &Sparse, n: usize, m: usize) -> f64 {
    let n1 = (0..n).map(|j| a.cols[j].iter().map(|&(_, v)| v.abs()).sum::<f64>()).fold(0.0, f64::max);
    let ninf = (0..m).map(|i| a.rows[i].iter().map(|&(_, v)| v.abs()).sum::<f64>()).fold(0.0, f64::max);
    (n1 * ninf).sqrt()
}

/// One certified run.
#[derive(Clone, Debug)]
pub struct PdhgResult {
    pub iterations: usize,
    pub certificate: LpCertificate,
    pub cert_bits: u64,
    pub restarts: usize,
    pub extraction_attempts: usize,
}

#[derive(Clone, Debug, PartialEq)]
pub enum PdhgError {
    /// No iterate up to `iters` gave a certificate passing the exact check. Every
    /// `check_every` iterations the current and the averaged iterate are each considered:
    /// `screened_out` counts those whose float gap estimate already exceeded the bound,
    /// `attempts` those that went to exact extraction, and `last_refusal` says why the last
    /// extraction failed.
    NoCertificateWithin { iters: usize, screened_out: usize, attempts: usize, last_refusal: Option<String> },
    Shape,
}

/// Fixed-point rounding of a scaled value to `frac_bits` fractional bits.
fn fx(v: f64, frac_bits: u32) -> f64 {
    let s = f64::powi(2.0, frac_bits as i32);
    (v * s).round() / s
}

/// Run PDHG on `solve_lp` (typically the tightened LP), extracting certificates against
/// `true_lp` until one passes with `gap`. `warm` is a starting `(x, y)` in original units.
pub fn solve(true_lp: &Lp, solve_lp: &Lp, gap: &GapBound, opts: &Options, warm: Option<(&[f64], &[f64])>) -> Result<PdhgResult, PdhgError> {
    let (n, m) = (solve_lp.vars(), solve_lp.rows.len());
    if true_lp.vars() != n || true_lp.rows.len() != m {
        return Err(PdhgError::Shape);
    }
    let fixed = match opts.arith {
        Arith::Fixed { frac_bits } => Some(frac_bits),
        Arith::F64 => None,
    };
    let s = precondition(solve_lp, opts.ruiz_iters, fixed.is_some());
    let round = |v: f64| match fixed {
        Some(b) => fx(v, b),
        None => v,
    };
    let proj_x = |j: usize, v: f64| round(v.clamp(s.lo[j], s.hi[j]));
    let proj_y = |i: usize, v: f64| round(if s.le[i] { v.max(0.0) } else { v });
    let mut x: Vec<f64> = (0..n).map(|j| proj_x(j, warm.map_or(0.0, |(x, _)| x[j] / s.dc[j]))).collect();
    let mut y: Vec<f64> = (0..m).map(|i| proj_y(i, warm.map_or(0.0, |(_, y)| y[i] / s.dr[i]))).collect();
    // ‖Ã‖₂ ≤ √(‖Ã‖₁‖Ã‖∞) always; the constant-step modes use this guaranteed bound, the adaptive
    // mode starts from the (possibly low) power-iteration estimate and corrects itself
    let op_bound = operator_bound(&s.a, n, m).max(1e-12);
    let adaptive = opts.adaptive_step && fixed.is_none();
    let restarts_on = opts.restarts;
    let weights_on = opts.primal_weight_updates && fixed.is_none();
    let mut eta = if adaptive { 0.95 / spectral_norm(&s.a, n, m).max(1e-12) } else { 0.95 / op_bound };
    let mut omega = opts.initial_primal_weight.unwrap_or_else(|| {
        let (nc, nb) = (norm(&s.c), norm(&s.b));
        if nc > 0.0 && nb > 0.0 { nc / nb } else { 1.0 }
    });
    if fixed.is_some() {
        // public powers of two: τ = η/ω and σ = ηω are then shifts
        eta = f64::powi(2.0, eta.log2().floor() as i32);
        omega = pow2_round(omega);
    }
    // averaging: the f64 modes weight by the step; the fixed mode sums iterates (exact on the
    // grid) and divides by the public count when the average is read
    let (mut x_avg, mut y_avg) = (x.clone(), y.clone());
    let (mut x_sum, mut y_sum) = (vec![0.0; n], vec![0.0; m]);
    let mut w_sum = 0.0;
    let (mut x_last, mut y_last) = (x.clone(), y.clone());
    let mut kkt_last = f64::INFINITY;
    let mut kkt_prev_cand = f64::INFINITY;
    let mut since_restart = 0usize;
    let mut restarts = 0usize;
    let mut attempts = 0usize;
    let mut screened_out = 0usize;
    let mut last_refusal: Option<Refusal> = None;
    let mut atx = vec![0.0; n];
    let mut ax = vec![0.0; m];
    let mut ax_new = vec![0.0; m];
    let (mut xn, mut yn) = (vec![0.0; n], vec![0.0; m]);
    let mut adx = vec![0.0; m];
    let mut scratch_m = vec![0.0; m];
    let mut scratch_n = vec![0.0; n];
    s.a.aty(&y, &mut atx);
    s.a.ax(&x, &mut ax);
    // the KKT error of a scaled point: primal residual and |gap| relative to the data
    let mut kkt = |x: &[f64], y: &[f64]| -> f64 {
        s.a.ax(x, &mut scratch_m);
        let pres: f64 = (0..m).map(|i| { let r = scratch_m[i] - s.b[i]; if s.le[i] { r.max(0.0) } else { r } }).map(|r| r * r).sum::<f64>().sqrt();
        s.a.aty(y, &mut scratch_n);
        let pobj: f64 = (0..n).map(|j| s.c[j] * x[j]).sum();
        let dobj: f64 = (0..n).map(|j| { let r = s.c[j] + scratch_n[j]; if r > 0.0 { r * s.lo[j] } else { r * s.hi[j] } }).sum::<f64>() - (0..m).map(|i| s.b[i] * y[i]).sum::<f64>();
        pres / (1.0 + norm(&s.b)) + (pobj - dobj).abs() / (1.0 + pobj.abs() + dobj.abs())
    };
    let unscale = |x: &[f64], y: &[f64]| -> (Vec<f64>, Vec<f64>) { ((0..n).map(|j| x[j] * s.dc[j]).collect(), (0..m).map(|i| y[i] * s.dr[i]).collect()) };
    let mut k = 0usize;
    while k < opts.max_iters {
        // one step, adaptive or constant
        loop {
            let tau = eta / omega;
            let sigma = eta * omega;
            for j in 0..n {
                xn[j] = proj_x(j, x[j] - tau * round(s.c[j] + atx[j]));
            }
            s.a.ax(&xn, &mut ax_new);
            for i in 0..m {
                yn[i] = proj_y(i, y[i] + sigma * round(2.0 * ax_new[i] - ax[i] - s.b[i]));
            }
            if !adaptive {
                break;
            }
            // Δx, Δy and ΔyᵀÃΔx without fresh allocations: ÃΔx = Ãxₙ − Ãx
            let mut dx2 = 0.0;
            for j in 0..n {
                dx2 += (xn[j] - x[j]).powi(2);
            }
            let mut dy2 = 0.0;
            let mut inter = 0.0;
            for i in 0..m {
                let dy = yn[i] - y[i];
                dy2 += dy * dy;
                adx[i] = ax_new[i] - ax[i];
                inter += dy * adx[i];
            }
            let inter = inter.abs();
            let movement = 0.5 * omega * dx2 + 0.5 / omega * dy2;
            let eta_max = if inter > 0.0 { movement / inter } else { f64::INFINITY };
            // PDLP's rule with its iteration counter starting at 1 (k + 2 here), so the first
            // shrink factor 1 − 2^-0.3 is positive
            let kk = (k + 2) as f64;
            let eta_next = ((1.0 - kk.powf(-0.3)) * eta_max).min((1.0 + kk.powf(-0.6)) * eta);
            if eta <= eta_max {
                eta = eta_next;
                break;
            }
            eta = eta_next;
        }
        std::mem::swap(&mut x, &mut xn);
        std::mem::swap(&mut y, &mut yn);
        std::mem::swap(&mut ax, &mut ax_new);
        s.a.aty(&y, &mut atx);
        k += 1;
        since_restart += 1;
        if fixed.is_some() {
            for j in 0..n {
                x_sum[j] += x[j];
            }
            for i in 0..m {
                y_sum[i] += y[i];
            }
            let inv = 1.0 / since_restart as f64;
            for j in 0..n {
                x_avg[j] = proj_x(j, x_sum[j] * inv);
            }
            for i in 0..m {
                y_avg[i] = proj_y(i, y_sum[i] * inv);
            }
        } else {
            w_sum += eta;
            let f = eta / w_sum;
            for j in 0..n {
                x_avg[j] += f * (x[j] - x_avg[j]);
            }
            for i in 0..m {
                y_avg[i] += f * (y[i] - y_avg[i]);
            }
        }
        // certificate attempts on the current and the average iterate
        if k % opts.check_every == 0 {
            for (xs, ys) in [(&x, &y), (&x_avg, &y_avg)] {
                let (xo, yo) = unscale(xs, ys);
                if !float_gap_ok(true_lp, &xo, &yo, gap) {
                    screened_out += 1;
                    continue;
                }
                attempts += 1;
                // polishing usually rescues a point the exact repair alone would push out of
                // its box, but it can also break an inequality row the repair would have kept;
                // try the polished point first and the unpolished one second
                for polish in [true, false] {
                    match extract_with(true_lp, &xo, &yo, opts.cert_bits, polish) {
                        Ok(cert) => match cert.check(true_lp, gap) {
                            Ok(_) => {
                                let cert_bits = cert.max_bits();
                                return Ok(PdhgResult { iterations: k, certificate: cert, cert_bits, restarts, extraction_attempts: attempts });
                            }
                            Err(e) => last_refusal = Some(Refusal::Check(e)),
                        },
                        Err(e) => last_refusal = Some(Refusal::Extract(e)),
                    }
                }
            }
        }
        if restarts_on && k % EVAL_EVERY == 0 {
            let restart_now;
            let (use_avg, kc);
            if fixed.is_some() {
                // public schedule: restart to the average at doubling intervals
                use_avg = true;
                kc = 0.0;
                restart_now = since_restart.is_power_of_two() && since_restart >= 2 * EVAL_EVERY;
            } else {
                let kcur = kkt(&x, &y);
                let kav = kkt(&x_avg, &y_avg);
                use_avg = kav < kcur;
                kc = kav.min(kcur);
                restart_now = kc <= 0.2 * kkt_last || (kc <= 0.8 * kkt_last && kc > kkt_prev_cand) || since_restart as f64 >= 0.36 * k as f64;
                kkt_prev_cand = kc;
            }
            if restart_now {
                if use_avg {
                    x.clone_from(&x_avg);
                    y.clone_from(&y_avg);
                    s.a.ax(&x, &mut ax);
                    s.a.aty(&y, &mut atx);
                }
                if weights_on {
                    let dxn = (0..n).map(|j| (x[j] - x_last[j]).powi(2)).sum::<f64>().sqrt();
                    let dyn_ = (0..m).map(|i| (y[i] - y_last[i]).powi(2)).sum::<f64>().sqrt();
                    if dxn > 1e-10 && dyn_ > 1e-10 {
                        omega = (0.5 * (dyn_ / dxn).ln() + 0.5 * omega.ln()).exp();
                    }
                }
                x_last.clone_from(&x);
                y_last.clone_from(&y);
                x_avg.clone_from(&x);
                y_avg.clone_from(&y);
                x_sum.iter_mut().for_each(|v| *v = 0.0);
                y_sum.iter_mut().for_each(|v| *v = 0.0);
                w_sum = 0.0;
                kkt_last = if fixed.is_some() { f64::INFINITY } else { kc };
                kkt_prev_cand = f64::INFINITY;
                since_restart = 0;
                restarts += 1;
            }
        }
    }
    // formatted once here: a refused gap carries rationals of hundreds of bits
    let last_refusal = last_refusal.map(|r| match r {
        Refusal::Extract(e) => format!("{e:?}"),
        Refusal::Check(e) => format!("{e:?}"),
    });
    Err(PdhgError::NoCertificateWithin { iters: opts.max_iters, screened_out, attempts, last_refusal })
}

/// A float estimate of the certified gap, to skip exact extraction on hopeless iterates.
fn float_gap_ok(lp: &Lp, x: &[f64], y: &[f64], gap: &GapBound) -> bool {
    let n = lp.vars();
    let mut r: Vec<f64> = lp.c.iter().map(to_f64).collect();
    let mut by = 0.0;
    for (i, row) in lp.rows.iter().enumerate() {
        let yi = if row.sense == Sense::Le { y[i].max(0.0) } else { y[i] };
        by += to_f64(&row.rhs) * yi;
        for (j, a) in &row.coeffs {
            r[*j] += to_f64(a) * yi;
        }
    }
    let d: f64 = (0..n).map(|j| if r[j] > 0.0 { r[j] * to_f64(&lp.lo[j]) } else { r[j] * to_f64(&lp.hi[j]) }).sum::<f64>() - by;
    let p: f64 = (0..n).map(|j| to_f64(&lp.c[j]) * x[j]).sum();
    let slack = 1.0 + 1e-6;
    match gap {
        GapBound::Absolute(t) => p - d <= to_f64(t) * slack,
        GapBound::Relative(rho) => p - d <= to_f64(rho) * p.abs().min(d.abs()) * slack,
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum ExtractError {
    NonFinite,
    /// The equality rows have no well-conditioned basic set at this point.
    NoRepairBasis,
    Singular,
}

/// Round `(x, y)` to dyadics with `bits` fractional bits and repair the equality rows exactly.
/// The result still has to pass [`LpCertificate::check`]; this does not check it.
pub fn extract(lp: &Lp, x: &[f64], y: &[f64], bits: u32) -> Result<LpCertificate, ExtractError> {
    extract_with(lp, x, y, bits, true)
}

enum Refusal {
    Extract(ExtractError),
    Check(super::lp::CertError),
}

/// [`extract`], with the equality polish switchable.
pub fn extract_with(lp: &Lp, x: &[f64], y: &[f64], bits: u32, polish: bool) -> Result<LpCertificate, ExtractError> {
    let n = lp.vars();
    let y: Vec<Q> = lp
        .rows
        .iter()
        .zip(y)
        .map(|(row, &v)| {
            let v = if row.sense == Sense::Le { v.max(0.0) } else { v };
            dyadic(v, bits).ok_or(ExtractError::NonFinite)
        })
        .collect::<Result<_, _>>()?;
    let x = if polish { polish_equalities(lp, x) } else { x.to_vec() };
    let x = &x[..];
    let mut xq: Vec<Q> = (0..n)
        .map(|j| {
            let v = dyadic(x[j], bits).ok_or(ExtractError::NonFinite)?;
            Ok(v.clamp(lp.lo[j].clone(), lp.hi[j].clone()))
        })
        .collect::<Result<_, _>>()?;
    let eq: Vec<usize> = (0..lp.rows.len()).filter(|&i| lp.rows[i].sense == Sense::Eq).collect();
    if !eq.is_empty() {
        let (rows, cols) = repair_basis(lp, &eq, x).ok_or(ExtractError::NoRepairBasis)?;
        let scales = lp.row_scales();
        let colpos: std::collections::HashMap<usize, usize> = cols.iter().enumerate().map(|(k, &j)| (j, k)).collect();
        let mut mat = vec![vec![BigInt::zero(); cols.len()]; rows.len()];
        let mut rhs = Vec::with_capacity(rows.len());
        for (r, &i) in rows.iter().enumerate() {
            let sc = Q::from_integer(scales[i].clone());
            let mut b = &lp.rows[i].rhs * &sc;
            for (j, a) in &lp.rows[i].coeffs {
                let a = a * &sc;
                match colpos.get(j) {
                    Some(&k) => mat[r][k] = a.to_integer(),
                    None => b -= &a * &xq[*j],
                }
            }
            rhs.push(b);
        }
        let (sol, _) = exact::solve(&mat, &rhs).ok_or(ExtractError::Singular)?;
        for (k, &j) in cols.iter().enumerate() {
            xq[j] = sol[k].clone();
        }
    }
    Ok(LpCertificate { x: xq, y })
}

/// Feasibility polishing of the equality rows in `f64`: the correction `Δx` of least
/// room-weighted norm `Σ Δx_j² / ρ_j²` with `A_E Δx = b_E − A_E x`, where `ρ_j` is the distance
/// from `x_j` to the nearer bound of the true box. Variables at a bound do not move, and the
/// residual is spread over every variable in proportion to its room, instead of landing on
/// the few basic columns of the exact repair. Up to two passes, clamped to the box after each,
/// each kept only if it adds no inequality violation. The exact repair that follows then only corrects float rounding.
fn polish_equalities(lp: &Lp, x: &[f64]) -> Vec<f64> {
    let n = lp.vars();
    let eq: Vec<usize> = (0..lp.rows.len()).filter(|&i| lp.rows[i].sense == Sense::Eq).collect();
    let me = eq.len();
    let lo: Vec<f64> = lp.lo.iter().map(to_f64).collect();
    let hi: Vec<f64> = lp.hi.iter().map(to_f64).collect();
    let mut x: Vec<f64> = (0..n).map(|j| x[j].clamp(lo[j], hi[j])).collect();
    if me == 0 {
        return x;
    }
    let rows: Vec<Vec<(usize, f64)>> = eq.iter().map(|&i| lp.rows[i].coeffs.iter().map(|(j, a)| (*j, to_f64(a))).collect()).collect();
    let rhs: Vec<f64> = eq.iter().map(|&i| to_f64(&lp.rows[i].rhs)).collect();
    // a pass is kept only if it adds no inequality violation. A pass may raise the equality
    // residual after clamping; requiring it to fall lost certificates the exact repair would
    // have reached (50-bus seed 0, fixed point), and the caller falls back to the unpolished
    // point anyway
    let le: Vec<(Vec<(usize, f64)>, f64)> = lp
        .rows
        .iter()
        .filter(|r| r.sense == Sense::Le)
        .map(|r| (r.coeffs.iter().map(|(j, a)| (*j, to_f64(a))).collect(), to_f64(&r.rhs)))
        .collect();
    let le_viol = |x: &[f64]| -> f64 { le.iter().map(|(r, b)| (r.iter().map(|&(j, a)| a * x[j]).sum::<f64>() - b).max(0.0)).sum() };
    for _ in 0..2 {
        let w: Vec<f64> = (0..n).map(|j| (x[j] - lo[j]).min(hi[j] - x[j]).max(0.0).powi(2)).collect();
        let r: Vec<f64> = (0..me).map(|k| rhs[k] - rows[k].iter().map(|&(j, a)| a * x[j]).sum::<f64>()).collect();
        // M = A_E W A_Eᵀ, dense me × me
        let mut mm = vec![0.0; me * me];
        let mut colrows: Vec<Vec<(usize, f64)>> = vec![Vec::new(); n];
        for (k, row) in rows.iter().enumerate() {
            for &(j, a) in row {
                colrows[j].push((k, a));
            }
        }
        for j in 0..n {
            if w[j] == 0.0 {
                continue;
            }
            for &(k1, a1) in &colrows[j] {
                for &(k2, a2) in &colrows[j] {
                    mm[k1 * me + k2] += a1 * w[j] * a2;
                }
            }
        }
        let tr: f64 = (0..me).map(|k| mm[k * me + k]).sum::<f64>() / me as f64;
        for k in 0..me {
            mm[k * me + k] += 1e-12 * tr.max(1e-300);
        }
        let Some(z) = dense_solve(mm, r, me) else { return x };
        let mut next = x.clone();
        for j in 0..n {
            if w[j] > 0.0 {
                let d: f64 = colrows[j].iter().map(|&(k, a)| a * z[k]).sum();
                next[j] = (x[j] + w[j] * d).clamp(lo[j], hi[j]);
            }
        }
        if !next.iter().all(|v| v.is_finite()) || le_viol(&next) > le_viol(&x) {
            return x;
        }
        x = next;
    }
    x
}

fn dense_solve(mut a: Vec<f64>, mut b: Vec<f64>, m: usize) -> Option<Vec<f64>> {
    for k in 0..m {
        let piv = (k..m).max_by(|&p, &q| a[p * m + k].abs().total_cmp(&a[q * m + k].abs()))?;
        if a[piv * m + k] == 0.0 {
            return None;
        }
        if piv != k {
            for j in 0..m {
                a.swap(k * m + j, piv * m + j);
            }
            b.swap(k, piv);
        }
        for i in k + 1..m {
            let f = a[i * m + k] / a[k * m + k];
            if f != 0.0 {
                for j in k..m {
                    a[i * m + j] -= f * a[k * m + j];
                }
                b[i] -= f * b[k];
            }
        }
    }
    let mut x = vec![0.0; m];
    for i in (0..m).rev() {
        let s: f64 = (i + 1..m).map(|j| a[i * m + j] * x[j]).sum();
        x[i] = (b[i] - s) / a[i * m + i];
    }
    x.iter().all(|v| v.is_finite()).then_some(x)
}

/// Independent equality rows and as many columns, chosen greedily by float elimination with a
/// pivot score favouring columns far from their bounds (so the exact correction stays inside).
fn repair_basis(lp: &Lp, eq: &[usize], x: &[f64]) -> Option<(Vec<usize>, Vec<usize>)> {
    let n = lp.vars();
    let room: Vec<f64> = (0..n)
        .map(|j| {
            let (lo, hi) = (to_f64(&lp.lo[j]), to_f64(&lp.hi[j]));
            let w = hi - lo;
            if w <= 0.0 { 0.0 } else { ((x[j] - lo).min(hi - x[j]) / w).max(0.0) }
        })
        .collect();
    let mut dense: Vec<Vec<f64>> = eq
        .iter()
        .map(|&i| {
            let mut v = vec![0.0; n];
            for (j, a) in &lp.rows[i].coeffs {
                v[*j] += to_f64(a);
            }
            v
        })
        .collect();
    let mut used = vec![false; n];
    let (mut rows, mut cols) = (Vec::new(), Vec::new());
    for r in 0..dense.len() {
        let rmax = dense[r].iter().map(|v| v.abs()).fold(0.0, f64::max);
        if rmax < 1e-9 {
            continue; // dependent on earlier rows; checked exactly by the certificate
        }
        let pick = (0..n)
            .filter(|&j| !used[j] && room[j] > 0.0 && dense[r][j].abs() > 1e-6 * rmax)
            .max_by(|&a, &b| {
                let sa = room[a] * (dense[r][a].abs() / rmax).sqrt();
                let sb = room[b] * (dense[r][b].abs() / rmax).sqrt();
                sa.total_cmp(&sb)
            })?;
        used[pick] = true;
        rows.push(eq[r]);
        cols.push(pick);
        let p = dense[r][pick];
        let pivot_row = dense[r].clone();
        for rr in dense.iter_mut().skip(r + 1) {
            let f = rr[pick] / p;
            if f != 0.0 {
                for j in 0..n {
                    rr[j] -= f * pivot_row[j];
                }
            }
        }
    }
    Some((rows, cols))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::optcert::dcopf::{BUS50, DcOpf};
    use crate::optcert::lp::{q, q_frac};
    use crate::optcert::simplex;

    fn lines_only(net: &DcOpf) -> impl Fn(usize) -> bool + '_ {
        move |j| j >= net.units.len()
    }

    #[test]
    fn pdhg_certificate_brackets_the_exact_optimum_on_the_fifty_bus_step() {
        let net = DcOpf::generate(BUS50, 1).step();
        let lp = net.lp();
        let tight = lp.tightened(&q_frac(1, 500), lines_only(&net), &q(0)).unwrap();
        let gap = GapBound::Relative(q_frac(1, 200));
        let r = solve(&lp, &tight, &gap, &Options::default(), None).unwrap();
        let v = r.certificate.check(&lp, &gap).unwrap();
        let opt = simplex::solve(&lp, None, 5000).unwrap();
        let o = lp.objective(&opt.certificate.x);
        // the certified bracket contains the exact optimum
        assert!(v.dual <= o && o <= v.primal);
    }

    #[test]
    fn polish_keeps_a_point_it_would_make_worse() {
        use crate::optcert::lp::{Lp, Row};
        // Grok's counterexample: x + y = 1, x <= 1/4, from (0.2, 0.2) one pass lands on
        // (0.5, 0.5), which breaks the inequality; that pass must be refused
        let lp = Lp {
            c: vec![q(0), q(0)],
            lo: vec![q(0), q(0)],
            hi: vec![q(1), q(1)],
            rows: vec![
                Row { coeffs: vec![(0, q(1)), (1, q(1))], sense: Sense::Eq, rhs: q(1) },
                Row { coeffs: vec![(0, q(1))], sense: Sense::Le, rhs: q_frac(1, 4) },
            ],
        };
        let p = polish_equalities(&lp, &[0.2, 0.2]);
        assert!(p[0] <= 0.25, "{p:?}");
        // and extraction with either polish setting yields a feasible certificate here
        let c = extract_with(&lp, &[0.2, 0.2], &[0.0, 0.0], 24, false).unwrap();
        assert!(c.check(&lp, &GapBound::Absolute(q(1))).is_ok());
    }
}
