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
//! **Fixed-point variant** ([`Arith::Fixed`]): iterates are integers at per-coordinate public
//! scales (`2^frac_bits` times the power-of-two preconditioned value), the step is constant
//! (`η = 0.95/‖Ã‖₂`), restarts happen on a fixed public schedule to the average, and every
//! product is rounded back to the scale. This is the arithmetic a 3PC would run on shares; a
//! data-independent schedule means no secret-dependent branch.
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
    pub initial_primal_weight: f64,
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
            initial_primal_weight: 1.0,
            max_iters: 20_000,
            check_every: 16,
            cert_bits: 24,
        }
    }
}

impl Lp {
    /// The same LP with every box `[lo, hi]` of a variable selected by `which` shrunk to
    /// `[lo + δw, hi − δw]` (`w` the width), and every inequality right-hand side lowered by
    /// `row_delta`. A point of the tightened LP is a point of this one.
    pub fn tightened(&self, delta: &Q, which: impl Fn(usize) -> bool, row_delta: &Q) -> Lp {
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
        t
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
    /// No iterate up to `max_iters` gave a certificate passing the exact check.
    NoCertificateWithin(usize),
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
    let norm_a = spectral_norm(&s.a, n, m).max(1e-12);
    let adaptive = opts.adaptive_step && fixed.is_none();
    let restarts_on = opts.restarts;
    let weights_on = opts.primal_weight_updates && fixed.is_none();
    let mut eta = 0.95 / norm_a;
    if fixed.is_some() {
        // a public power-of-two step at or below 0.95/‖Ã‖
        eta = f64::powi(2.0, eta.log2().floor() as i32);
    }
    let mut omega = opts.initial_primal_weight;
    let (mut x_avg, mut y_avg) = (x.clone(), y.clone());
    let mut w_sum = 0.0;
    let (mut x_last, mut y_last) = (x.clone(), y.clone());
    let mut kkt_last = f64::INFINITY;
    let mut kkt_prev_cand = f64::INFINITY;
    let mut since_restart = 0usize;
    let mut restarts = 0usize;
    let mut attempts = 0usize;
    let mut atx = vec![0.0; n];
    let mut ax = vec![0.0; m];
    let mut ax_new = vec![0.0; m];
    s.a.aty(&y, &mut atx);
    s.a.ax(&x, &mut ax);
    // the KKT error of a scaled point: primal residual and |gap| relative to the data
    let kkt = |x: &[f64], y: &[f64]| -> f64 {
        let mut axv = vec![0.0; m];
        s.a.ax(x, &mut axv);
        let pres: f64 = (0..m).map(|i| { let r = axv[i] - s.b[i]; if s.le[i] { r.max(0.0) } else { r } }).map(|r| r * r).sum::<f64>().sqrt();
        let mut aty = vec![0.0; n];
        s.a.aty(y, &mut aty);
        let pobj: f64 = (0..n).map(|j| s.c[j] * x[j]).sum();
        let dobj: f64 = (0..n).map(|j| { let r = s.c[j] + aty[j]; if r > 0.0 { r * s.lo[j] } else { r * s.hi[j] } }).sum::<f64>() - (0..m).map(|i| s.b[i] * y[i]).sum::<f64>();
        pres / (1.0 + norm(&s.b)) + (pobj - dobj).abs() / (1.0 + pobj.abs() + dobj.abs())
    };
    let unscale = |x: &[f64], y: &[f64]| -> (Vec<f64>, Vec<f64>) { ((0..n).map(|j| x[j] * s.dc[j]).collect(), (0..m).map(|i| y[i] * s.dr[i]).collect()) };
    let mut k = 0usize;
    while k < opts.max_iters {
        // one step, adaptive or constant
        let (mut xn, mut yn);
        loop {
            let tau = eta / omega;
            let sigma = eta * omega;
            xn = (0..n).map(|j| proj_x(j, x[j] - tau * round(s.c[j] + atx[j]))).collect::<Vec<f64>>();
            s.a.ax(&xn, &mut ax_new);
            yn = (0..m).map(|i| proj_y(i, y[i] + sigma * round(2.0 * ax_new[i] - ax[i] - s.b[i]))).collect::<Vec<f64>>();
            if !adaptive {
                break;
            }
            let dx: Vec<f64> = (0..n).map(|j| xn[j] - x[j]).collect();
            let dy: Vec<f64> = (0..m).map(|i| yn[i] - y[i]).collect();
            let mut adx = vec![0.0; m];
            s.a.ax(&dx, &mut adx);
            let inter = (0..m).map(|i| dy[i] * adx[i]).sum::<f64>().abs();
            let movement = 0.5 * omega * dx.iter().map(|v| v * v).sum::<f64>() + 0.5 / omega * dy.iter().map(|v| v * v).sum::<f64>();
            let eta_max = if inter > 0.0 { movement / inter } else { f64::INFINITY };
            let kk = (k + 1) as f64;
            let eta_next = (1.0 - kk.powf(-0.3)) * eta_max;
            let eta_next = eta_next.min((1.0 + kk.powf(-0.6)) * eta);
            if eta <= eta_max {
                eta = eta_next;
                break;
            }
            eta = eta_next;
        }
        x = xn;
        y = yn;
        std::mem::swap(&mut ax, &mut ax_new);
        s.a.aty(&y, &mut atx);
        k += 1;
        since_restart += 1;
        // running average weighted by the step
        w_sum += eta;
        let f = eta / w_sum;
        for j in 0..n {
            x_avg[j] += f * (x[j] - x_avg[j]);
        }
        for i in 0..m {
            y_avg[i] += f * (y[i] - y_avg[i]);
        }
        // certificate attempts on the current and the average iterate
        if k % opts.check_every == 0 {
            for (xs, ys) in [(&x, &y), (&x_avg, &y_avg)] {
                let (xo, yo) = unscale(xs, ys);
                if !float_gap_ok(true_lp, &xo, &yo, gap) {
                    continue;
                }
                attempts += 1;
                if let Ok(cert) = extract(true_lp, &xo, &yo, opts.cert_bits) {
                    if cert.check(true_lp, gap).is_ok() {
                        let cert_bits = cert.max_bits();
                        return Ok(PdhgResult { iterations: k, certificate: cert, cert_bits, restarts, extraction_attempts: attempts });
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
                    if fixed.is_some() {
                        x.iter_mut().enumerate().for_each(|(j, v)| *v = proj_x(j, *v));
                        y.iter_mut().enumerate().for_each(|(i, v)| *v = proj_y(i, *v));
                    }
                    s.a.ax(&x, &mut ax);
                    s.a.aty(&y, &mut atx);
                }
                if weights_on {
                    let dxn = norm(&(0..n).map(|j| x[j] - x_last[j]).collect::<Vec<_>>());
                    let dyn_ = norm(&(0..m).map(|i| y[i] - y_last[i]).collect::<Vec<_>>());
                    if dxn > 1e-10 && dyn_ > 1e-10 {
                        omega = (0.5 * (dyn_ / dxn).ln() + 0.5 * omega.ln()).exp();
                    }
                }
                x_last.clone_from(&x);
                y_last.clone_from(&y);
                x_avg.clone_from(&x);
                y_avg.clone_from(&y);
                w_sum = 0.0;
                kkt_last = if fixed.is_some() { f64::INFINITY } else { kc };
                kkt_prev_cand = f64::INFINITY;
                since_restart = 0;
                restarts += 1;
            }
        }
    }
    Err(PdhgError::NoCertificateWithin(opts.max_iters))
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
        GapBound::Relative(rho) => p - d <= to_f64(rho) * d.abs() * slack,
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
    fn pdhg_certifies_half_a_percent_on_the_fifty_bus_step() {
        let net = DcOpf::generate(BUS50, 0).step();
        let lp = net.lp();
        let tight = lp.tightened(&q_frac(1, 200), lines_only(&net), &q(0));
        let gap = GapBound::Relative(q_frac(1, 200));
        let r = solve(&lp, &tight, &gap, &Options::default(), None).unwrap();
        let v = r.certificate.check(&lp, &gap).unwrap();
        let opt = simplex::solve(&lp, None, 5000).unwrap();
        let o = lp.objective(&opt.certificate.x);
        // the certified bracket contains the exact optimum
        assert!(v.dual <= o && o <= v.primal);
    }
}
