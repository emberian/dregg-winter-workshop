//! Bounded-variable dual simplex, warm-startable, with an exact final step.
//!
//! Every variable of an [`Lp`] is boxed, and each row gets a slack: `aᵢx + sᵢ = bᵢ` with
//! `sᵢ ∈ [0, Sᵢ]` for an inequality (`Sᵢ = bᵢ − min_box aᵢx`, implied by the box) and `sᵢ = 0`
//! for an equality. With every variable boxed, any basis is dual feasible once each nonbasic
//! variable sits at the bound its reduced cost points to, so the dual simplex starts from any
//! basis: the all-slack basis (cold) or the optimal basis of a neighbouring instance (warm).
//!
//! Pivoting runs in `f64` with a dense explicit `B⁻¹` (eta updates, refactorized every
//! [`REFACTOR_EVERY`] pivots) and a public pivot cap: hitting it is [`SimplexError::PivotCap`],
//! never a silent partial answer. The final basis is then made exact: the vertex
//! `x_B = B⁻¹(b − N x_N)` and the duals `Bᵀπ = c_B` are solved over the rationals by
//! [`super::exact::solve`], and the result is an [`LpCertificate`] that must pass the exact
//! check with gap `0`. A basis that float pivoting wrongly believes optimal shows up as a
//! failed exact check ([`SimplexError::NotExactlyOptimal`]), not as a wrong answer.
//!
//! Degenerate pivots can cycle under the largest-violation rule. After
//! [`BLAND_AFTER_PER_VAR`]` · (n + m)` pivots both choices switch to smallest index (Bland's
//! rule; with the Harris tolerance the entering choice is smallest index among near-minimal
//! ratios, so the no-cycling guarantee is the exact-arithmetic one only approximately).

use super::exact;
use super::lp::{CertError, GapBound, Lp, LpCertificate, Q, Sense, to_f64};
use num_bigint::BigInt;
use num_traits::{Signed, Zero};

pub const REFACTOR_EVERY: usize = 64;
/// Pivots per variable after which the pivot rules switch to Bland's (anti-cycling).
pub const BLAND_AFTER_PER_VAR: usize = 4;
const PRIMAL_TOL: f64 = 1e-9;
const PIVOT_TOL: f64 = 1e-9;
const DUAL_TOL: f64 = 1e-9;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    Basic,
    AtLo,
    AtHi,
}

/// A basis over the `n` structural variables followed by the `m` slacks.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Basis {
    pub status: Vec<Status>,
    pub basic: Vec<usize>,
}

impl Basis {
    pub fn slack(n: usize, m: usize) -> Self {
        let mut status = vec![Status::AtLo; n];
        status.extend(std::iter::repeat_n(Status::Basic, m));
        Self { status, basic: (n..n + m).collect() }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum SimplexError {
    /// The rows contradict the box (a slack would need a negative upper bound).
    RowInfeasibleOnBox(usize),
    /// The dual ray: no entering variable for an infeasible basic row.
    Infeasible,
    PivotCap { pivots: usize },
    /// The warm basis is singular or has the wrong size.
    BadBasis,
    /// The basis matrix is singular over the rationals (float pivoting accepted a pivot it
    /// should not have).
    SingularExact,
    NotExactlyOptimal(CertError),
}

#[derive(Clone, Debug)]
pub struct SimplexResult {
    pub basis: Basis,
    pub pivots: usize,
    pub certificate: LpCertificate,
    /// Largest bit size in the exact vertex and duals.
    pub cert_bits: u64,
    pub lifting_steps: usize,
}

struct Std {
    n: usize,
    m: usize,
    /// sparse columns of `[A | I]`
    cols: Vec<Vec<(usize, f64)>>,
    lo: Vec<f64>,
    hi: Vec<f64>,
    c: Vec<f64>,
    b: Vec<f64>,
}

fn standard_form(lp: &Lp) -> Result<(Std, Vec<Q>), SimplexError> {
    let (n, m) = (lp.vars(), lp.rows.len());
    let mut cols = vec![Vec::new(); n + m];
    let mut slack_hi = Vec::with_capacity(m);
    for (i, row) in lp.rows.iter().enumerate() {
        for (j, a) in &row.coeffs {
            cols[*j].push((i, to_f64(a)));
        }
        cols[n + i].push((i, 1.0));
        let s = match row.sense {
            Sense::Eq => Q::zero(),
            Sense::Le => {
                let min_ax = row.coeffs.iter().fold(Q::zero(), |acc, (j, a)| acc + if a.is_positive() { a * &lp.lo[*j] } else { a * &lp.hi[*j] });
                &row.rhs - min_ax
            }
        };
        if s.is_negative() {
            return Err(SimplexError::RowInfeasibleOnBox(i));
        }
        slack_hi.push(s);
    }
    let lo = lp.lo.iter().map(to_f64).chain(std::iter::repeat_n(0.0, m)).collect();
    let hi = lp.hi.iter().chain(&slack_hi).map(to_f64).collect();
    let c = lp.c.iter().map(to_f64).chain(std::iter::repeat_n(0.0, m)).collect();
    let b = lp.rows.iter().map(|r| to_f64(&r.rhs)).collect();
    Ok((Std { n, m, cols, lo, hi, c, b }, slack_hi))
}

/// Dense inverse by Gauss–Jordan with partial pivoting; `None` if singular.
fn invert(cols: &[Vec<(usize, f64)>], basic: &[usize], m: usize) -> Option<Vec<f64>> {
    let mut a = vec![0.0; m * m];
    for (k, &j) in basic.iter().enumerate() {
        for &(i, v) in &cols[j] {
            a[i * m + k] = v;
        }
    }
    let mut inv = vec![0.0; m * m];
    for i in 0..m {
        inv[i * m + i] = 1.0;
    }
    for k in 0..m {
        let piv = (k..m).max_by(|&x, &y| a[x * m + k].abs().total_cmp(&a[y * m + k].abs()))?;
        if a[piv * m + k].abs() < 1e-12 {
            return None;
        }
        if piv != k {
            for j in 0..m {
                a.swap(k * m + j, piv * m + j);
                inv.swap(k * m + j, piv * m + j);
            }
        }
        let d = 1.0 / a[k * m + k];
        for j in 0..m {
            a[k * m + j] *= d;
            inv[k * m + j] *= d;
        }
        for i in 0..m {
            if i == k {
                continue;
            }
            let f = a[i * m + k];
            if f == 0.0 {
                continue;
            }
            for j in 0..m {
                a[i * m + j] -= f * a[k * m + j];
                inv[i * m + j] -= f * inv[k * m + j];
            }
        }
    }
    Some(inv)
}

/// Solve `lp` by the bounded dual simplex from `warm` (or the slack basis), at most `cap` pivots,
/// and make the final basis exact.
pub fn solve(lp: &Lp, warm: Option<&Basis>, cap: usize) -> Result<SimplexResult, SimplexError> {
    // Float pivoting, then the exact step. The exact reduced costs can disagree in sign with
    // float ones that were within tolerance of zero; the exact step then moves those nonbasics
    // to the bound their exact reduced cost points to, and if that leaves the basic solution
    // out of its box, float pivoting resumes from the corrected basis. A few rounds suffice in
    // practice; the last refusal is returned, never a partial answer.
    let mut start = warm.cloned();
    let mut pivots = 0;
    let mut last = None;
    for _ in 0..EXACT_ROUNDS {
        let (basis, p, slack_hi) = match pivot(lp, start.as_ref(), cap.saturating_sub(pivots)) {
            Ok(r) => r,
            // the cap is over all rounds, and so is the count it reports
            Err(SimplexError::PivotCap { pivots: here }) => return Err(SimplexError::PivotCap { pivots: pivots + here }),
            Err(e) => return Err(e),
        };
        pivots += p;
        let (certificate, corrected, cert_bits, lifting_steps) = exact_vertex(lp, &basis, &slack_hi)?;
        match certificate.check(lp, &GapBound::Absolute(Q::zero())) {
            Ok(_) => return Ok(SimplexResult { basis: corrected, pivots, certificate, cert_bits, lifting_steps }),
            Err(e) => {
                if corrected == basis {
                    return Err(SimplexError::NotExactlyOptimal(e));
                }
                last = Some(e);
                start = Some(corrected);
            }
        }
    }
    Err(SimplexError::NotExactlyOptimal(last.expect("at least one round")))
}

/// Rounds of float pivoting followed by an exact correction before [`solve`] gives up.
pub const EXACT_ROUNDS: usize = 4;

/// The float pivoting phase alone: the basis the dual simplex stops at and its pivot count.
/// Its optimality is a floating-point belief until [`solve`] makes it exact.
pub fn solve_float(lp: &Lp, warm: Option<&Basis>, cap: usize) -> Result<(Basis, usize), SimplexError> {
    pivot(lp, warm, cap).map(|(b, p, _)| (b, p))
}

fn pivot(lp: &Lp, warm: Option<&Basis>, cap: usize) -> Result<(Basis, usize, Vec<Q>), SimplexError> {
    lp.validate().map_err(|_| SimplexError::BadBasis)?;
    let (s, slack_hi) = standard_form(lp)?;
    let (n, m) = (s.n, s.m);
    let mut basis = warm.cloned().unwrap_or_else(|| Basis::slack(n, m));
    let mut seen = vec![false; n + m];
    let well_formed = basis.status.len() == n + m
        && basis.basic.len() == m
        && basis.basic.iter().all(|&j| j < n + m && !std::mem::replace(&mut seen[j], true))
        && (0..n + m).all(|j| seen[j] == (basis.status[j] == Status::Basic));
    if !well_formed {
        return Err(SimplexError::BadBasis);
    }
    let mut binv = invert(&s.cols, &basis.basic, m).ok_or(SimplexError::BadBasis)?;
    let mut pivots = 0usize;
    let mut since_refactor = 0usize;
    let fixed = |j: usize| s.lo[j] == s.hi[j];
    let bland_after = BLAND_AFTER_PER_VAR * (n + m);
    loop {
        // duals π = c_Bᵀ B⁻¹ and reduced costs; nonbasics move to their dual-feasible bound
        let mut pi = vec![0.0; m];
        for (k, &j) in basis.basic.iter().enumerate() {
            let cj = s.c[j];
            if cj != 0.0 {
                for i in 0..m {
                    pi[i] += cj * binv[k * m + i];
                }
            }
        }
        let d: Vec<f64> = (0..n + m).map(|j| s.c[j] - s.cols[j].iter().map(|&(i, v)| pi[i] * v).sum::<f64>()).collect();
        let mut xn = vec![0.0; n + m];
        for j in 0..n + m {
            match basis.status[j] {
                Status::Basic => {}
                _ => {
                    // move only on a reduced cost clearly of the other sign: flipping on ±1e-17
                    // noise moves x_N every iteration and can cycle forever
                    let st = if fixed(j) {
                        Status::AtLo
                    } else if d[j] < -DUAL_TOL {
                        Status::AtHi
                    } else if d[j] > DUAL_TOL {
                        Status::AtLo
                    } else {
                        basis.status[j]
                    };
                    basis.status[j] = st;
                    xn[j] = if st == Status::AtLo { s.lo[j] } else { s.hi[j] };
                }
            }
        }
        let mut rhs = s.b.clone();
        for j in 0..n + m {
            if basis.status[j] != Status::Basic && xn[j] != 0.0 {
                for &(i, v) in &s.cols[j] {
                    rhs[i] -= v * xn[j];
                }
            }
        }
        let xb: Vec<f64> = (0..m).map(|k| (0..m).map(|i| binv[k * m + i] * rhs[i]).sum()).collect();
        // leaving row: largest bound violation; after `bland_after` pivots, the infeasible basic
        // variable of smallest index (Bland's rule, which cannot cycle)
        let bland = pivots >= bland_after;
        let mut leave = None;
        let mut worst = 0.0;
        for (k, &j) in basis.basic.iter().enumerate() {
            let tol = PRIMAL_TOL * (1.0 + s.lo[j].abs().max(s.hi[j].abs()));
            let viol = if xb[k] < s.lo[j] - tol { s.lo[j] - xb[k] } else if xb[k] > s.hi[j] + tol { xb[k] - s.hi[j] } else { 0.0 };
            if viol <= 0.0 {
                continue;
            }
            let better = if bland { leave.is_none_or(|(kk, _): (usize, bool)| j < basis.basic[kk]) } else { viol > worst };
            if better {
                worst = viol;
                leave = Some((k, xb[k] < s.lo[j]));
            }
        }
        let Some((r, below)) = leave else { break };
        if pivots >= cap {
            return Err(SimplexError::PivotCap { pivots });
        }
        // row r of B⁻¹N and the ratio test (Harris: among ratios within the smallest
        // tolerance-relaxed ratio, the largest |α|)
        let alpha: Vec<f64> = (0..n + m)
            .map(|j| if basis.status[j] == Status::Basic { 0.0 } else { s.cols[j].iter().map(|&(i, v)| binv[r * m + i] * v).sum() })
            .collect();
        let eligible = |j: usize| -> bool {
            if basis.status[j] == Status::Basic || fixed(j) {
                return false;
            }
            let a = alpha[j];
            match (below, basis.status[j]) {
                (true, Status::AtLo) => a < -PIVOT_TOL,
                (true, Status::AtHi) => a > PIVOT_TOL,
                (false, Status::AtLo) => a > PIVOT_TOL,
                (false, Status::AtHi) => a < -PIVOT_TOL,
                _ => false,
            }
        };
        let cand: Vec<usize> = (0..n + m).filter(|&j| eligible(j)).collect();
        if cand.is_empty() {
            return Err(SimplexError::Infeasible);
        }
        let relaxed = cand.iter().map(|&j| (d[j].abs() + 1e-12) / alpha[j].abs()).fold(f64::INFINITY, f64::min);
        let q = *cand
            .iter()
            .filter(|&&j| d[j].abs() / alpha[j].abs() <= relaxed)
            .max_by(|&&x, &&y| if bland { y.cmp(&x) } else { alpha[x].abs().total_cmp(&alpha[y].abs()).then(y.cmp(&x)) })
            .expect("the minimizer is within the relaxed ratio");
        // pivot
        let leaving = basis.basic[r];
        basis.status[leaving] = if below { Status::AtLo } else { Status::AtHi };
        basis.status[q] = Status::Basic;
        basis.basic[r] = q;
        pivots += 1;
        since_refactor += 1;
        if since_refactor >= REFACTOR_EVERY {
            binv = invert(&s.cols, &basis.basic, m).ok_or(SimplexError::BadBasis)?;
            since_refactor = 0;
        } else {
            let u: Vec<f64> = (0..m).map(|k| s.cols[q].iter().map(|&(i, v)| binv[k * m + i] * v).sum()).collect();
            let ur = u[r];
            for i in 0..m {
                binv[r * m + i] /= ur;
            }
            for k in 0..m {
                if k != r && u[k] != 0.0 {
                    let f = u[k];
                    for i in 0..m {
                        binv[k * m + i] -= f * binv[r * m + i];
                    }
                }
            }
        }
    }
    Ok((basis, pivots, slack_hi))
}

/// The exact duals of `basis`, the nonbasic bounds their exact reduced costs point to, and the
/// exact vertex with the nonbasics there. Returns the certificate and the corrected basis.
fn exact_vertex(lp: &Lp, basis: &Basis, slack_hi: &[Q]) -> Result<(LpCertificate, Basis, u64, usize), SimplexError> {
    let (n, m) = (lp.vars(), lp.rows.len());
    let scales = lp.row_scales();
    let sq: Vec<Q> = scales.iter().map(|s| Q::from_integer(s.clone())).collect();
    // scaled integer columns of [A | I]: row i multiplied by scales[i]
    let mut cols: Vec<Vec<(usize, BigInt)>> = vec![Vec::new(); n + m];
    for (i, row) in lp.rows.iter().enumerate() {
        for (j, a) in &row.coeffs {
            cols[*j].push((i, (a * &sq[i]).to_integer()));
        }
        cols[n + i].push((i, scales[i].clone()));
    }
    let lo = |j: usize| if j < n { lp.lo[j].clone() } else { Q::zero() };
    let hi = |j: usize| if j < n { lp.hi[j].clone() } else { slack_hi[j - n].clone() };
    let cost = |j: usize| if j < n { lp.c[j].clone() } else { Q::zero() };
    let mut bmat = vec![vec![BigInt::zero(); m]; m];
    for (k, &j) in basis.basic.iter().enumerate() {
        for (i, v) in &cols[j] {
            bmat[*i][k] = v.clone();
        }
    }
    // duals first: Bᵀπ̃ = c_B, then the exact reduced costs d_j = c_j − π̃ᵀ(scaled column j)
    let bt: Vec<Vec<BigInt>> = (0..m).map(|k| (0..m).map(|i| bmat[i][k].clone()).collect()).collect();
    let cb: Vec<Q> = basis.basic.iter().map(|&j| cost(j)).collect();
    let (pit, st2) = exact::solve(&bt, &cb).ok_or(SimplexError::SingularExact)?;
    let mut corrected = basis.clone();
    for j in 0..n + m {
        if basis.status[j] == Status::Basic {
            continue;
        }
        let d = cols[j].iter().fold(cost(j), |acc, (i, v)| acc - &pit[*i] * Q::from_integer(v.clone()));
        corrected.status[j] = if lo(j) == hi(j) || d.is_positive() {
            Status::AtLo
        } else if d.is_negative() {
            Status::AtHi
        } else {
            basis.status[j]
        };
    }
    let mut xfull: Vec<Q> = (0..n + m)
        .map(|j| match corrected.status[j] {
            Status::AtHi => hi(j),
            _ => lo(j),
        })
        .collect();
    let mut rhs: Vec<Q> = lp.rows.iter().zip(&sq).map(|(r, s)| &r.rhs * s).collect();
    for j in 0..n + m {
        if corrected.status[j] != Status::Basic && !xfull[j].is_zero() {
            for (i, v) in &cols[j] {
                rhs[*i] -= Q::from_integer(v.clone()) * &xfull[j];
            }
        }
    }
    let (xb, st1) = exact::solve(&bmat, &rhs).ok_or(SimplexError::SingularExact)?;
    for (k, &j) in basis.basic.iter().enumerate() {
        xfull[j] = xb[k].clone();
    }
    // π for the unscaled rows is π̃ · scale; the certificate's y is −π, clipped to the sign the
    // row allows (a slack at its implied upper bound would ask for y < 0; the box absorbs the
    // clip and the exact gap check reports what it costs)
    let y: Vec<Q> = lp
        .rows
        .iter()
        .enumerate()
        .map(|(i, row)| {
            let yi = -(&pit[i] * &sq[i]);
            if row.sense == Sense::Le && yi.is_negative() { Q::zero() } else { yi }
        })
        .collect();
    let cert = LpCertificate { x: xfull[..n].to_vec(), y };
    let bits = st1.max_bits.max(st2.max_bits);
    Ok((cert, corrected, bits, st1.lifting_steps + st2.lifting_steps))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::optcert::lp::{Row, q, q_frac};

    fn small() -> Lp {
        Lp {
            c: vec![q(-1), q(-1)],
            lo: vec![q(0), q(0)],
            hi: vec![q(10), q(10)],
            rows: vec![
                Row { coeffs: vec![(0, q(1)), (1, q(2))], sense: Sense::Le, rhs: q(4) },
                Row { coeffs: vec![(0, q(3)), (1, q(1))], sense: Sense::Le, rhs: q(6) },
            ],
        }
    }

    #[test]
    fn cold_solve_reaches_the_exact_vertex() {
        let r = solve(&small(), None, 50).unwrap();
        assert_eq!(r.certificate.x, vec![q_frac(8, 5), q_frac(6, 5)]);
        assert_eq!(r.certificate.y, vec![q_frac(2, 5), q_frac(1, 5)]);
    }

    #[test]
    fn warm_start_from_the_optimal_basis_takes_no_pivots() {
        let lp = small();
        let r = solve(&lp, None, 50).unwrap();
        let again = solve(&lp, Some(&r.basis), 50).unwrap();
        assert_eq!(again.pivots, 0);
    }

    #[test]
    fn pivot_cap_aborts_visibly() {
        assert_eq!(solve(&small(), None, 0).unwrap_err(), SimplexError::PivotCap { pivots: 0 });
    }

    #[test]
    fn contradictory_equalities_are_infeasible() {
        let mut lp = small();
        lp.rows.push(Row { coeffs: vec![(0, q(1))], sense: Sense::Eq, rhs: q(1) });
        lp.rows.push(Row { coeffs: vec![(0, q(1))], sense: Sense::Eq, rhs: q(2) });
        assert_eq!(solve(&lp, None, 50).unwrap_err(), SimplexError::Infeasible);
    }
}
