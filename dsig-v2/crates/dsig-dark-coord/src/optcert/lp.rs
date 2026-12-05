//! Exact linear programs with boxed variables and the certificate every backend emits.
//!
//! **Program.** `min cᵀx` subject to rows `aᵢx ≤ bᵢ` or `aᵢx = bᵢ` and a finite box
//! `lo ≤ x ≤ hi` on every variable. All data are exact rationals.
//!
//! **Certificate** ([`LpCertificate`]): a primal point `x` and row multipliers `y`. The check
//! ([`LpCertificate::check`]) is exact:
//! * `x` lies in the box and satisfies every row;
//! * `yᵢ ≥ 0` on every inequality row (equality rows take either sign);
//! * the dual bound `D(y) = −bᵀy + Σⱼ min(rⱼ loⱼ, rⱼ hiⱼ)`, with reduced costs `r = c + Aᵀy`,
//!   is at least `cᵀx − τ` for the stated gap bound `τ`.
//!
//! Why `D(y)` bounds every feasible point `x'`: `cᵀx' ≥ cᵀx' + Σᵢ yᵢ(aᵢx' − bᵢ) = rᵀx' − bᵀy`
//! (each added term is `≤ 0`: `yᵢ ≥ 0` with `aᵢx' ≤ bᵢ`, or `aᵢx' = bᵢ`), and `rⱼx'ⱼ ≥
//! min(rⱼloⱼ, rⱼhiⱼ)` on the box. So `cᵀx` is within `τ` of the optimum. The box absorbs any dual
//! residual `r ≠ 0`, which is what lets a rounded approximate dual remain a certificate; the
//! price is `|rⱼ|` times the distance from `x'ⱼ` to the bound it is charged against.
//!
//! [`LpCertificate::farkas_rows`] writes the dual half as an integer Farkas certificate for the
//! system `{A x ≤ b, box, cᵀx ≤ L}` with `L < D(y)`, checked by
//! `dsig_certs::lrat_farkas::check_farkas_unsat`, whose Lean counterpart is
//! `Dsig.CertCheckers.farkasUnsat_implies_infeasible`.

use num_bigint::BigInt;
use num_integer::Integer;
use num_rational::BigRational;
use num_traits::{One, Signed, Zero};

pub type Q = BigRational;

pub fn q(n: i64) -> Q {
    Q::from_integer(BigInt::from(n))
}

pub fn q_frac(n: i64, d: i64) -> Q {
    Q::new(BigInt::from(n), BigInt::from(d))
}

/// The nearest dyadic `k / 2^bits` to `v` (ties away from zero). `None` for a non-finite `v`.
pub fn dyadic(v: f64, bits: u32) -> Option<Q> {
    if !v.is_finite() {
        return None;
    }
    let k = (v * f64::powi(2.0, bits as i32)).round();
    let k = Q::from_float(k)?;
    Some(k / Q::from_integer(BigInt::one() << bits))
}

pub fn to_f64(v: &Q) -> f64 {
    use num_traits::ToPrimitive;
    v.to_f64().unwrap_or(f64::NAN)
}

/// Bits of the larger of numerator and denominator.
pub fn bits(v: &Q) -> u64 {
    v.numer().bits().max(v.denom().bits())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sense {
    Le,
    Eq,
}

/// One row `Σ coeffs · x (≤ | =) rhs`, sparse.
#[derive(Clone, Debug)]
pub struct Row {
    pub coeffs: Vec<(usize, Q)>,
    pub sense: Sense,
    pub rhs: Q,
}

/// `min cᵀx` over rows and a finite box.
#[derive(Clone, Debug)]
pub struct Lp {
    pub c: Vec<Q>,
    pub lo: Vec<Q>,
    pub hi: Vec<Q>,
    pub rows: Vec<Row>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LpError {
    /// Vector lengths disagree, a column index is out of range, or a box is empty.
    Shape,
}

impl Lp {
    pub fn vars(&self) -> usize {
        self.c.len()
    }

    pub fn validate(&self) -> Result<(), LpError> {
        let n = self.vars();
        let ok = self.lo.len() == n
            && self.hi.len() == n
            && self.lo.iter().zip(&self.hi).all(|(l, h)| l <= h)
            && self.rows.iter().all(|r| r.coeffs.iter().all(|&(j, _)| j < n));
        ok.then_some(()).ok_or(LpError::Shape)
    }

    pub fn row_dot(&self, i: usize, x: &[Q]) -> Q {
        self.rows[i].coeffs.iter().fold(Q::zero(), |acc, (j, a)| acc + a * &x[*j])
    }

    pub fn objective(&self, x: &[Q]) -> Q {
        self.c.iter().zip(x).fold(Q::zero(), |acc, (c, x)| acc + c * x)
    }

    /// `r = c + Aᵀy`.
    pub fn reduced_costs(&self, y: &[Q]) -> Vec<Q> {
        assert_eq!(y.len(), self.rows.len(), "one multiplier per row");
        let mut r = self.c.clone();
        for (row, yi) in self.rows.iter().zip(y) {
            if yi.is_zero() {
                continue;
            }
            for (j, a) in &row.coeffs {
                r[*j] += a * yi;
            }
        }
        r
    }

    /// `D(y) = −bᵀy + Σⱼ min(rⱼ loⱼ, rⱼ hiⱼ)`. A lower bound on the optimum whenever every
    /// inequality multiplier is nonnegative.
    pub fn dual_bound(&self, y: &[Q]) -> Q {
        let r = self.reduced_costs(y);
        let by = self.rows.iter().zip(y).fold(Q::zero(), |acc, (row, yi)| acc + &row.rhs * yi);
        let boxes = r.iter().zip(&self.lo).zip(&self.hi).fold(Q::zero(), |acc, ((r, lo), hi)| {
            acc + if r.is_positive() { r * lo } else { r * hi }
        });
        boxes - by
    }

    /// Integer-coefficient copy: every row and the objective scaled by the lcm of its
    /// denominators (the scale of a row multiplies its dual), and bounds kept rational.
    pub fn row_scales(&self) -> Vec<BigInt> {
        self.rows
            .iter()
            .map(|r| r.coeffs.iter().map(|(_, a)| a.denom().clone()).chain([r.rhs.denom().clone()]).fold(BigInt::one(), |l, d| l.lcm(&d)))
            .collect()
    }
}

impl Lp {
    /// The elastic (phase-1) relaxation: original costs set to zero, and every row given
    /// nonnegative slack variables with cost 1 and box `[0, cap]` (`+s⁺ − s⁻` on an equality,
    /// `− s` on an inequality). Every feasible point of `self` is a point of the relaxation with
    /// all slacks zero, at cost 0. So a certificate for the relaxation whose dual bound is
    /// positive proves `self` infeasible, whatever `cap` is; `cap` only has to be large enough
    /// for the relaxation itself to be feasible so that a solver can return one.
    pub fn elastic(&self, cap: &Q) -> Lp {
        let n = self.vars();
        let mut e = self.clone();
        e.c = vec![Q::zero(); n];
        for row in e.rows.iter_mut() {
            let k = e.c.len();
            match row.sense {
                Sense::Eq => {
                    row.coeffs.push((k, Q::one()));
                    row.coeffs.push((k + 1, -Q::one()));
                    for _ in 0..2 {
                        e.c.push(Q::one());
                        e.lo.push(Q::zero());
                        e.hi.push(cap.clone());
                    }
                }
                Sense::Le => {
                    row.coeffs.push((k, -Q::one()));
                    e.c.push(Q::one());
                    e.lo.push(Q::zero());
                    e.hi.push(cap.clone());
                }
            }
        }
        e
    }
}

/// How far the primal value may sit above the dual bound.
#[derive(Clone, Debug)]
pub enum GapBound {
    /// `cᵀx − D(y) ≤ τ`.
    Absolute(Q),
    /// `cᵀx − D(y) ≤ ρ · min(|cᵀx|, |D(y)|)`: relative to the smaller end of the bracket, so a
    /// loose dual bound cannot widen its own allowance.
    Relative(Q),
}

impl GapBound {
    fn allows(&self, primal: &Q, dual: &Q) -> bool {
        let gap = primal - dual;
        match self {
            GapBound::Absolute(t) => &gap <= t,
            GapBound::Relative(rho) => gap <= rho * primal.abs().min(dual.abs()),
        }
    }
}

#[derive(Clone, Debug)]
pub struct LpCertificate {
    pub x: Vec<Q>,
    pub y: Vec<Q>,
}

/// What an accepted certificate establishes: every feasible point costs at least `dual`, and
/// `x` is feasible at cost `primal`.
#[derive(Clone, Debug, PartialEq)]
pub struct Verified {
    pub primal: Q,
    pub dual: Q,
}

#[derive(Clone, Debug, PartialEq)]
pub enum CertError {
    Shape,
    /// `x_j` leaves `[lo_j, hi_j]`.
    OutOfBox(usize),
    /// Row `i` does not hold at `x`.
    RowViolated(usize),
    /// The multiplier of inequality row `i` is negative.
    DualSign(usize),
    /// `cᵀx − D(y)` exceeds the stated bound.
    Gap { primal: Q, dual: Q },
}

impl LpCertificate {
    pub fn check(&self, lp: &Lp, gap: &GapBound) -> Result<Verified, CertError> {
        lp.validate().map_err(|_| CertError::Shape)?;
        if self.x.len() != lp.vars() || self.y.len() != lp.rows.len() {
            return Err(CertError::Shape);
        }
        if let Some(j) = (0..lp.vars()).find(|&j| self.x[j] < lp.lo[j] || self.x[j] > lp.hi[j]) {
            return Err(CertError::OutOfBox(j));
        }
        for (i, row) in lp.rows.iter().enumerate() {
            let ax = lp.row_dot(i, &self.x);
            let holds = match row.sense {
                Sense::Le => ax <= row.rhs,
                Sense::Eq => ax == row.rhs,
            };
            if !holds {
                return Err(CertError::RowViolated(i));
            }
            if row.sense == Sense::Le && self.y[i].is_negative() {
                return Err(CertError::DualSign(i));
            }
        }
        let primal = lp.objective(&self.x);
        let dual = lp.dual_bound(&self.y);
        if !gap.allows(&primal, &dual) {
            return Err(CertError::Gap { primal, dual });
        }
        Ok(Verified { primal, dual })
    }

    /// Largest bit size of any entry of `x` and `y`.
    pub fn max_bits(&self) -> u64 {
        self.x.iter().chain(&self.y).map(bits).max().unwrap_or(0)
    }

    /// The dual half as an integer Farkas certificate: rows `{A x ≤ b (equalities as two rows),
    /// x ≤ hi, −x ≤ −lo, cᵀx ≤ level}` and nonnegative integer multipliers whose combination is
    /// `0 ≤ (negative)`. Requires `level < D(y)` and `y` of the right signs; every row is scaled to
    /// integer coefficients. `None` when an entry leaves `i128`.
    pub fn farkas_rows(&self, lp: &Lp, level: &Q) -> Option<(Vec<dsig_certs::lrat_farkas::Inequality>, Vec<i128>)> {
        let n = lp.vars();
        if self.y.len() != lp.rows.len() || lp.rows.iter().zip(&self.y).any(|(r, y)| r.sense == Sense::Le && y.is_negative()) {
            return None;
        }
        let mut rows: Vec<(Vec<Q>, Q, Q)> = Vec::new(); // (coeff, bound, multiplier)
        let dense = |coeffs: &[(usize, Q)]| {
            let mut v = vec![Q::zero(); n];
            for (j, a) in coeffs {
                v[*j] += a;
            }
            v
        };
        for (row, yi) in lp.rows.iter().zip(&self.y) {
            let a = dense(&row.coeffs);
            match row.sense {
                Sense::Le => rows.push((a, row.rhs.clone(), yi.clone())),
                Sense::Eq => {
                    let (pos, neg) = if yi.is_negative() { (Q::zero(), -yi) } else { (yi.clone(), Q::zero()) };
                    rows.push((a.clone(), row.rhs.clone(), pos));
                    rows.push((a.iter().map(|v| -v).collect(), -&row.rhs, neg));
                }
            }
        }
        let r = lp.reduced_costs(&self.y);
        for j in 0..n {
            let mut e = vec![Q::zero(); n];
            e[j] = Q::one();
            let up = if r[j].is_negative() { -&r[j] } else { Q::zero() };
            let down = if r[j].is_positive() { r[j].clone() } else { Q::zero() };
            rows.push((e.clone(), lp.hi[j].clone(), up));
            rows.push((e.iter().map(|v| -v).collect(), -&lp.lo[j], down));
        }
        rows.push((lp.c.clone(), level.clone(), Q::one()));
        // scale each row to integers, divide its multiplier by the scale, then clear the
        // multipliers' common denominator
        let mut scaled = Vec::with_capacity(rows.len());
        for (a, b, m) in rows {
            let s = a.iter().chain([&b]).fold(BigInt::one(), |l, v| l.lcm(v.denom()));
            let sq = Q::from_integer(s.clone());
            let a: Vec<BigInt> = a.iter().map(|v| (v * &sq).to_integer()).collect();
            let b = (&b * &sq).to_integer();
            scaled.push((a, b, m / sq));
        }
        let den = scaled.iter().fold(BigInt::one(), |l, (_, _, m)| l.lcm(m.denom()));
        let dq = Q::from_integer(den);
        let to_i = |v: &BigInt| i128::try_from(v).ok();
        let mut ineqs = Vec::with_capacity(scaled.len());
        let mut mults = Vec::with_capacity(scaled.len());
        for (a, b, m) in scaled {
            ineqs.push(dsig_certs::lrat_farkas::Inequality {
                coeff: a.iter().map(to_i).collect::<Option<_>>()?,
                bound: to_i(&b)?,
            });
            mults.push(to_i(&(m * &dq).to_integer())?);
        }
        Some((ineqs, mults))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `min −x₀ − x₁` s.t. `x₀ + 2x₁ ≤ 4`, `3x₀ + x₁ ≤ 6`, `0 ≤ x ≤ 10`; optimum at `(8/5, 6/5)`
    /// with value `−14/5` and duals `(2/5, 1/5)`.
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

    fn optimal() -> LpCertificate {
        LpCertificate { x: vec![q_frac(8, 5), q_frac(6, 5)], y: vec![q_frac(2, 5), q_frac(1, 5)] }
    }

    #[test]
    fn optimal_vertex_has_zero_gap() {
        let v = optimal().check(&small(), &GapBound::Absolute(q(0))).unwrap();
        assert_eq!(v.primal, q_frac(-14, 5));
        assert_eq!(v.dual, q_frac(-14, 5));
    }

    #[test]
    fn rejects_flipped_dual_sign() {
        let mut c = optimal();
        c.y[1] = -c.y[1].clone();
        assert_eq!(c.check(&small(), &GapBound::Absolute(q(100))), Err(CertError::DualSign(1)));
    }

    #[test]
    fn rejects_gap_above_bound() {
        // a feasible but suboptimal point, and a perturbed dual: both still valid, the gap is not
        let c = LpCertificate { x: vec![q(1), q(1)], y: vec![q_frac(1, 2), q_frac(1, 5)] };
        let err = c.check(&small(), &GapBound::Absolute(q_frac(1, 2))).unwrap_err();
        let CertError::Gap { primal, dual } = err else { panic!("{err:?}") };
        assert_eq!(primal, q(-2));
        assert!(dual <= q_frac(-14, 5));
        assert!(c.check(&small(), &GapBound::Absolute(q(10))).is_ok());
    }

    #[test]
    fn rejects_point_one_ulp_outside_a_row() {
        let c = LpCertificate { x: vec![q_frac(8, 5), q_frac(6, 5) + q_frac(1, 1 << 40)], y: optimal().y };
        assert_eq!(c.check(&small(), &GapBound::Absolute(q(1))), Err(CertError::RowViolated(0)));
    }

    #[test]
    fn rounded_dual_stays_a_valid_bound_through_the_box() {
        // a dual off by 2^-8 leaves r ≠ 0; the box charges it and the bound stays below OPT
        let y = vec![dyadic(0.4, 8).unwrap(), dyadic(0.2, 8).unwrap() + q_frac(1, 256)];
        let d = small().dual_bound(&y);
        assert!(d <= q_frac(-14, 5));
        assert!(d > q_frac(-14, 5) - q_frac(1, 4));
    }

    #[test]
    fn farkas_export_passes_the_integer_checker_below_the_bound_only() {
        let lp = small();
        let c = optimal();
        let (rows, m) = c.farkas_rows(&lp, &(q_frac(-14, 5) - q_frac(1, 1000))).unwrap();
        assert!(dsig_certs::lrat_farkas::check_farkas_unsat(&rows, &m));
        // at the optimum itself the system `cᵀx ≤ OPT` is feasible: the combination is `0 ≤ 0`
        let (rows, m) = c.farkas_rows(&lp, &q_frac(-14, 5)).unwrap();
        assert!(!dsig_certs::lrat_farkas::check_farkas_unsat(&rows, &m));
    }

    #[test]
    fn elastic_relaxation_certifies_contradictory_rows_infeasible() {
        // x0 = 1 and x0 = 2: the elastic optimum is 1, and its exact certificate's dual bound
        // is positive, which proves the original rows have no common point
        let mut lp = small();
        lp.rows.push(Row { coeffs: vec![(0, q(1))], sense: Sense::Eq, rhs: q(1) });
        lp.rows.push(Row { coeffs: vec![(0, q(1))], sense: Sense::Eq, rhs: q(2) });
        let e = lp.elastic(&q(100));
        let r = crate::optcert::simplex::solve(&e, None, 100).unwrap();
        let v = r.certificate.check(&e, &GapBound::Absolute(q(0))).unwrap();
        assert_eq!(v.dual, q(1));
        // a feasible LP has elastic optimum 0, so no positive bound exists
        let r = crate::optcert::simplex::solve(&small().elastic(&q(100)), None, 100).unwrap();
        assert_eq!(r.certificate.check(&small().elastic(&q(100)), &GapBound::Absolute(q(0))).unwrap().dual, q(0));
    }
}
