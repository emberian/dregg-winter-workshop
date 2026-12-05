//! One entry point over the selectable backends, one certificate out.
//!
//! [`solve`] runs the chosen [`Backend`] on an [`Lp`] and returns a [`Certified`] whose
//! certificate has already passed [`LpCertificate::check`] against the LP as given, with the
//! stated [`GapBound`]. Backends differ in arithmetic and cost, never in what the certificate
//! means.

use super::lp::{GapBound, Lp, LpCertificate, Q, Verified};
use super::pdhg;
use super::simplex;
use std::time::{Duration, Instant};

#[derive(Clone, Debug)]
pub enum Backend {
    /// Bounded dual simplex, float pivots, exact final vertex (gap 0 whatever the bound asks).
    DualSimplex { pivot_cap: usize },
    /// PDHG on the LP tightened by `margin` on the variables `tighten` selects, certified against
    /// the LP as given.
    Pdhg { options: pdhg::Options, margin: Q, tighten: Tighten, row_margin: Q },
    /// Log-domain ε-scaled Sinkhorn with an exact polish, for an LP that is exactly an
    /// assignment program ([`super::assignment::Assignment::from_lp`]); gap 0.
    Sinkhorn(super::sinkhorn::Params),
}

/// Which variables a PDHG margin shrinks.
#[derive(Clone, Debug)]
pub enum Tighten {
    All,
    /// Variables with index at least this (e.g. line flows after unit outputs).
    From(usize),
    None,
}

impl Tighten {
    fn selects(&self, j: usize) -> bool {
        match self {
            Tighten::All => true,
            Tighten::From(k) => j >= *k,
            Tighten::None => false,
        }
    }
}

/// A warm start: a basis for the simplex, a primal–dual point for PDHG.
#[derive(Clone, Debug, Default)]
pub struct Warm {
    pub basis: Option<simplex::Basis>,
    pub point: Option<(Vec<f64>, Vec<f64>)>,
}

#[derive(Clone, Debug)]
pub struct Certified {
    pub certificate: LpCertificate,
    pub verified: Verified,
    /// pivots for the simplex, iterations for PDHG, Sinkhorn iterations plus polish
    /// augmentations for Sinkhorn
    pub steps: usize,
    pub cert_bits: u64,
    pub elapsed: Duration,
    /// the basis the simplex stopped at, to warm-start the next instance
    pub basis: Option<simplex::Basis>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum SolveError {
    Simplex(simplex::SimplexError),
    Pdhg(pdhg::PdhgError),
    /// The backend returned a certificate the exact check refused (a backend bug; never
    /// returned silently).
    Refused(super::lp::CertError),
    /// The Sinkhorn backend was asked to solve an LP that is not an assignment program.
    NotAnAssignment,
    Sinkhorn(super::sinkhorn::CertifyError),
    /// The PDHG margin is not a tightening (`δ ∉ [0, 1/2)` or a negative row margin).
    BadMargin,
}

pub fn solve(lp: &Lp, backend: &Backend, gap: &GapBound, warm: &Warm) -> Result<Certified, SolveError> {
    let t = Instant::now();
    let (certificate, steps, basis) = match backend {
        Backend::DualSimplex { pivot_cap } => {
            let r = simplex::solve(lp, warm.basis.as_ref(), *pivot_cap).map_err(SolveError::Simplex)?;
            (r.certificate, r.pivots, Some(r.basis))
        }
        Backend::Pdhg { options, margin, tighten, row_margin } => {
            let tight = lp.tightened(margin, |j| tighten.selects(j), row_margin).map_err(|_| SolveError::BadMargin)?;
            let point = warm.point.as_ref().map(|(x, y)| (&x[..], &y[..]));
            let r = pdhg::solve(lp, &tight, gap, options, point).map_err(SolveError::Pdhg)?;
            (r.certificate, r.iterations, None)
        }
        Backend::Sinkhorn(params) => {
            let a = super::assignment::Assignment::from_lp(lp).ok_or(SolveError::NotAnAssignment)?;
            let r = super::sinkhorn::certify(&a, params).map_err(SolveError::Sinkhorn)?;
            (r.certificate, r.sinkhorn_iters + r.augmentations, None)
        }
    };
    let verified = certificate.check(lp, gap).map_err(SolveError::Refused)?;
    let cert_bits = certificate.max_bits();
    Ok(Certified { certificate, verified, steps, cert_bits, elapsed: t.elapsed(), basis })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::optcert::dcopf::{BUS50, DcOpf};
    use crate::optcert::lp::q_frac;

    #[test]
    fn both_backends_bracket_the_same_optimum_on_the_step() {
        let net = DcOpf::generate(BUS50, 1);
        let step = net.step();
        let gap = GapBound::Relative(q_frac(1, 200));
        let base = solve(&net.lp(), &Backend::DualSimplex { pivot_cap: 10_000 }, &gap, &Warm::default()).unwrap();
        let exact = solve(&step.lp(), &Backend::DualSimplex { pivot_cap: 10_000 }, &gap, &Warm { basis: base.basis.clone(), point: None }).unwrap();
        let pd = solve(
            &step.lp(),
            &Backend::Pdhg { options: pdhg::Options::default(), margin: q_frac(1, 500), tighten: Tighten::From(net.units.len()), row_margin: q_frac(0, 1) },
            &gap,
            &Warm::default(),
        )
        .unwrap();
        assert_eq!(exact.verified.primal, exact.verified.dual);
        assert!(pd.verified.dual <= exact.verified.primal && exact.verified.primal <= pd.verified.primal);
    }

    #[test]
    fn sinkhorn_and_simplex_agree_on_an_assignment_lp_and_sinkhorn_refuses_a_dispatch_lp() {
        use crate::optcert::assignment::{Assignment, Family};
        use crate::optcert::sinkhorn::{Arith, Params};
        let lp = Assignment::generate(8, Family::Uniform { c_max: 100 }, 5).to_lp();
        let gap = GapBound::Absolute(crate::optcert::lp::q(0));
        let params = Params { arith: Arith::Fixed, iters: 64, growth: 1.05, kappa: 4.0, perturb: None, guided: true };
        let sk = solve(&lp, &Backend::Sinkhorn(params), &gap, &Warm::default()).unwrap();
        let sx = solve(&lp, &Backend::DualSimplex { pivot_cap: 10_000 }, &gap, &Warm::default()).unwrap();
        assert_eq!(sk.verified.primal, sx.verified.primal);
        let dispatch = DcOpf::generate(BUS50, 0).lp();
        assert_eq!(solve(&dispatch, &Backend::Sinkhorn(params), &gap, &Warm::default()).unwrap_err(), SolveError::NotAnAssignment);
    }
}
