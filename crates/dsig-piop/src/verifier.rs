//! The verifier. Public and preprocessed columns are evaluated directly; committed columns
//! become evaluation claims, returned for the commitment scheme to discharge. Bus balance is
//! checked inverse-free: `sum_t P_t / Q_t = 0` as `N = 0, D != 0` for the running fraction
//! `N / D`.

use crate::ir::{ColumnKind, PiopDescriptor};
use crate::logup;
use crate::oracle::{Claims, Commitment, EvalClaim};
use crate::proof::{Proof, Reader};
use crate::protocol::{self, LABEL_COMMIT, LABEL_EVAL_SUM, LABEL_EVALS, Schedule};
use crate::sumcheck;
use crate::witness::{PublicInputs, WitnessError};
use dsig_field::{Ext5, Fp, Transcript, poly};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VerifyError {
    /// A public column is missing or malformed.
    PublicInputs(WitnessError),
    Truncated,
    /// A field element encoding is `>= p`.
    NonCanonical,
    TrailingBytes,
    CommitmentTooLarge,
    /// The batched gate polynomial does not vanish on the table.
    Zerocheck { table: String },
    /// A GKR layer reduction failed (layer `m` has `2^m` entries).
    GkrLayer { table: String, layer: usize },
    /// The GKR's leaf claim disagrees with the column evaluations.
    GkrLeaf { table: String },
    /// A bus has a zero denominator.
    ZeroDenominator { bus: String },
    /// These buses' fractional sums are nonzero.
    Unbalanced { buses: Vec<String> },
    /// An eval-check sumcheck's final claim disagrees with the column evaluations.
    EvalSumcheck { table: String },
    /// The eval checks, combined at the verifier's challenge, are nonzero.
    EvalCheck,
}

/// Verify `proof` against `public`. On success, returns the commitments and evaluation claims
/// that must still be discharged against the committed columns.
pub fn verify(public: &PublicInputs, proof: &Proof, t: &mut Transcript) -> Result<Claims, VerifyError> {
    verify_deferring(public, &[], proof, t)
}

/// Verifier of [`crate::prove_deferring`]. The columns in `deferred` need not be set in `public`
/// and are never read from it; their evaluations are returned as claims, which are sound only
/// against a binding of those columns that `t` absorbed before this call.
pub fn verify_deferring(
    public: &PublicInputs,
    deferred: &[(usize, usize)],
    proof: &Proof,
    t: &mut Transcript,
) -> Result<Claims, VerifyError> {
    let desc = public.descriptor();
    if desc.second_phase().is_some() {
        return Err(VerifyError::PublicInputs(WitnessError::SecondPhase));
    }
    if !protocol::deferred_ok(desc, deferred) {
        return Err(VerifyError::PublicInputs(WitnessError::Deferred));
    }
    public.check_except(deferred).map_err(VerifyError::PublicInputs)?;
    let cols = public.columns();
    let plan = Schedule::new(desc);
    protocol::bind_statement(desc, cols, deferred, t);
    let mut r = Reader::new(proof);
    let mut claims = Claims::new(desc);

    for &ti in &plan.committed {
        let bytes = r.blob(t, LABEL_COMMIT)?;
        claims.commitments.push(Commitment { table: ti, bytes });
    }

    let alpha = t.challenge_ext();
    let bpows = protocol::powers(t.challenge_ext(), protocol::max_arity(desc));

    for zc in &plan.zerochecks {
        let table = &desc.tables()[zc.table];
        let gpows = protocol::powers(t.challenge_ext(), zc.gates.len());
        let tau = t.challenge_exts(table.log_rows());
        let (point, reduced) = sumcheck::verify(table.log_rows(), zc.degree, Ext5::ZERO, &mut r, t)?;
        let vals = read_evals(desc, cols, deferred, zc.table, &zc.refs, &point, &mut r, t, &mut claims)?;
        let slot = protocol::slots(table, &zc.refs);
        let g = protocol::gate_combination(desc, &zc.gates, &gpows, |c| vals[slot[c]]);
        if reduced != poly::eq_eval(&tau, &point) * g {
            return Err(VerifyError::Zerocheck { table: table.name().into() });
        }
    }

    let mut roots: Vec<Vec<(Ext5, Ext5)>> =
        desc.buses().iter().map(|b| vec![(Ext5::ZERO, Ext5::ZERO); b.terms().len()]).collect();
    for g in &plan.gkrs {
        let table = &desc.tables()[g.table];
        let out = logup::verify(g.terms.len(), table.log_rows(), table.name(), &mut r, t)?;
        let vals = read_evals(desc, cols, deferred, g.table, &g.refs, &out.point, &mut r, t, &mut claims)?;
        let slot = protocol::slots(table, &g.refs);
        for (i, &(b, k)) in g.terms.iter().enumerate() {
            let term = &desc.buses()[b].terms()[k];
            if protocol::leaf(term, alpha, &bpows, |c| vals[slot[c]]) != out.leaves[i] {
                return Err(VerifyError::GkrLeaf { table: table.name().into() });
            }
            roots[b][k] = out.roots[i];
        }
    }
    let mut eval_total = Ext5::ZERO;
    if !plan.evals.is_empty() {
        let rho = t.challenge_ext();
        let cw = protocol::powers(t.challenge_ext(), desc.eval_checks().len());
        let weights = protocol::eval_weights(desc, cols, &plan.evals, rho, &cw);
        for (et, ws) in plan.evals.iter().zip(&weights) {
            let table = &desc.tables()[et.table];
            let sum = r.exts(t, LABEL_EVAL_SUM, 1)?[0];
            eval_total += sum;
            let (point, reduced) = sumcheck::verify(table.log_rows(), 2, sum, &mut r, t)?;
            let vals = read_evals(desc, cols, deferred, et.table, &et.refs, &point, &mut r, t, &mut claims)?;
            let slot = protocol::slots(table, &et.refs);
            let expected: Ext5 = et
                .groups
                .iter()
                .zip(ws)
                .map(|(g, wg)| poly::mle_eval(wg, &point) * protocol::eval_value(desc, g[0]).eval(|c| vals[slot[c]]))
                .sum();
            if reduced != expected {
                return Err(VerifyError::EvalSumcheck { table: table.name().into() });
            }
        }
    }
    r.finish()?;
    if eval_total != Ext5::ZERO {
        return Err(VerifyError::EvalCheck);
    }

    let mut unbalanced = Vec::new();
    for (bus, fractions) in desc.buses().iter().zip(&roots) {
        let (num, den) = fractions.iter().fold((Ext5::ZERO, Ext5::ONE), |(n, d), (p, q)| (n * *q + *p * d, d * *q));
        if den == Ext5::ZERO {
            return Err(VerifyError::ZeroDenominator { bus: bus.name().into() });
        }
        if num != Ext5::ZERO {
            unbalanced.push(bus.name().to_string());
        }
    }
    if !unbalanced.is_empty() {
        return Err(VerifyError::Unbalanced { buses: unbalanced });
    }
    Ok(claims)
}

/// Read the committed and deferred columns' values among `refs` at `point` (recording their
/// claims) and evaluate the other public and the preprocessed ones; returns values in `refs` order.
fn read_evals(
    desc: &PiopDescriptor,
    cols: &[Vec<Vec<Fp>>],
    deferred: &[(usize, usize)],
    ti: usize,
    refs: &[usize],
    point: &[Ext5],
    r: &mut Reader,
    t: &mut Transcript,
    claims: &mut Claims,
) -> Result<Vec<Ext5>, VerifyError> {
    let table = &desc.tables()[ti];
    let count = refs.iter().filter(|&&c| protocol::is_sent(table, deferred, ti, c)).count();
    let mut sent = r.exts(t, LABEL_EVALS, count)?.into_iter();
    Ok(refs
        .iter()
        .map(|&c| match table.columns()[c].kind() {
            _ if protocol::is_sent(table, deferred, ti, c) => {
                let value = sent.next().unwrap();
                claims.evals.push(EvalClaim { table: ti, column: c, point: point.to_vec(), value });
                value
            }
            ColumnKind::Preprocessed => table.preprocessed_eval(c, point).unwrap(),
            _ => poly::mle_eval_base(&cols[ti][c], point),
        })
        .collect())
}
