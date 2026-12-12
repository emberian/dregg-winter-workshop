//! The prover. It does not check that the witness satisfies the descriptor: it runs the
//! protocol on whatever it is given, and an unsatisfying witness yields a proof the verifier
//! rejects.

use crate::ir::{ColumnKind, PiopDescriptor};
use crate::logup;
use crate::oracle::{Claims, Commitment, EvalClaim, Oracle};
use crate::proof::{Proof, Writer};
use crate::protocol::{self, LABEL_COMMIT, LABEL_EVAL_SUM, LABEL_EVALS, Schedule};
use crate::sumcheck;
use crate::witness::{Witness, WitnessError};
use dsig_field::{Ext5, Fp, Transcript, WordChannel, poly};

/// Prove that `witness` satisfies its descriptor. The transcript should be freshly created
/// (or carry an outer protocol's prefix); the statement (pin and public inputs) is absorbed
/// first. Returns the proof and the claims a commitment scheme must discharge.
pub fn prove(witness: &Witness, oracle: &mut impl Oracle, t: &mut Transcript) -> Result<(Proof, Claims), WitnessError> {
    prove_deferring(witness, &[], oracle, t)
}

/// [`prove`] with the public columns `deferred` (`(table, column)` indices, strictly increasing)
/// bound by the caller instead of by the statement: they are not absorbed, their values at each
/// evaluation point are sent like a committed column's, and they come back as [`EvalClaim`]s.
/// A deferred column that no gate or bus reads is never evaluated, so it yields no claim and is
/// not constrained by anything here.
/// The caller must have bound those columns in `t` before this call (for instance by absorbing
/// a commitment that contains them) and must discharge their claims against that binding.
pub fn prove_deferring<T: WordChannel>(
    witness: &Witness,
    deferred: &[(usize, usize)],
    oracle: &mut impl Oracle,
    t: &mut T,
) -> Result<(Proof, Claims), WitnessError> {
    witness.check()?;
    let desc = witness.descriptor();
    if desc.second_phase().is_some() {
        return Err(WitnessError::SecondPhase);
    }
    if !protocol::deferred_ok(desc, deferred) {
        return Err(WitnessError::Deferred);
    }
    let cols = witness.columns();
    let plan = Schedule::new(desc);
    protocol::bind_statement(desc, cols, deferred, t);
    let mut w = Writer::default();
    let mut claims = Claims::new(desc);

    for &ti in &plan.committed {
        let committed: Vec<(usize, &[Fp])> = desc.tables()[ti]
            .columns()
            .iter()
            .enumerate()
            .filter(|(_, c)| c.kind() == ColumnKind::Committed)
            .map(|(ci, _)| (ci, cols[ti][ci].as_slice()))
            .collect();
        let bytes = oracle.commit(ti, &committed);
        w.blob(t, LABEL_COMMIT, &bytes);
        claims.commitments.push(Commitment { table: ti, bytes });
    }

    let alpha = t.challenge::<Ext5>();
    let (bpows, bus_pow) = protocol::bus_powers(desc, t.challenge::<Ext5>());

    for zc in &plan.zerochecks {
        let table = &desc.tables()[zc.table];
        let gpows = protocol::powers(t.challenge::<Ext5>(), zc.gates.len());
        let tau = (0..table.log_rows()).map(|_| t.challenge::<Ext5>()).collect::<Vec<_>>();
        let slot = protocol::slots(table, &zc.refs);
        let mut tables = vec![poly::eq_table(&tau)];
        tables.extend(zc.refs.iter().map(|&c| cols[zc.table][c].iter().map(|v| Ext5::from_base(*v)).collect()));
        let f = |v: &[Ext5]| v[0] * protocol::gate_combination(desc, &zc.gates, &gpows, |c| v[1 + slot[c]]);
        let (point, finals) = sumcheck::prove(tables, zc.degree, f, &mut w, t);
        emit_evals(desc, deferred, zc.table, &zc.refs, &finals[1..], point, &mut w, t, &mut claims);
    }

    // One fractional sum per table over all its bus terms: term `i`'s row `x` is leaf
    // `i rows + x`, padded to a power of two of terms with `0 / 1`. The tree's low variables are
    // the rows and its high ones the term index, so the proof has one fraction per layer
    // whatever the number of terms; buses are told apart by `bus_alpha`.
    for g in &plan.gkrs {
        let table = &desc.tables()[g.table];
        let rows = table.rows();
        let tc = &cols[g.table];
        let leaves_len = rows << protocol::term_vars(g.terms.len());
        let (mut p, mut q) = (Vec::with_capacity(leaves_len), Vec::with_capacity(leaves_len));
        for &(b, k) in &g.terms {
            let term = &desc.buses()[b].terms()[k];
            let alpha_b = protocol::bus_alpha(alpha, bus_pow, b);
            for x in 0..rows {
                let (n, d) = protocol::leaf_base(term, alpha_b, &bpows, |c| tc[c][x]);
                p.push(n);
                q.push(d);
            }
        }
        p.resize(leaves_len, Ext5::ZERO);
        q.resize(leaves_len, Ext5::ONE);
        let mut point = logup::prove(vec![(p, q)], &mut w, t);
        point.truncate(table.log_rows());
        let finals: Vec<Ext5> = g.refs.iter().map(|&c| poly::mle_eval_base(&tc[c], &point)).collect();
        emit_evals(desc, deferred, g.table, &g.refs, &finals, point, &mut w, t, &mut claims);
    }

    // Eval checks: `rho`, one weight per check, then per table the claimed sum
    // `sum_rows sum_groups W value` and a degree-2 sumcheck of it.
    if !plan.evals.is_empty() {
        let rho = t.challenge::<Ext5>();
        let cw = protocol::powers(t.challenge::<Ext5>(), desc.eval_checks().len());
        let weights = protocol::eval_weights(desc, cols, &plan.evals, rho, &cw);
        for (et, ws) in plan.evals.iter().zip(weights) {
            let table = &desc.tables()[et.table];
            let tc = &cols[et.table];
            let slot = protocol::slots(table, &et.refs);
            let ng = et.groups.len();
            let sum: Ext5 = (0..table.rows())
                .map(|x| {
                    et.groups.iter().zip(&ws).map(|(g, wg)| wg[x].mul_base(protocol::eval_value(desc, g[0]).eval(|c| tc[c][x]))).sum::<Ext5>()
                })
                .sum();
            w.exts(t, LABEL_EVAL_SUM, &[sum]);
            let mut tables = ws;
            tables.extend(et.refs.iter().map(|&c| tc[c].iter().map(|v| Ext5::from_base(*v)).collect()));
            let f = |v: &[Ext5]| {
                et.groups.iter().enumerate().map(|(i, g)| v[i] * protocol::eval_value(desc, g[0]).eval(|c| v[ng + slot[c]])).sum()
            };
            let (point, finals) = sumcheck::prove(tables, 2, f, &mut w, t);
            emit_evals(desc, deferred, et.table, &et.refs, &finals[ng..], point, &mut w, t, &mut claims);
        }
    }
    Ok((w.finish(), claims))
}

/// Send the committed and deferred columns' values among `refs` at `point` and record their claims.
fn emit_evals<T: WordChannel>(
    desc: &PiopDescriptor,
    deferred: &[(usize, usize)],
    table: usize,
    refs: &[usize],
    values: &[Ext5],
    point: Vec<Ext5>,
    w: &mut Writer,
    t: &mut T,
    claims: &mut Claims,
) {
    let tab = &desc.tables()[table];
    let sent: Vec<(usize, Ext5)> = refs
        .iter()
        .zip(values)
        .filter(|(c, _)| protocol::is_sent(tab, deferred, table, **c))
        .map(|(c, v)| (*c, *v))
        .collect();
    w.exts(t, LABEL_EVALS, &sent.iter().map(|(_, v)| *v).collect::<Vec<_>>());
    for (column, value) in sent {
        claims.evals.push(EvalClaim { table, column, point: point.clone(), value });
    }
}
