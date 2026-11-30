//! Verification, and the transcript steps shared with the prover.

use dsig_field::keccak::Digest;
use dsig_field::poly::horner;
use dsig_field::{Ext5, Transcript};

use crate::domain::{fiber_base, fiber_point, fold_fiber, pow_point};
use crate::merkle::{hash_leaf0, hash_leaf_ext, root_from_opening};
use crate::params::WhirParams;
use crate::proof::{Commitment, Opening, WhirError, WhirProof};
use crate::schedule::{MAX_CLAIMS, RoundSpec};
use crate::sumcheck::{Term, final_weighted_sum, powers_from_one, sumcheck_step};

/// Absorb the parameters, the commitment and the claims; reject malformed claims.
pub(crate) fn bind_statement(
    params: &WhirParams,
    commitment: &Commitment,
    claims: &[(Vec<Ext5>, Ext5)],
    t: &mut Transcript,
) -> Result<(), WhirError> {
    if claims.is_empty() || claims.len() > MAX_CLAIMS || claims.iter().any(|(z, _)| z.len() != params.num_vars()) {
        return Err(WhirError::Claims);
    }
    if commitment.tree_nonce.is_some() != params.zk() {
        return Err(WhirError::Shape);
    }
    t.absorb(b"whir/params", &params.descriptor());
    t.absorb(b"whir/commitment", &commitment.to_bytes());
    t.absorb(b"whir/claims", &(claims.len() as u64).to_le_bytes());
    for (z, v) in claims {
        t.absorb_ext(b"whir/claim-point", z);
        t.absorb_ext(b"whir/claim-value", &[*v]);
    }
    Ok(())
}

/// The weight point of a claim: `z`, followed by zeros for the blinding variables.
pub(crate) fn claim_point(z: &[Ext5], vars: usize) -> Vec<Ext5> {
    let mut p = z.to_vec();
    p.resize(vars, Ext5::ZERO);
    p
}

/// The round's fiber queries, sorted and deduplicated.
pub(crate) fn sample_queries(t: &mut Transcript, spec: &RoundSpec) -> Vec<usize> {
    let bits = spec.log_domain - spec.fold_vars;
    let mut q: Vec<usize> = (0..spec.queries).map(|_| t.challenge_index(bits)).collect();
    q.sort_unstable();
    q.dedup();
    q
}

/// Check an opening of round `round` against `root` and return the folded value of every
/// queried fiber (plus `beta` times its mask value in the zero-knowledge initial round).
pub(crate) fn folded_values(
    params: &WhirParams,
    round: usize,
    root: &Digest,
    nonce: Option<&[u8; 32]>,
    opening: &Opening,
    queries: &[usize],
    r: &[Ext5],
    beta: Option<Ext5>,
) -> Result<Vec<Ext5>, WhirError> {
    folded_values_at(params.schedule.rounds[round], round, round == 0 && params.zk(), root, nonce, opening, queries, r, beta)
}

/// [`folded_values`] for an explicit round `spec` (`zk0`: the zero-knowledge initial round, whose
/// leaves carry base values, a salt and a mask value); `round` labels a Merkle failure.
#[allow(clippy::too_many_arguments)]
pub(crate) fn folded_values_at(
    spec: RoundSpec,
    round: usize,
    zk0: bool,
    root: &Digest,
    nonce: Option<&[u8; 32]>,
    opening: &Opening,
    queries: &[usize],
    r: &[Ext5],
    beta: Option<Ext5>,
) -> Result<Vec<Ext5>, WhirError> {
    let (d, width) = (queries.len(), 1usize << spec.fold_vars);
    let shape_ok = if round == 0 {
        opening.base.len() == d * width && opening.ext.len() == d * zk0 as usize && opening.salts.len() == d * zk0 as usize
    } else {
        opening.base.is_empty() && opening.ext.len() == d * width && opening.salts.is_empty()
    };
    if !shape_ok {
        return Err(WhirError::Shape);
    }
    let mut leaves = Vec::with_capacity(d);
    let mut values = Vec::with_capacity(d);
    for (k, &q) in queries.iter().enumerate() {
        let fiber: Vec<Ext5>;
        let digest = if round == 0 {
            let base = &opening.base[k * width..(k + 1) * width];
            fiber = base.iter().map(|v| Ext5::from_base(*v)).collect();
            if zk0 { hash_leaf0(nonce, Some(&opening.salts[k]), base, Some(opening.ext[k])) } else { hash_leaf0(None, None, base, None) }
        } else {
            fiber = opening.ext[k * width..(k + 1) * width].to_vec();
            hash_leaf_ext(&fiber)
        };
        leaves.push((q, digest));
        let (x0, zeta) = fiber_base(spec.log_domain, spec.fold_vars, q);
        let mut v = fold_fiber(&fiber, x0, zeta, r);
        if let (true, Some(b)) = (zk0, beta) {
            v += b * opening.ext[k];
        }
        values.push(v);
    }
    let height = spec.log_domain - spec.fold_vars;
    if root_from_opening(height, &leaves, &opening.siblings).as_ref() != Some(root) {
        return Err(WhirError::Merkle { round });
    }
    Ok(values)
}

/// Verify `proof` for `claims` against `commitment` (see [`crate::open`] for the transcript).
pub fn verify(
    params: &WhirParams,
    commitment: &Commitment,
    claims: &[(Vec<Ext5>, Ext5)],
    proof: &WhirProof,
    transcript: &mut Transcript,
) -> Result<(), WhirError> {
    let d0 = params.schedule.rounds.first().map_or(0, |r| r.log_domain);
    let folds: Vec<usize> = params.schedule.rounds.iter().map(|r| r.fold_vars).collect();
    let canonical = crate::schedule::Schedule::from_plan(params.schedule.config, d0, folds)
        .map_err(|_| WhirError::Shape)?;
    if params.schedule != canonical {
        return Err(WhirError::Shape);
    }
    let t = transcript;
    bind_statement(params, commitment, claims, t)?;
    let s = &params.schedule;
    let (m, zk) = (s.vars, params.zk());
    if proof.ood.len() != s.ood0 || proof.rounds.len() != s.rounds.len() || proof.final_poly.len() != s.final_dim {
        return Err(WhirError::Shape);
    }
    let omegas = t.challenge_exts(s.ood0);
    t.absorb_ext(b"whir/ood", &proof.ood);
    let gamma = t.challenge_ext();
    let mut points: Vec<Vec<Ext5>> = claims.iter().map(|(z, _)| claim_point(z, m)).collect();
    points.extend(omegas.iter().map(|w| pow_point(*w, m)));
    let values = claims.iter().map(|c| c.1).chain(proof.ood.iter().copied());
    let mut coef = Ext5::ONE;
    let mut sigma = Ext5::ZERO;
    let mut terms = Vec::with_capacity(points.len());
    for (point, v) in points.into_iter().zip(values) {
        sigma += coef * v;
        terms.push(Term { coef, offset: 0, point });
        coef *= gamma;
    }

    let mut r_all = Vec::with_capacity(m);
    let mut root = commitment.root;
    let last = s.rounds.len() - 1;
    for (i, (spec, rp)) in s.rounds.iter().zip(&proof.rounds).enumerate() {
        if rp.sumcheck.len() != spec.fold_vars
            || rp.mask_claim.is_some() != (zk && i == 0)
            || rp.next_root.is_some() != (i < last)
            || rp.next_ood.len() != spec.ood_next
        {
            return Err(WhirError::Shape);
        }
        let mut r = Vec::with_capacity(spec.fold_vars);
        for msg in &rp.sumcheck {
            let (ri, next) = sumcheck_step(t, sigma, *msg);
            sigma = next;
            r.push(ri);
        }
        r_all.extend_from_slice(&r);
        let beta = rp.mask_claim.map(|mu| {
            t.absorb_ext(b"whir/mask", &[mu]);
            let beta = t.challenge_ext();
            sigma += beta * mu;
            beta
        });
        let nonce = commitment.tree_nonce.as_ref().filter(|_| i == 0);
        if i < last {
            let next_root = rp.next_root.expect("shape checked");
            t.absorb_digest(b"whir/root", &next_root);
            let omegas = t.challenge_exts(spec.ood_next);
            t.absorb_ext(b"whir/ood", &rp.next_ood);
            let queries = sample_queries(t, spec);
            let shift = folded_values(params, i, &root, nonce, &rp.opening, &queries, &r, beta)?;
            let gamma = t.challenge_ext();
            let cs = powers_from_one(gamma, omegas.len() + queries.len());
            let offset = r_all.len();
            let ys = queries.iter().map(|&q| Ext5::from_base(fiber_point(spec.log_domain, spec.fold_vars, q)));
            for ((c, v), y) in cs.iter().zip(rp.next_ood.iter().chain(&shift)).zip(omegas.iter().copied().chain(ys)) {
                sigma += *c * *v;
                terms.push(Term { coef: *c, offset, point: pow_point(y, m - offset) });
            }
            root = next_root;
        } else {
            t.absorb_ext(b"whir/final", &proof.final_poly);
            let queries = sample_queries(t, spec);
            let folded = folded_values(params, i, &root, nonce, &rp.opening, &queries, &r, beta)?;
            for (&q, v) in queries.iter().zip(&folded) {
                let y = Ext5::from_base(fiber_point(spec.log_domain, spec.fold_vars, q));
                if horner(&proof.final_poly, y) != *v {
                    return Err(WhirError::FinalFold);
                }
            }
        }
    }
    if final_weighted_sum(&terms, &r_all, &proof.final_poly, s.final_vars) != sigma {
        return Err(WhirError::FinalClaim);
    }
    Ok(())
}
