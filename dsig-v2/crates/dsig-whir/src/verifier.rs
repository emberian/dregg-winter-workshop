//! Verification, and the transcript steps shared with the prover.
//!
//! A single opening's rounds are checked by the verifier compiled from `Dsig.Verifier.WhirC`
//! ([`crate::lean_arena`]); [`verify`] binds the statement and checks the schedule first. The round
//! loop written here ([`verify_rounds_core`]) is the lifted opening's.

use dsig_field::poly::horner;
use dsig_field::{Ext5, WordChannel};

use crate::domain::{fiber_base, fiber_point, fold_fiber, pow_point, recover_folded_leaf};
use crate::merkle::{Digest, TurboShake400, WhirHash};
use crate::params::WhirParams;
use crate::proof::{Commitment, Opening, WhirError, WhirProof};
use crate::schedule::{MAX_CLAIMS, RoundSpec};
use crate::sumcheck::{Term, final_weighted_sum, powers_from_one, sumcheck_step};

/// Absorb the parameters, the commitment and the claims; reject malformed claims.
pub(crate) fn bind_statement<T: WordChannel, H: WhirHash>(
    params: &WhirParams,
    commitment: &Commitment<H>,
    claims: &[(Vec<Ext5>, Ext5)],
    t: &mut T,
) -> Result<(), WhirError> {
    if claims.is_empty() || claims.len() > MAX_CLAIMS || claims.iter().any(|(z, _)| z.len() != params.num_vars()) {
        return Err(WhirError::Claims);
    }
    if commitment.tree_nonce.is_some() != params.zk() {
        return Err(WhirError::Shape);
    }
    t.absorb_bytes(b"whir/params", &params.descriptor_for::<H>());
    t.absorb_bytes(b"whir/commitment", &commitment.to_bytes());
    t.absorb_words(b"whir/claims", &[claims.len() as u64]);
    for (z, v) in claims {
        t.absorb_field(b"whir/claim-point", z);
        t.absorb_field(b"whir/claim-value", &[*v]);
    }
    Ok(())
}

/// `n` challenges of `Ext5`.
pub(crate) fn draw_exts<T: WordChannel>(t: &mut T, n: usize) -> Vec<Ext5> {
    (0..n).map(|_| t.challenge::<Ext5>()).collect()
}

/// A uniform index in `[0, 2^bits)`: the low `bits` bits of one drawn word.
pub(crate) fn draw_index<T: WordChannel>(t: &mut T, bits: usize) -> usize {
    assert!(bits < 64);
    if bits == 0 {
        return 0;
    }
    (t.draw_word() & ((1u64 << bits) - 1)) as usize
}

/// The weight point of a claim: `z`, followed by zeros for the blinding variables.
pub(crate) fn claim_point(z: &[Ext5], vars: usize) -> Vec<Ext5> {
    let mut p = z.to_vec();
    p.resize(vars, Ext5::ZERO);
    p
}

/// The round's fiber queries, sorted and deduplicated.
/// Test-only: `UNGROUND` makes the prover send nonce `0` without searching, `UNCHECKED` makes
/// [`check_grinding`] absorb the nonce and squeeze as usual but skip the zero-bits comparison
/// (a verifier without proof of work).
#[cfg(test)]
pub(crate) mod grind_hooks {
    use std::cell::Cell;
    thread_local! {
        pub static UNGROUND: Cell<bool> = const { Cell::new(false) };
        pub static UNCHECKED: Cell<bool> = const { Cell::new(false) };
    }
    pub fn unground() -> bool {
        UNGROUND.with(|c| c.get())
    }
    pub fn unchecked() -> bool {
        UNCHECKED.with(|c| c.get())
    }
}

/// The proof-of-work step of a round's query challenge, run before [`sample_queries`]: without
/// grinding there is no nonce and the transcript is untouched; with `g = spec.grind_bits` the
/// nonce is absorbed and the next squeezed word must have its low `g` bits zero (the queries
/// come from the rest of the same squeeze).
pub(crate) fn check_grinding<T: WordChannel>(t: &mut T, spec: &RoundSpec, nonce: Option<u64>, round: usize) -> Result<(), WhirError> {
    match (spec.grind_bits, nonce) {
        (0, None) => Ok(()),
        (0, Some(_)) | (_, None) => Err(WhirError::Shape),
        (g, _) if g > crate::schedule::MAX_GRIND_BITS => Err(WhirError::Shape),
        (g, Some(n)) => {
            t.absorb_words(b"whir/pow", &[n]);
            let w = t.draw_word();
            #[cfg(test)]
            if grind_hooks::unchecked() {
                return Ok(());
            }
            if w & ((1u64 << g) - 1) == 0 { Ok(()) } else { Err(WhirError::ProofOfWork { round }) }
        }
    }
}

/// The smallest nonce passing [`check_grinding`] from transcript state `t`, searched via
/// multi-way SIMD Keccak on the shared persistent `dsig_field::par` thread pool; `None` without
/// grinding.
pub(crate) fn find_grinding_nonce<T: WordChannel>(t: &T, spec: &RoundSpec) -> Option<u64> {
    let g = spec.grind_bits;
    if g == 0 {
        return None;
    }
    assert!(g <= crate::schedule::MAX_GRIND_BITS, "grinding bits {g} above MAX_GRIND_BITS");
    #[cfg(test)]
    if grind_hooks::unground() {
        return Some(0);
    }
    Some(t.find_pow_nonce(b"whir/pow", g as u32, None))
}

pub(crate) fn sample_queries<T: WordChannel>(t: &mut T, spec: &RoundSpec) -> Vec<usize> {
    let bits = spec.log_domain - spec.fold_vars;
    let mut q: Vec<usize> = (0..spec.queries).map(|_| draw_index(t, bits)).collect();
    q.sort_unstable();
    q.dedup();
    q
}

/// Check an opening of round `round` against `root` and return the folded value
/// of every queried fiber (plus `beta` times its mask value in the zero-knowledge initial round).
#[allow(clippy::too_many_arguments)]
pub(crate) fn folded_values<H: WhirHash>(
    params: &WhirParams,
    round: usize,
    root: &H::Digest,
    nonce: Option<&[u8; 32]>,
    opening: &Opening<H>,
    queries: &[usize],
    r: &[Ext5],
    beta: Option<Ext5>,
) -> Result<Vec<Ext5>, WhirError> {
    folded_values_at(
        params.schedule.rounds[round],
        round,
        round == 0 && params.zk(),
        root,
        nonce,
        opening,
        queries,
        r,
        beta,
    )
}

/// [`folded_values`] for an explicit round `spec` (`zk0`: the zero-knowledge initial round, whose
/// leaves carry base values, a salt and a mask value); `round` labels a Merkle failure.
#[allow(clippy::too_many_arguments)]
pub(crate) fn folded_values_at<H: WhirHash>(
    spec: RoundSpec,
    round: usize,
    zk0: bool,
    root: &H::Digest,
    nonce: Option<&[u8; 32]>,
    opening: &Opening<H>,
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
    for (k, &q) in queries.iter().enumerate() {
        let range = k * width..(k + 1) * width;
        let digest = if round == 0 {
            if zk0 {
                H::leaf0(nonce, Some(&opening.salts[k]), &opening.base[range], Some(opening.ext[k]))
            } else {
                H::leaf0(None, None, &opening.base[range], None)
            }
        } else {
            H::leaf_ext(&opening.ext[range])
        };
        leaves.push((q, digest));
    }
    let height = spec.log_domain - spec.fold_vars;
    if H::root_from_opening(height, &leaves, &opening.siblings).as_ref() != Some(root) {
        return Err(WhirError::Merkle { round });
    }
    Ok(fold_opened(spec, opening, queries, r, if zk0 { beta } else { None }))
}

/// At y = x^(2^k) in the next domain, the shift value is exactly the
/// current fiber folded with these k challenges (plus beta R(y) for the
/// hiding first round). The prover already has this fiber in the opening.
/// The verifier checks the shape and authenticates it before calling here.
/// Final syndrome-compressed openings use their separate recovery path.
pub(crate) fn fold_opened<H: WhirHash>(
    spec: RoundSpec,
    opening: &Opening<H>,
    queries: &[usize],
    r: &[Ext5],
    beta: Option<Ext5>,
) -> Vec<Ext5> {
    let width = 1usize << spec.fold_vars;
    let mut lifted = Vec::new();
    queries.iter().enumerate().map(|(k, &q)| {
        let range = k * width..(k + 1) * width;
        let fiber = if opening.base.is_empty() {
            &opening.ext[range]
        } else {
            lifted.clear();
            lifted.extend(opening.base[range].iter().copied().map(Ext5::from_base));
            &lifted[..]
        };
        let (x0, zeta) = fiber_base(spec.log_domain, spec.fold_vars, q);
        let value = fold_fiber(fiber, x0, zeta, r);
        match beta {
            Some(b) => value + b * opening.ext[k],
            None => value,
        }
    }).collect()
}

/// Verify a compressed final-round (`round > 0`, `Ext5` leaves) opening where each queried leaf
/// omits the canonical pivot entry and the verifier recovers it from `expected_ys[k] = final_poly(y_k)`
/// before checking the Merkle root.
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_compressed_final<H: WhirHash>(
    spec: RoundSpec,
    round: usize,
    root: &H::Digest,
    opening: &Opening<H>,
    queries: &[usize],
    r: &[Ext5],
    final_poly: &[Ext5],
) -> Result<(), WhirError> {
    let (d, width) = (queries.len(), 1usize << spec.fold_vars);
    let sent = width - 1;
    if !opening.base.is_empty() || opening.ext.len() != d * sent || !opening.salts.is_empty() {
        return Err(WhirError::Shape);
    }
    let mut leaves = Vec::with_capacity(d);
    for (k, &q) in queries.iter().enumerate() {
        let reduced = &opening.ext[k * sent..(k + 1) * sent];
        let y = Ext5::from_base(fiber_point(spec.log_domain, spec.fold_vars, q));
        let expected = horner(final_poly, y);
        let (x0, zeta) = fiber_base(spec.log_domain, spec.fold_vars, q);
        let full = recover_folded_leaf(reduced, expected, x0, zeta, r);
        let digest = H::leaf_ext(&full);
        leaves.push((q, digest));
    }
    let height = spec.log_domain - spec.fold_vars;
    if H::root_from_opening(height, &leaves, &opening.siblings).as_ref() != Some(root) {
        return Err(WhirError::Merkle { round });
    }
    Ok(())
}

/// Verify `proof` for `claims` against `commitment` (see [`crate::open`] for the transcript), in
/// the hash mode `H` of both.
///
/// The statement is bound and the schedule checked here; the rounds are checked by the verifier
/// compiled from `Dsig.Verifier.WhirC` ([`crate::lean_arena`]).
pub fn verify<T: WordChannel, H: WhirHash>(
    params: &WhirParams,
    commitment: &Commitment<H>,
    claims: &[(Vec<Ext5>, Ext5)],
    proof: &WhirProof<H>,
    transcript: &mut T,
) -> Result<(), WhirError> {
    bind_statement(params, commitment, claims, transcript)?;
    check_canonical(&params.schedule, params.zk(), 1)?;
    crate::lean_arena::verify_rounds::<H>(
        &params.schedule,
        params.zk(),
        commitment.root,
        commitment.tree_nonce.as_ref(),
        claims,
        proof,
        transcript,
        false,
        None,
    )
}

/// Verify the WHIR rounds after the caller has absorbed the schedule descriptor, initial
/// commitment root and evaluation claims.
///
/// `round0_fold` handles round 0's Merkle opening and fiber folding (multi-party collaborative
/// WHIR openings); everything else is the compiled verifier's ([`crate::lean_arena`]).
pub fn verify_rounds_with_round0<T: WordChannel>(
    s: &crate::schedule::Schedule,
    zk: bool,
    root0: Digest,
    claims: &[(Vec<Ext5>, Ext5)],
    proof: &WhirProof,
    transcript: &mut T,
    mut round0_fold: impl FnMut(&RoundSpec, &Opening, &[usize], &[Ext5], Option<Ext5>, &Digest) -> Result<Vec<Ext5>, WhirError>,
) -> Result<(), WhirError> {
    rounds_with_round0(s, zk, root0, claims, proof, transcript, false, &mut round0_fold)
}

/// Like [`verify_rounds_with_round0`], when `claims` are NOT yet absorbed by the caller (used by
/// protocols that bind their own schedule/root header before calling WHIR claims absorption).
pub fn verify_claims_and_rounds_with_round0<T: WordChannel>(
    s: &crate::schedule::Schedule,
    zk: bool,
    root0: Digest,
    claims: &[(Vec<Ext5>, Ext5)],
    proof: &WhirProof,
    transcript: &mut T,
    mut round0_fold: impl FnMut(&RoundSpec, &Opening, &[usize], &[Ext5], Option<Ext5>, &Digest) -> Result<Vec<Ext5>, WhirError>,
) -> Result<(), WhirError> {
    rounds_with_round0(s, zk, root0, claims, proof, transcript, true, &mut round0_fold)
}

#[allow(clippy::too_many_arguments)]
fn rounds_with_round0(
    s: &crate::schedule::Schedule,
    zk: bool,
    root0: Digest,
    claims: &[(Vec<Ext5>, Ext5)],
    proof: &WhirProof,
    transcript: &mut dyn WordChannel,
    absorb_claims: bool,
    round0_fold: &mut dyn FnMut(&RoundSpec, &Opening, &[usize], &[Ext5], Option<Ext5>, &Digest) -> Result<Vec<Ext5>, WhirError>,
) -> Result<(), WhirError> {
    check_canonical(s, zk, 1)?;
    let mut check = |queries: &[usize], r: &[Ext5], beta: Option<Ext5>| match (s.rounds.first(), proof.rounds.first()) {
        (Some(spec), Some(rp)) => round0_fold(spec, &rp.opening, queries, r, beta, &root0),
        _ => Err(WhirError::Shape),
    };
    crate::lean_arena::verify_rounds::<TurboShake400>(s, zk, root0, None, claims, proof, transcript, absorb_claims, Some(&mut check))
}

/// `s` is the schedule its own plan gives for `rows` committed rows
/// ([`crate::schedule::Schedule::from_plan_rows`]; `rows = 1` is a plain schedule).
pub(crate) fn check_canonical(s: &crate::schedule::Schedule, zk: bool, rows: usize) -> Result<(), WhirError> {
    let first = s.rounds.first().ok_or(WhirError::Shape)?;
    if zk != s.config.zk || s.rounds.len() > dsig_field::fp::TWO_ADICITY
        || s.rounds.iter().any(|r| r.grind_bits != first.grind_bits)
    {
        return Err(WhirError::Shape);
    }
    let domains = s.rounds.iter().map(|r| r.log_domain).collect();
    let folds = s.rounds.iter().map(|r| r.fold_vars).collect();
    let canonical = crate::schedule::Schedule::from_plan_rows(s.config, domains, folds, first.grind_bits, rows)
        .map_err(|_| WhirError::Shape)?;
    if *s == canonical { Ok(()) } else { Err(WhirError::Shape) }
}

/// The rounds of a proof whose statement is the weighted claim `sum_j coef_j P(point_j) = sigma`
/// of `terms` on the committed polynomial `P`: every sumcheck, shift and final check. `s` has
/// passed [`check_canonical`], and the transcript holds the statement and everything `terms` and
/// `sigma` were derived from.
///
/// This is the round loop of the lifted opening ([`crate::lift`]), whose statement is not a list
/// of claims; a single opening's rounds are the compiled verifier's ([`verify`]).
#[allow(clippy::too_many_arguments)]
pub(crate) fn verify_rounds_core<T: WordChannel, H: WhirHash>(
    s: &crate::schedule::Schedule,
    zk: bool,
    root0: H::Digest,
    mut terms: Vec<Term>,
    mut sigma: Ext5,
    proof: &WhirProof<H>,
    t: &mut T,
    round0_fold: &mut impl FnMut(&RoundSpec, &Opening<H>, &[usize], &[Ext5], Option<Ext5>, &H::Digest) -> Result<Vec<Ext5>, WhirError>,
) -> Result<(), WhirError> {
    let m = s.vars;
    let nonces = if s.rounds[0].grind_bits > 0 { s.rounds.len() } else { 0 };
    if proof.rounds.len() != s.rounds.len() || proof.final_poly.len() != s.final_dim || proof.pow_nonces.len() != nonces {
        return Err(WhirError::Shape);
    }
    let mut r_all = Vec::with_capacity(m);
    let mut root = root0;
    let last = s.rounds.len() - 1;
    let fake_params = WhirParams { schedule: s.clone() };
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
            t.absorb_field(b"whir/mask", &[mu]);
            let beta = t.challenge::<Ext5>();
            sigma += beta * mu;
            beta
        });
        if i < last {
            let next_root = rp.next_root.expect("shape checked");
            t.absorb_bytes(b"whir/root", next_root.as_ref());
            let omegas = draw_exts(t, spec.ood_next);
            t.absorb_field(b"whir/ood", &rp.next_ood);
            check_grinding(t, spec, proof.pow_nonces.get(i).copied(), i)?;
            let queries = sample_queries(t, spec);
            let shift = if i == 0 {
                round0_fold(spec, &rp.opening, &queries, &r, beta, &root)?
            } else {
                folded_values(&fake_params, i, &root, None, &rp.opening, &queries, &r, beta)?
            };
            if shift.len() != queries.len() {
                return Err(WhirError::Shape);
            }
            let gamma = t.challenge::<Ext5>();
            let cs = powers_from_one(gamma, omegas.len() + queries.len());
            let offset = r_all.len();
            let ys = queries.iter().map(|&q| Ext5::from_base(fiber_point(spec.log_domain, spec.fold_vars, q)));
            for ((c, v), y) in cs.iter().zip(rp.next_ood.iter().chain(&shift)).zip(omegas.iter().copied().chain(ys)) {
                sigma += *c * *v;
                terms.push(Term { coef: *c, offset, point: pow_point(y, m - offset) });
            }
            root = next_root;
        } else {
            t.absorb_field(b"whir/final", &proof.final_poly);
            check_grinding(t, spec, proof.pow_nonces.get(i).copied(), i)?;
            let queries = sample_queries(t, spec);
            if i == 0 || !H::COMPRESSED_FINAL_LEAVES {
                let folded = if i == 0 {
                    round0_fold(spec, &rp.opening, &queries, &r, beta, &root)?
                } else {
                    folded_values(&fake_params, i, &root, None, &rp.opening, &queries, &r, beta)?
                };
                if folded.len() != queries.len() {
                    return Err(WhirError::Shape);
                }
                for (&q, v) in queries.iter().zip(&folded) {
                    let y = Ext5::from_base(fiber_point(spec.log_domain, spec.fold_vars, q));
                    if horner(&proof.final_poly, y) != *v {
                        return Err(WhirError::FinalFold);
                    }
                }
            } else {
                verify_compressed_final::<H>(*spec, i, &root, &rp.opening, &queries, &r, &proof.final_poly)?;
            }
        }
    }
    if final_weighted_sum(&terms, &r_all, &proof.final_poly, s.final_vars) != sigma {
        return Err(WhirError::FinalClaim);
    }
    Ok(())
}

/// A single opening's verifier written on the round loop the lifted opening keeps
/// ([`verify_rounds_core`]), the tests' reference for [`verify`]: the statement bound, the claims
/// and the out-of-domain answers combined into terms, then that loop with round `0` checked by
/// [`folded_values`].
#[cfg(test)]
pub(crate) fn verify_by_round_loop<T: WordChannel, H: WhirHash>(
    params: &WhirParams,
    commitment: &Commitment<H>,
    claims: &[(Vec<Ext5>, Ext5)],
    proof: &WhirProof<H>,
    t: &mut T,
) -> Result<(), WhirError> {
    bind_statement(params, commitment, claims, t)?;
    let s = &params.schedule;
    check_canonical(s, params.zk(), 1)?;
    if claims.is_empty() || claims.len() > MAX_CLAIMS || claims.iter().any(|(z, _)| z.len() != s.config.num_vars) {
        return Err(WhirError::Claims);
    }
    if proof.ood.len() != s.ood0 {
        return Err(WhirError::Shape);
    }
    let omegas = draw_exts(t, s.ood0);
    t.absorb_field(b"whir/ood", &proof.ood);
    let gamma = t.challenge::<Ext5>();
    let points = claims.iter().map(|(z, _)| claim_point(z, s.vars)).chain(omegas.iter().map(|w| pow_point(*w, s.vars)));
    let values = claims.iter().map(|c| c.1).chain(proof.ood.iter().copied());
    let (mut coef, mut sigma, mut terms) = (Ext5::ONE, Ext5::ZERO, Vec::new());
    for (point, v) in points.zip(values) {
        sigma += coef * v;
        terms.push(Term { coef, offset: 0, point });
        coef *= gamma;
    }
    let nonce = commitment.tree_nonce.as_ref();
    verify_rounds_core(s, params.zk(), commitment.root, terms, sigma, proof, t, &mut |_, opening, queries, r, beta, root| {
        folded_values(params, 0, root, nonce, opening, queries, r, beta)
    })
}

#[cfg(test)]
mod grinding_tests {
    use super::grind_hooks::{UNCHECKED, UNGROUND};
    use crate::schedule::{Config, DEFAULT_FOLD, DEFAULT_TARGET_BITS};
    use super::check_grinding;
    use crate::{Commitment, WhirError, WhirParams, WhirProof, commit, open, verify};
    use dsig_field::poly::mle_eval_base;
    use dsig_field::rng::XofRng;
    use dsig_field::{Ext5, Fp, Transcript};

    type Claims = Vec<(Vec<Ext5>, Ext5)>;

    /// The shipped hiding plan of `2^12` variables with `grind` bits on every query challenge.
    fn params(grind: usize) -> WhirParams {
        let n = 12;
        let p = crate::plans::plan(n, true).unwrap();
        let cfg = Config { num_vars: n, fold: DEFAULT_FOLD, regime: p.regime, target_bits: DEFAULT_TARGET_BITS, zk: true };
        WhirParams::with_plan_domains_grinding(cfg, p.log_domains.to_vec(), p.folds.to_vec(), grind).unwrap()
    }

    fn instance(p: &WhirParams, seed: u8) -> (Commitment, Claims, WhirProof) {
        let n = p.num_vars();
        let mut rng = XofRng::from_seed([seed; 32]);
        let evals: Vec<Fp> = (0..1usize << n).map(|_| rng.fp()).collect();
        let (c, st) = commit(p, &evals, &mut rng);
        let claims: Claims = (0..2)
            .map(|_| {
                let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
                let v = mle_eval_base(&evals, &z);
                (z, v)
            })
            .collect();
        let proof = open(p, st, &claims, &mut Transcript::new(b"grind")).unwrap();
        (c, claims, proof)
    }

    fn check(p: &WhirParams, c: &Commitment, claims: &Claims, proof: &WhirProof) -> Result<(), WhirError> {
        verify(p, c, claims, proof, &mut Transcript::new(b"grind"))
    }

    #[test]
    fn custom_round_zero_rejects_invalid_schedules_and_claims() {
        let p = params(0);
        let (commit, claims, proof) = instance(&p, 63);
        let check = |s: &crate::schedule::Schedule, zk, claims: &[(Vec<Ext5>, Ext5)]| {
            super::verify_claims_and_rounds_with_round0(s, zk, commit.root, claims, &proof,
                &mut Transcript::new(b"check-round-zero"), |_, _, _, _, _, _| panic!("invalid inputs reached round zero"))
        };
        let mut wrong = p.schedule.clone();
        wrong.rounds[1].grind_bits = 1;
        assert_eq!(check(&wrong, true, &claims), Err(WhirError::Shape));
        wrong.rounds.clear();
        assert_eq!(check(&wrong, true, &claims), Err(WhirError::Shape));
        assert_eq!(check(&p.schedule, false, &claims), Err(WhirError::Shape));
        assert_eq!(check(&p.schedule, true, &[]), Err(WhirError::Claims));
        assert_eq!(check(&p.schedule, true, &[(vec![], Ext5::ZERO)]), Err(WhirError::Claims));
    }

    #[test]
    fn ground_proof_verifies_round_trips_and_fits_its_bound() {
        let p = params(10);
        let (c, claims, proof) = instance(&p, 1);
        assert_eq!(proof.pow_nonces.len(), p.schedule.rounds.len());
        assert_eq!(check(&p, &c, &claims, &proof), Ok(()));
        let bytes = proof.to_bytes();
        assert!(bytes.len() <= p.schedule.proof_bytes_max);
        assert_eq!(WhirProof::from_bytes(&bytes).as_ref(), Ok(&proof));
        // Fewer queries in every round than the same plan without grinding.
        let plain = params(0);
        for (g, r) in p.schedule.rounds.iter().zip(&plain.schedule.rounds) {
            assert!(g.queries < r.queries, "{} !< {}", g.queries, r.queries);
        }
    }

    /// A prover that skips the search sends nonce 0 and derives its queries from it, so the
    /// proof is consistent in every other respect; only the zero-bits check refuses it.
    #[test]
    fn unground_nonce_is_refused_and_accepted_without_the_check() {
        let p = params(10);
        UNGROUND.with(|c| c.set(true));
        UNCHECKED.with(|c| c.set(true));
        let (c, claims, proof) = instance(&p, 2);
        UNGROUND.with(|c| c.set(false));
        // `UNCHECKED` reaches the handwritten round loop, not the compiled verifier.
        let by_loop = super::verify_by_round_loop(&p, &c, &claims, &proof, &mut Transcript::new(b"grind"));
        assert_eq!(by_loop, Ok(()), "a round loop without proof of work accepts it");
        UNCHECKED.with(|c| c.set(false));
        // Nonce 0 passes 10 zero bits with probability 2^-10 per round; the seed is fixed.
        assert!(matches!(check(&p, &c, &claims, &proof), Err(WhirError::ProofOfWork { .. })));
    }

    #[test]
    fn changed_missing_or_extra_nonce_is_refused() {
        let p = params(10);
        let (c, claims, proof) = instance(&p, 3);
        // A changed nonce is refused at its own round's zero-bits check, before the queries it
        // moves are looked at (each flip passes the 10 bits with probability 2^-10; the seed is
        // fixed).
        for i in 0..proof.pow_nonces.len() {
            let mut bad = proof.clone();
            bad.pow_nonces[i] ^= 1;
            assert_eq!(check(&p, &c, &claims, &bad), Err(WhirError::ProofOfWork { round: i }), "round {i}");
        }
        let mut bad = proof.clone();
        bad.pow_nonces.pop();
        assert_eq!(check(&p, &c, &claims, &bad), Err(WhirError::Shape));
        let mut bad = proof.clone();
        bad.pow_nonces.push(0);
        assert_eq!(check(&p, &c, &claims, &bad), Err(WhirError::Shape));
        // A proof made without grinding is refused by the grinding schedule, and the converse.
        let plain = params(0);
        let (c0, claims0, proof0) = instance(&plain, 3);
        assert_eq!(check(&plain, &c0, &claims0, &proof0), Ok(()));
        let mut stripped = proof.clone();
        stripped.pow_nonces.clear();
        assert_eq!(check(&p, &c, &claims, &stripped), Err(WhirError::Shape));
        let mut added = proof0.clone();
        added.pow_nonces = vec![0; plain.schedule.rounds.len()];
        assert_eq!(check(&plain, &c0, &claims0, &added), Err(WhirError::Shape));
    }

    #[test]
    fn nonce_section_decodes_strictly() {
        let p = params(10);
        let (_, _, proof) = instance(&p, 4);
        let bytes = proof.to_bytes();
        // The section is the last 4 + 8 r bytes.
        let r = proof.pow_nonces.len();
        let cut = bytes.len() - (4 + 8 * r);
        let mut empty_section = bytes[..cut].to_vec();
        empty_section.extend_from_slice(&0u32.to_le_bytes());
        assert_eq!(WhirProof::from_bytes(&empty_section), Err(WhirError::Encoding), "a present section must hold a nonce");
        assert_eq!(WhirProof::from_bytes(&bytes[..bytes.len() - 1]), Err(WhirError::Encoding));
        let mut trailing = bytes.clone();
        trailing.push(0);
        assert_eq!(WhirProof::from_bytes(&trailing), Err(WhirError::Encoding));
        let none = WhirProof::from_bytes(&bytes[..cut]).unwrap();
        assert!(none.pow_nonces.is_empty());
    }

    #[test]
    fn descriptor_binds_grinding_and_is_unchanged_without_it() {
        let plain = params(0);
        let shipped = WhirParams::new(12, true).unwrap();
        assert_eq!(params(crate::schedule::DEFAULT_GRIND_BITS).descriptor(), shipped.descriptor());
        assert!(!plain.descriptor().windows(8).any(|w| w == b"whir/pow"));
        assert_ne!(params(10).descriptor(), params(11).descriptor());
        assert_ne!(params(10).descriptor(), plain.descriptor());
        // Every round's bits are bound, not only round 0's.
        let mut mixed = params(10);
        mixed.schedule.rounds[1].grind_bits = 11;
        assert_ne!(mixed.descriptor(), params(10).descriptor());
        let mut late = params(0);
        late.schedule.rounds[1].grind_bits = 10;
        assert_ne!(late.descriptor(), plain.descriptor());
    }

    #[test]
    fn nonce_search_is_the_smallest_passing_nonce_for_any_thread_count() {
        let p = params(12);
        let spec = p.schedule.rounds[0];
        let t = Transcript::new(b"search");
        let passes = |n: u64| {
            let mut x = t.clone();
            check_grinding(&mut x, &spec, Some(n), 0).is_ok()
        };
        let smallest = (0..).find(|&n| passes(n)).unwrap();
        assert_eq!(super::find_grinding_nonce(&t, &spec), Some(smallest));
        for threads in [1usize, 3, 8] {
            assert_eq!(
                t.find_pow_nonce(b"whir/pow", spec.grind_bits as u32, Some(threads)),
                smallest,
                "{threads} threads"
            );
        }
        let mut over = spec;
        over.grind_bits = crate::schedule::MAX_GRIND_BITS + 1;
        assert_eq!(check_grinding(&mut t.clone(), &over, Some(0), 0), Err(WhirError::Shape));
    }
}
