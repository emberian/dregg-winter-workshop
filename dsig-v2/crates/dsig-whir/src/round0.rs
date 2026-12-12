//! Single-round hiding WHIR Round-0 commitment, fold, and monomial-weight primitives for hybrid
//! tail openings (`WHIR-Round0` + non-Merkle algebraic/lattice tail).
//!
//! Each commitment runs standard zero-knowledge WHIR Round-0 ([`crate::zk`]): blinded monomial
//! coefficients `Z = f + X^N B`, random `Ext5` mask `R` of dimension `D_1 = ceil((N + b) / 2^k)`,
//! 400-bit (`50 B`) salted Merkle tree over the folding fibers, `ZK_OOD = 2` out-of-domain points,
//! `k` sumcheck fold rounds, and mask line `g = Fold(Z, r) + beta R` with claim
//! `<g, W> = sigma + beta mu`. By Lemma D of [`crate::zk`], `g` is statistically uniform subject
//! to its Round-0 linear claim (`<= 2^-240` distance), so any subsequent public-coin commitment
//! and opening on `g`'s `D_1` monomial coefficients preserves statistical HVZK with zero extra
//! masking.

use dsig_field::pack::{BitReader, BitWriter, EXT5_BITS};
use dsig_field::poly::eq_eval;
use dsig_field::{Ext5, Fp, WordChannel, par};

use crate::domain::{fiber_point, mono_entries, pow_point};
use crate::merkle::DIGEST_BYTES;
use crate::params::WhirParams;
use crate::proof::{Commitment, Opening, SALT_BYTES, WhirError};
use crate::prover::{Oracle, ProverState, round0};
use crate::schedule::{
    Config, DEFAULT_TARGET_BITS, FIELD_BITS, LOG_QUERY_BUDGET, MAX_CLAIMS, MAX_GRIND_BITS,
    RbrTerm, Regime, RoundSpec, Schedule, ScheduleError, TermKind, ZK_MAX_RATE, ZK_OOD,
    classical_bits, min_queries_grinding, qrom_bits, radius, required_rbr_bits, sum_bits,
};
use crate::sumcheck::{Term, sumcheck_step};
use crate::verifier::{
    bind_statement, check_grinding, claim_point, draw_exts, find_grinding_nonce, folded_values_at,
    sample_queries,
};

/// Construct a validated single-round hiding [`WhirParams`] for `(num_vars, log_domain, fold_vars)`
/// under [`Regime::JohnsonLinear`] (`[DKT26]`) with `grind` PoW bits and `union_ways` commitments
/// sharing the shift PoW round (`shift_target = rbr_target + log2(union_ways)`).
///
/// Enforces every Round-0 RBR term (`OutOfDomain`, `Combine`, `Fold`, `MaskLine`) `>= rbr_target`
/// and the shift query term `>= shift_target` over 400-bit Merkle trees, targeting `>= 128`
/// `[CDHZ25]` QROM bits across `total_challenge_rounds` interactive challenge rounds.
pub fn round0_params(
    num_vars: usize,
    log_domain: usize,
    fold_vars: usize,
    grind: usize,
    union_ways: usize,
    total_challenge_rounds: usize,
) -> Result<WhirParams, ScheduleError> {
    if !(1..=8).contains(&fold_vars) {
        return Err(ScheduleError::Fold);
    }
    if grind > MAX_GRIND_BITS || union_ways == 0 {
        return Err(ScheduleError::Grinding);
    }
    if num_vars + 1 >= log_domain || log_domain > dsig_field::fp::TWO_ADICITY || log_domain - fold_vars > 28 {
        return Err(ScheduleError::Size);
    }

    let rbr_target = required_rbr_bits(DEFAULT_TARGET_BITS, total_challenge_rounds, LOG_QUERY_BUDGET);
    let shift_target = rbr_target + (union_ways as f64).log2();
    let base = 1usize << num_vars;
    let fibers = 1usize << (log_domain - fold_vars);
    let width = 1usize << fold_vars;
    // Combination error for the batching challenge `gamma` over the extracted exact tail polynomials
    // (list size 1): at most `1024` shift + sumcheck claims -> `FIELD_BITS - 10`.
    let shift_field_bits = FIELD_BITS - 10.0;

    let mut best: Option<(usize, RoundSpec, usize, f64, Vec<RbrTerm>)> = None;

    for eta_j in 1..1024usize {
        let mut t0 = 60usize;
        let mut converged = None;
        for _ in 0..10 {
            let blind = width * (t0.min(fibers) + 10);
            let dim = base + blind;
            let rho = (dim as f64) / ((1u64 << log_domain) as f64);
            if rho >= ZK_MAX_RATE {
                break;
            }
            let eta = rho.sqrt() * (eta_j as f64) / 1024.0;
            if rho.sqrt() + eta >= 1.0 {
                break;
            }
            let r = radius(Regime::JohnsonLinear, rho, log_domain, eta, fold_vars);
            let ood_bits =
                (ZK_OOD as f64) * (FIELD_BITS - (dim as f64).log2()) - (r.list * r.list / 2.0).log2();
            let comb_bits = FIELD_BITS - (r.list * (MAX_CLAIMS + ZK_OOD) as f64).log2();
            let fold_bits = sum_bits(FIELD_BITS - (3.0 * r.list).log2(), r.mca_bits);
            let mask_bits = sum_bits(FIELD_BITS - (r.list + 1.0).log2(), r.mca_bits);
            let min_non_shift = ood_bits.min(comb_bits).min(fold_bits).min(mask_bits);
            if min_non_shift < rbr_target {
                break;
            }
            let Some(new_t0) = min_queries_grinding(r.per_query_bits, shift_field_bits, shift_target, grind)
            else {
                break;
            };
            if new_t0 == t0 {
                let shift_bits = sum_bits(
                    t0 as f64 * r.per_query_bits + grind as f64,
                    shift_field_bits,
                );
                let mut terms = vec![
                    RbrTerm { round: 0, kind: TermKind::OutOfDomain, bits: ood_bits },
                    RbrTerm { round: 0, kind: TermKind::Combine, bits: comb_bits },
                    RbrTerm { round: 0, kind: TermKind::MaskLine, bits: mask_bits },
                    RbrTerm { round: 0, kind: TermKind::Shift, bits: shift_bits - (union_ways as f64).log2() },
                ];
                for j in 0..fold_vars {
                    terms.push(RbrTerm { round: 0, kind: TermKind::Fold(j), bits: fold_bits });
                }
                let min_rbr = terms.iter().map(|t| t.bits).fold(f64::INFINITY, f64::min);
                let spec = RoundSpec {
                    fold_vars,
                    log_domain,
                    dim,
                    queries: t0,
                    ood_next: 0,
                    rate: rho,
                    delta: r.delta,
                    eta,
                    list: r.list,
                    per_query_bits: r.per_query_bits,
                    grind_bits: grind,
                };
                converged = Some((t0, spec, blind, min_rbr, terms));
                break;
            }
            t0 = new_t0;
        }
        if let Some(cand) = converged {
            let better = match &best {
                None => true,
                Some(cur) => cand.0 < cur.0 || (cand.0 == cur.0 && cand.3 > cur.3),
            };
            if better {
                best = Some(cand);
            }
        }
    }

    let (_, spec, blind_cells, rbr_bits, terms) = best.ok_or(ScheduleError::Infeasible { round: 0 })?;
    let vars = (spec.dim.next_power_of_two().trailing_zeros() as usize).max(num_vars + 1);
    if fold_vars >= vars {
        return Err(ScheduleError::Size);
    }
    let mask_dim = spec.dim.div_ceil(width);
    let final_vars = vars - fold_vars;
    let qrom = qrom_bits(rbr_bits, total_challenge_rounds, LOG_QUERY_BUDGET);
    if qrom < DEFAULT_TARGET_BITS {
        return Err(ScheduleError::QromHypotheses);
    }
    let schedule = Schedule {
        config: Config {
            num_vars,
            fold: fold_vars,
            regime: Regime::JohnsonLinear,
            target_bits: DEFAULT_TARGET_BITS,
            zk: true,
        },
        vars,
        blind_cells,
        mask_dim,
        ood0: ZK_OOD,
        rounds: vec![spec],
        final_vars,
        final_dim: mask_dim,
        terms,
        required_rbr_bits: rbr_target,
        rbr_bits,
        qrom_bits: qrom,
        classical_bits: classical_bits(rbr_bits, LOG_QUERY_BUDGET),
        challenge_rounds: total_challenge_rounds,
        proof_bytes_max: 0,
    };
    Ok(WhirParams { schedule })
}

/// Output of Round-0 proving for one commitment, ready to feed into a tail PCS.
pub struct Round0Folded {
    pub ood: Vec<Ext5>,
    pub sumcheck0: Vec<[Ext5; 2]>,
    pub mask0: Ext5,
    /// Monomial coefficients `g[0..D_1]` of `Fold(Z, r) + beta R`.
    pub coef: Vec<Ext5>,
    /// Claimed weighted sum `<hyp(g), W> = sigma + beta mu`.
    pub sigma: Ext5,
    pub r: Vec<Ext5>,
    pub beta: Ext5,
    /// Round-0 weight terms (`claims` then `ood`, weighted by powers of `gamma`).
    pub terms: Vec<Term>,
}

/// Bind `(params, commitment, claims)` into `t` (identical to [`crate::open`]).
pub fn bind_round0<T: WordChannel>(
    params: &WhirParams,
    commitment: &Commitment,
    claims: &[(Vec<Ext5>, Ext5)],
    t: &mut T,
) -> Result<(), WhirError> {
    bind_statement(params, commitment, claims, t)
}

/// Run hiding Round-0 (`ood`, `k0` sumcheck rounds, `mask_claim`, `beta`) on `state`, consuming
/// `state`'s polynomial coefficients while keeping the initial codeword and Merkle tree alive for
/// [`open_round0_queries`].
pub fn prove_round0<T: WordChannel>(
    params: &WhirParams,
    state: &mut ProverState,
    claims: &[(Vec<Ext5>, Ext5)],
    t: &mut T,
) -> Result<Round0Folded, WhirError> {
    if *params != state.params || !params.zk() {
        return Err(WhirError::Shape);
    }
    let r0 = round0(params, state, claims, t);
    Ok(Round0Folded {
        ood: r0.ood,
        sumcheck0: r0.first.sumcheck,
        mask0: r0.first.mask_claim.expect("zk round0 produces mask claim"),
        coef: r0.coef,
        sigma: r0.sigma,
        r: r0.r,
        beta: r0.beta.expect("zk round0 produces beta"),
        terms: r0.terms,
    })
}

/// Open the queried Round-0 fibers of `state`.
pub fn open_round0_queries(state: &ProverState, queries: &[usize]) -> Opening {
    Oracle::Initial(state).open(queries)
}

/// Replay hiding Round-0 steps on the verifier, returning `(terms, sigma, r, beta)`.
pub fn verify_round0_steps<T: WordChannel>(
    params: &WhirParams,
    claims: &[(Vec<Ext5>, Ext5)],
    ood: &[Ext5],
    sumcheck0: &[[Ext5; 2]],
    mask0: Ext5,
    t: &mut T,
) -> Result<(Vec<Term>, Ext5, Vec<Ext5>, Ext5), WhirError> {
    let s = &params.schedule;
    let m = s.vars;
    let k0 = s.rounds[0].fold_vars;
    if !s.config.zk || ood.len() != s.ood0 || sumcheck0.len() != k0 {
        return Err(WhirError::Shape);
    }
    let omegas = draw_exts(t, s.ood0);
    t.absorb_field(b"whir/ood", ood);
    let gamma = t.challenge::<Ext5>();
    let mut points: Vec<Vec<Ext5>> = claims.iter().map(|(z, _)| claim_point(z, m)).collect();
    points.extend(omegas.iter().map(|w| pow_point(*w, m)));
    let values = claims.iter().map(|c| c.1).chain(ood.iter().copied());
    let mut coef = Ext5::ONE;
    let mut sigma = Ext5::ZERO;
    let mut terms = Vec::with_capacity(points.len());
    for (point, v) in points.into_iter().zip(values) {
        sigma += coef * v;
        terms.push(Term { coef, offset: 0, point });
        coef *= gamma;
    }
    let mut r = Vec::with_capacity(k0);
    for msg in sumcheck0 {
        let (ri, next) = sumcheck_step(t, sigma, *msg);
        sigma = next;
        r.push(ri);
    }
    t.absorb_field(b"whir/mask", &[mask0]);
    let beta = t.challenge::<Ext5>();
    sigma += beta * mask0;
    Ok((terms, sigma, r, beta))
}

/// Grind one PoW nonce for `spec` on `t` and absorb/check it.
pub fn grind_and_absorb<T: WordChannel>(t: &mut T, spec: &RoundSpec) -> u64 {
    let nonce = find_grinding_nonce(t, spec).expect("round0 tail uses grinding");
    check_grinding(t, spec, Some(nonce), 0).expect("fresh nonce passes check");
    nonce
}

/// Verify and absorb one PoW nonce for `spec` on `t`.
pub fn check_grind<T: WordChannel>(t: &mut T, spec: &RoundSpec, nonce: u64) -> Result<(), WhirError> {
    check_grinding(t, spec, Some(nonce), 0)
}

/// Sample sorted deduplicated Round-0 fiber query indices for `params` from `t`.
pub fn sample_round0_queries<T: WordChannel>(t: &mut T, params: &WhirParams) -> Vec<usize> {
    sample_queries(t, &params.schedule.rounds[0])
}

/// Verify Round-0 Merkle opening against `commitment` and return the folded values
/// `Fold(Z|fiber_q, r) + beta * R(y_q)` and corresponding domain points `y_q`.
pub fn verify_round0_opening(
    params: &WhirParams,
    commitment: &Commitment,
    opening: &Opening,
    queries: &[usize],
    r: &[Ext5],
    beta: Ext5,
) -> Result<(Vec<Fp>, Vec<Ext5>), WhirError> {
    let spec = params.schedule.rounds[0];
    let vals = folded_values_at(
        spec,
        0,
        true,
        &commitment.root,
        commitment.tree_nonce.as_ref(),
        opening,
        queries,
        r,
        Some(beta),
    )?;
    let ys: Vec<Fp> = queries.iter().map(|&q| fiber_point(spec.log_domain, spec.fold_vars, q)).collect();
    Ok((ys, vals))
}

/// Compute the exact monomial-coefficient weight vector `w_mono[0..dim_folded]` combining:
/// 1. `sc_scale * sum_{term in terms} term.coef * eq(term.point[..k0], r) * mono(term.point[k0..])`
///    (so `<coef, w_sc> == sc_scale * sigma`), and
/// 2. `sum_j shift_scales[j] * [1, y_j, y_j^2, ..., y_j^(dim_folded - 1)]`
///    (so `<coef, w_shift> == sum_j shift_scales[j] * horner(coef, y_j)`).
pub fn monomial_weights(
    terms: &[Term],
    r: &[Ext5],
    dim_folded: usize,
    sc_scale: Ext5,
    ys: &[Fp],
    shift_scales: &[Ext5],
) -> Vec<Ext5> {
    assert_eq!(ys.len(), shift_scales.len());
    let k0 = r.len();
    let mut w = vec![Ext5::ZERO; dim_folded];

    // 1. Sumcheck0 linear claim weights (sparse `mono_entries` for Boolean-indexed claims; OOD points
    //    are geometric progressions `(omega^(2^k0))^d`).
    if sc_scale != Ext5::ZERO {
        for term in terms {
            let scale = sc_scale * term.coef * eq_eval(&term.point[..k0], r);
            if scale == Ext5::ZERO {
                continue;
            }
            let tail = &term.point[k0..];
            // Detect `pow_point` (OOD terms): `tail[i] == tail[i-1]^2` for all `i >= 1`.
            let is_pow = !tail.is_empty()
                && tail.windows(2).all(|ab| ab[1] == ab[0].square());
            if is_pow {
                let base = tail[0];
                let chunk = 1usize << 11;
                par::for_each_chunk_mut(&mut w, chunk, |off, part| {
                    let mut cur = scale * base.pow(off as u64);
                    for slot in part {
                        *slot += cur;
                        cur *= base;
                    }
                });
            } else {
                for (d, mv) in mono_entries(tail, dim_folded) {
                    w[d] += scale * mv;
                }
            }
        }
    }

    // 2. Univariate shift evaluation weights `sum_j shift_scales[j] * y_j^d` (base-field powers!).
    if !ys.is_empty() {
        let chunk = 1usize << 11;
        par::for_each_chunk_mut(&mut w, chunk, |off, part| {
            let mut pows: Vec<Fp> = ys.iter().map(|y| y.pow(off as u64)).collect();
            for slot in part {
                let mut acc = Ext5::ZERO;
                for ((&s, p), &y) in shift_scales.iter().zip(pows.iter_mut()).zip(ys) {
                    acc += s.mul_base(*p);
                    *p *= y;
                }
                *slot += acc;
            }
        });
    }
    w
}

/// Write a Round-0 [`Opening`] in canonical 61-bit packed form.
pub fn write_opening_packed(w: &mut BitWriter, o: &Opening) {
    w.put_fps(&o.base);
    w.put_exts(&o.ext);
    w.put_u32(o.salts.len());
    w.put_u32(o.siblings.len());
    if !o.salts.is_empty() || !o.siblings.is_empty() {
        w.put_aligned_bytes(&[]);
        for s in &o.salts {
            w.put_aligned_bytes(s);
        }
        for s in &o.siblings {
            w.put_aligned_bytes(s);
        }
    }
}

/// Read a Round-0 [`Opening`] written by [`write_opening_packed`].
pub fn read_opening_packed(r: &mut BitReader<'_>) -> Option<Opening> {
    let base = r.take_fps()?;
    let ext = r.take_exts()?;
    let n_salts = r.take_count((SALT_BYTES * 8) as u64)?;
    let n_sibs = r.take_count((DIGEST_BYTES * 8) as u64)?;
    let mut salts = Vec::with_capacity(n_salts);
    let mut siblings = Vec::with_capacity(n_sibs);
    if n_salts > 0 || n_sibs > 0 {
        r.align_zero()?;
        for _ in 0..n_salts {
            salts.push(r.take_aligned_array::<SALT_BYTES>()?);
        }
        for _ in 0..n_sibs {
            siblings.push(r.take_aligned_array::<DIGEST_BYTES>()?);
        }
    }
    Some(Opening { base, ext, salts, siblings })
}

/// Write a list of quadratic sumcheck messages `[[Ext5; 2]]` in canonical 305-bit packed form.
pub fn write_sc_packed(w: &mut BitWriter, msgs: &[[Ext5; 2]]) {
    w.put_u32(msgs.len());
    for &[a, b] in msgs {
        w.put_ext(a);
        w.put_ext(b);
    }
}

/// Read quadratic sumcheck messages written by [`write_sc_packed`].
pub fn read_sc_packed(r: &mut BitReader<'_>) -> Option<Vec<[Ext5; 2]>> {
    let n = r.take_count(2 * u64::from(EXT5_BITS))?;
    (0..n).map(|_| Some([r.take_ext()?, r.take_ext()?])).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_field::Transcript;
    use dsig_field::poly::{horner, mle_eval_base};
    use dsig_field::rng::XofRng;

    #[test]
    fn round0_linked_schedules_meet_128b_qrom_and_monomial_weights_match_exactly() {
        // Verify the deployed linked P-256 Round-0 parameters meet >= 128 QROM bits with 400-bit Merkle.
        for (n, d, k) in [(20usize, 26usize, 5usize), (17, 25, 3), (13, 23, 3)] {
            let p = round0_params(n, d, k, 26, 3, 64).expect("valid 400-bit QROM-128 round0");
            assert!(p.schedule.qrom_bits >= 128.0);
        }

        // End-to-end algebraic identity test on a small commitment: `<coef, w_mono> == sc_scale * sigma + sum shift_scales * shift_vals`.
        let p = round0_params(10, 16, 3, 4, 3, 64).expect("small round0");
        let mut rng = XofRng::from_seed([0x55; 32]);
        let evals: Vec<Fp> = (0..1 << 10).map(|_| rng.fp()).collect();
        let (comm, mut state) = crate::commit(&p, &evals, &mut rng);
        let z0: Vec<Ext5> = (0..10).map(|_| rng.ext5()).collect();
        let z1: Vec<Ext5> = (0..10).map(|_| rng.ext5()).collect();
        let claims = vec![(z0.clone(), mle_eval_base(&evals, &z0)), (z1.clone(), mle_eval_base(&evals, &z1))];

        let mut tp = Transcript::new(b"round0-test");
        bind_round0(&p, &comm, &claims, &mut tp).unwrap();
        let folded = prove_round0(&p, &mut state, &claims, &mut tp).unwrap();
        let nonce = grind_and_absorb(&mut tp, &p.schedule.rounds[0]);
        let qs = sample_round0_queries(&mut tp, &p);
        let open = open_round0_queries(&state, &qs);

        let mut tv = Transcript::new(b"round0-test");
        bind_round0(&p, &comm, &claims, &mut tv).unwrap();
        let (terms, sigma, r, beta) =
            verify_round0_steps(&p, &claims, &folded.ood, &folded.sumcheck0, folded.mask0, &mut tv).unwrap();
        assert_eq!(sigma, folded.sigma);
        assert_eq!(r, folded.r);
        assert_eq!(beta, folded.beta);
        check_grind(&mut tv, &p.schedule.rounds[0], nonce).unwrap();
        let qs_v = sample_round0_queries(&mut tv, &p);
        assert_eq!(qs_v, qs);
        let (ys, vals) = verify_round0_opening(&p, &comm, &open, &qs_v, &r, beta).unwrap();
        for (&y, &v) in ys.iter().zip(&vals) {
            assert_eq!(horner(&folded.coef, Ext5::from_base(y)), v);
        }

        let gamma = tv.challenge_ext();
        let shift_scales: Vec<Ext5> =
            core::iter::successors(Some(gamma * gamma), |g| Some(*g * gamma)).take(ys.len()).collect();
        let w = monomial_weights(&terms, &r, folded.coef.len(), gamma, &ys, &shift_scales);
        let lhs: Ext5 = folded.coef.iter().zip(&w).map(|(c, wt)| *c * *wt).sum();
        let rhs: Ext5 =
            gamma * sigma + shift_scales.iter().zip(&vals).map(|(s, v)| *s * *v).sum::<Ext5>();
        assert_eq!(lhs, rhs, "monomial weight inner product must match sumcheck0 + shift claims identically");
    }
}
