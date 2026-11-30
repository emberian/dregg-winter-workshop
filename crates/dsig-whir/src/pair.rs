//! One opening shared by two commitments made with the same parameters: round 0 per
//! commitment, every later round once, on the stacked oracle
//! `G(b, x) = (1 - b) g_A(x) + b g_B(x)`.
//!
//! # Protocol
//!
//! Both statements are bound. Each commitment then runs the round 0 of a single opening
//! ([`crate::open`]): out-of-domain answers, the claim combination, `k0` sumcheck rounds and, with
//! zero knowledge, the mask claim `mu_X` and line `g_X = Fold(Z_X, r_X) + beta_X R_X` with running
//! claim `sigma_X` against weights `w_X`. The verifier draws `xi`; the running claim is
//! `sigma_A + xi sigma_B` against `w_G(b, x) = (1 - b) w_A(x) + b xi w_B(x)`, which on the hypercube
//! is `sum_x w_A g_A + xi sum_x w_B g_B`. The prover commits `G` (monomial coefficients
//! `c_G[2i] = c_A[i]`, `c_G[2i + 1] = c_B[i] - c_A[i]`, so `G~(0, .) = g_A~` and `G~(1, .) = g_B~`),
//! answers `G`'s out-of-domain samples, and both initial trees are opened at one set of fiber
//! queries. Every query `y` adds the constraints `G~(0, pow(y)) = Fold_A(y)` and
//! `G~(1, pow(y)) = Fold_B(y)`, both computed by the verifier from the opened fibers. Every later
//! round is the plain WHIR round on `G`.
//!
//! # Zero knowledge
//!
//! Each commitment keeps its own blinders, salts, nonce and mask, and is opened once, so the
//! single opening's simulation ([`crate::zk`], Lemmas A to D) holds for each round 0 with fresh
//! coins. After round 0 the view is a function of `(g_A, g_B)`, each uniform on its affine
//! constraint set and independent, and of public data; `G` is a bijective image of the pair, so
//! everything after round 0 is simulated from it. The blinding is sized for the round-0 queries
//! of [`PairSchedule::single`], which are the ones used here.
//!
//! # Soundness
//!
//! [`PairSchedule`] lists every term.

use dsig_field::keccak::{DIGEST_BYTES, Digest};
use dsig_field::poly::{eq_eval, horner};
use dsig_field::{Ext5, Fp, Transcript};

use crate::domain::{bit_reverse, fiber_point, pow_point};
use crate::params::WhirParams;
use crate::proof::{
    Commitment, Opening, Reader, RoundProof, WhirError, Writer, read_opening, read_round, read_sumcheck, write_opening,
    write_round, write_sumcheck,
};
use crate::prover::{Oracle, ProverState, Round0, Streamed, round0};
use crate::schedule::{Config, PairSchedule, ScheduleError};
use crate::sumcheck::{Term, add_base_pow_terms, add_ext_term, final_weighted_sum, fold_coeffs, powers_from_one, sumcheck_step};
use crate::verifier::{
    bind_statement, check_grinding, claim_point, find_grinding_nonce, folded_values, folded_values_at, sample_queries,
};
use dsig_field::poly::fold;
use dsig_field::sumcheck::quadratic_message;

/// Test-only adversary and weakened verifier for the teeth: `WEAK` drops the constraints of the
/// shared round-0 queries on `G~(1, .)` (in prover and verifier alike), `FORGE` shifts `G`'s
/// `b = 1` half by a constant so the running claim balances whatever `B`'s claims say.
#[cfg(test)]
pub(crate) mod hooks {
    use std::cell::Cell;
    thread_local! {
        pub static WEAK: Cell<bool> = const { Cell::new(false) };
        pub static FORGE: Cell<bool> = const { Cell::new(false) };
    }
    pub fn weak() -> bool {
        WEAK.with(|c| c.get())
    }
    pub fn forge() -> bool {
        FORGE.with(|c| c.get())
    }
}

#[cfg(test)]
fn weak() -> bool {
    hooks::weak()
}
#[cfg(not(test))]
fn weak() -> bool {
    false
}

#[derive(Clone, Debug, PartialEq)]
pub struct PairParams {
    pub schedule: PairSchedule,
}

impl PairParams {
    /// See [`PairSchedule::new`].
    pub fn new(config: Config, d0: usize, k0: usize, g_folds: Vec<usize>) -> Result<Self, ScheduleError> {
        PairSchedule::new(config, d0, k0, g_folds).map(|schedule| Self { schedule })
    }

    /// See [`PairSchedule::with_grinding`].
    pub fn with_grinding(config: Config, d0: usize, k0: usize, g_folds: Vec<usize>, grind: usize) -> Result<Self, ScheduleError> {
        PairSchedule::with_grinding(config, d0, k0, g_folds, grind).map(|schedule| Self { schedule })
    }

    /// The shipped pair of `num_vars` variables with zero knowledge ([`crate::plans`]).
    pub fn shipped(num_vars: usize) -> Result<Self, ScheduleError> {
        let p = crate::plans::pair_plan(num_vars).ok_or(ScheduleError::Size)?;
        let config = Config {
            num_vars,
            fold: crate::schedule::DEFAULT_FOLD,
            regime: p.regime,
            target_bits: crate::schedule::DEFAULT_TARGET_BITS,
            zk: true,
        };
        let params = Self::with_grinding(config, p.log_domain0, p.k0, p.g_folds.to_vec(), p.grind_bits)?;
        if params.schedule.single.rounds[0].log_domain != p.log_domain0 {
            return Err(ScheduleError::Blinding);
        }
        Ok(params)
    }

    /// The parameters both commitments are made with ([`crate::commit`]).
    pub fn single(&self) -> WhirParams {
        WhirParams { schedule: self.schedule.single.clone() }
    }

    fn g_folds(&self) -> Vec<usize> {
        self.schedule.g_rounds.iter().map(|r| r.fold_vars).collect()
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PairProof {
    /// Out-of-domain answers of each committed oracle.
    pub ood: [Vec<Ext5>; 2],
    /// Each commitment's round-0 sumcheck polynomials `(c0, c2)`.
    pub sumcheck0: [Vec<[Ext5; 2]>; 2],
    /// Each commitment's mask claim `mu` (zero knowledge).
    pub mask0: [Option<Ext5>; 2],
    /// Root of the stacked oracle `G` and its out-of-domain answers.
    pub g_root: Digest,
    pub g_ood: Vec<Ext5>,
    /// Each initial tree opened at the shared round-0 queries.
    pub opening0: [Opening; 2],
    /// The rounds of `G`, as in [`crate::WhirProof`].
    pub rounds: Vec<RoundProof>,
    pub final_poly: Vec<Ext5>,
    /// With grinding: the nonce of the shared round-0 queries, then one per round of `G`; else
    /// empty.
    pub pow_nonces: Vec<u64>,
}

impl PairProof {
    /// The canonical encoding, with the conventions of [`crate::WhirProof::to_bytes`]: per
    /// commitment its out-of-domain answers, round-0 sumcheck, mask claim and opening; then
    /// `G`'s root and out-of-domain answers, `G`'s rounds and the final polynomial.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer(Vec::new());
        for x in 0..2 {
            w.exts(&self.ood[x]);
            write_sumcheck(&mut w, &self.sumcheck0[x]);
            w.opt(&self.mask0[x], |w, m| w.0.extend_from_slice(&m.to_bytes()));
            write_opening(&mut w, &self.opening0[x]);
        }
        w.0.extend_from_slice(&self.g_root);
        w.exts(&self.g_ood);
        w.len(self.rounds.len());
        for r in &self.rounds {
            write_round(&mut w, r);
        }
        w.exts(&self.final_poly);
        crate::proof::write_nonces(&mut w, &self.pow_nonces);
        w.0
    }

    /// Strict decoding: rejects non-canonical field encodings, flags other than `0`/`1`,
    /// truncation and trailing bytes. The verifier checks every count against the parameters.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, WhirError> {
        let mut r = Reader(bytes);
        let mut ood: [Vec<Ext5>; 2] = Default::default();
        let mut sumcheck0: [Vec<[Ext5; 2]>; 2] = Default::default();
        let mut mask0 = [None, None];
        let mut opening0: [Opening; 2] = Default::default();
        for x in 0..2 {
            ood[x] = r.exts()?;
            sumcheck0[x] = read_sumcheck(&mut r)?;
            mask0[x] = if r.flag()? { Some(r.ext()?) } else { None };
            opening0[x] = read_opening(&mut r)?;
        }
        let g_root = r.array::<DIGEST_BYTES>()?;
        let g_ood = r.exts()?;
        let n = r.len(1)?;
        let rounds = (0..n).map(|_| read_round(&mut r)).collect::<Result<Vec<_>, _>>()?;
        let final_poly = r.exts()?;
        let pow_nonces = crate::proof::read_nonces(&mut r)?;
        r.finish()?;
        Ok(Self { ood, sumcheck0, mask0, g_root, g_ood, opening0, rounds, final_poly, pow_nonces })
    }
}

fn bind_pair(
    params: &PairParams,
    commitments: [&Commitment; 2],
    claims: [&[(Vec<Ext5>, Ext5)]; 2],
    t: &mut Transcript,
) -> Result<WhirParams, WhirError> {
    let single = params.single();
    t.absorb(b"whir/pair", &params.schedule.descriptor());
    bind_statement(&single, commitments[0], claims[0], t)?;
    bind_statement(&single, commitments[1], claims[1], t)?;
    Ok(single)
}

/// The constraints of the shared round-0 queries on `G`'s hypercube weights: `cs[..q]` on
/// `G~(0, pow(y))`, `cs[q..]` on `G~(1, pow(y))`.
fn add_shift_terms(w: &mut [Ext5], cs: &[Ext5], ys: &[Fp]) {
    let q = ys.len();
    let half = w.len() / 2;
    for (b, coefs) in cs.chunks(q).enumerate() {
        let mut part = vec![Ext5::ZERO; half];
        add_base_pow_terms(&mut part, coefs, ys);
        for (x, v) in part.into_iter().enumerate() {
            w[2 * x + b] += v;
        }
    }
}

/// Open `a` for `claims[0]` and `b` for `claims[1]` in one proof. Both states must have been
/// committed with [`PairParams::single`]; both are consumed (see [`crate::open`]).
pub fn open_pair(
    params: &PairParams,
    a: ProverState,
    b: ProverState,
    claims: [&[(Vec<Ext5>, Ext5)]; 2],
    transcript: &mut Transcript,
) -> Result<PairProof, WhirError> {
    let t = transcript;
    let mut states = [a, b];
    let single = params.single();
    if states.iter().any(|s| s.params != single) {
        return Err(WhirError::Shape);
    }
    bind_pair(params, [&states[0].commitment, &states[1].commitment], claims, t)?;
    let [mut sa, mut sb] = states;
    let ra: Round0 = round0(&single, &mut sa, claims[0], t);
    let rb: Round0 = round0(&single, &mut sb, claims[1], t);
    states = [sa, sb];
    let xi = t.challenge_ext();

    let d1 = ra.coef.len();
    if rb.coef.len() != d1 || rb.hyp.len() != ra.hyp.len() {
        return Err(WhirError::Shape);
    }
    let mut coef = vec![Ext5::ZERO; 2 * d1];
    for i in 0..d1 {
        coef[2 * i] = ra.coef[i];
        coef[2 * i + 1] = rb.coef[i] - ra.coef[i];
    }
    let half = ra.hyp.len();
    let mut hyp = vec![Ext5::ZERO; 2 * half];
    let mut w = vec![Ext5::ZERO; 2 * half];
    for x in 0..half {
        hyp[2 * x] = ra.hyp[x];
        hyp[2 * x + 1] = rb.hyp[x];
        w[2 * x] = ra.w[x];
        w[2 * x + 1] = xi * rb.w[x];
    }
    let mut sigma = ra.sigma + xi * rb.sigma;
    #[cfg(test)]
    if hooks::forge() {
        let honest: Ext5 = hyp.iter().zip(&w).map(|(h, x)| *h * *x).sum();
        let odd: Ext5 = (0..half).map(|x| w[2 * x + 1]).sum();
        let delta = (sigma - honest) * { assert!(odd != Ext5::ZERO, "generic weights"); odd.inverse() };
        coef[1] += delta;
        for x in 0..half {
            hyp[2 * x + 1] += delta;
        }
    }

    let gs = &params.schedule.g_rounds;
    let g0 = gs[0];
    let mut streamed = Streamed::new(coef.clone(), g0.log_domain, g0.fold_vars);
    let g_root = streamed.tree.root();
    t.absorb_digest(b"whir/root", &g_root);
    let omegas = t.challenge_exts(params.schedule.g_ood);
    let g_ood: Vec<Ext5> = omegas.iter().map(|x| horner(&coef, *x)).collect();
    t.absorb_ext(b"whir/ood", &g_ood);
    let spec0 = single.schedule.rounds[0];
    let mut pow_nonces = Vec::new();
    let nonce = find_grinding_nonce(t, &spec0);
    check_grinding(t, &spec0, nonce, 0).expect("the nonce was found from this state");
    pow_nonces.extend(nonce);
    let queries = sample_queries(t, &spec0);
    let opening0 = [Oracle::Initial(&states[0]).open(&queries), Oracle::Initial(&states[1]).open(&queries)];
    let mut shift = Vec::with_capacity(2 * queries.len());
    for (x, (st, r0)) in states.iter().zip([&ra, &rb]).enumerate() {
        let nonce = st.commitment.tree_nonce.as_ref();
        shift.extend(folded_values(&single, 0, &st.commitment.root, nonce, &opening0[x], &queries, &r0.r, r0.beta)?);
    }
    if weak() {
        shift.truncate(queries.len());
    }
    let gamma = t.challenge_ext();
    let cs = powers_from_one(gamma, omegas.len() + shift.len());
    sigma += cs.iter().zip(g_ood.iter().chain(&shift)).map(|(c, v)| *c * *v).sum::<Ext5>();
    let rem = w.len().trailing_zeros() as usize;
    for (c, x) in cs.iter().zip(&omegas) {
        add_ext_term(&mut w, *c, &pow_point(*x, rem));
    }
    let ys: Vec<Fp> = queries.iter().map(|&q| fiber_point(spec0.log_domain, spec0.fold_vars, q)).collect();
    add_shift_terms(&mut w, &cs[omegas.len()..], &ys);
    drop(states);

    let mut rounds = Vec::with_capacity(gs.len());
    for (j, spec) in gs.iter().enumerate() {
        let mut rp = RoundProof { sumcheck: Vec::new(), mask_claim: None, next_root: None, next_ood: Vec::new(), opening: Opening::default() };
        for _ in 0..spec.fold_vars {
            let msg = quadratic_message(&hyp, &w);
            let (r, next) = sumcheck_step(t, sigma, msg);
            rp.sumcheck.push(msg);
            sigma = next;
            hyp = fold(&hyp, r);
            w = fold(&w, r);
            coef = fold_coeffs(&coef, r);
        }
        if j + 1 < gs.len() {
            let next = gs[j + 1];
            let nstream = Streamed::new(coef.clone(), next.log_domain, next.fold_vars);
            let root = nstream.tree.root();
            t.absorb_digest(b"whir/root", &root);
            rp.next_root = Some(root);
            let omegas = t.challenge_exts(spec.ood_next);
            rp.next_ood = omegas.iter().map(|x| horner(&coef, *x)).collect();
            t.absorb_ext(b"whir/ood", &rp.next_ood);
            let nonce = find_grinding_nonce(t, spec);
            check_grinding(t, spec, nonce, j + 1).expect("the nonce was found from this state");
            pow_nonces.extend(nonce);
            let queries = sample_queries(t, spec);
            rp.opening = Oracle::Later(streamed).open(&queries);
            let ys: Vec<Fp> = queries.iter().map(|&q| fiber_point(spec.log_domain, spec.fold_vars, q)).collect();
            let shift_at: Vec<usize> = queries.iter().map(|&q| bit_reverse(q << (spec.fold_vars - 1), next.log_domain)).collect();
            let shift = nstream.cells(&shift_at);
            let gamma = t.challenge_ext();
            let cs = powers_from_one(gamma, omegas.len() + ys.len());
            sigma += cs.iter().zip(rp.next_ood.iter().chain(&shift)).map(|(c, v)| *c * *v).sum::<Ext5>();
            let rem = w.len().trailing_zeros() as usize;
            for (c, x) in cs.iter().zip(&omegas) {
                add_ext_term(&mut w, *c, &pow_point(*x, rem));
            }
            add_base_pow_terms(&mut w, &cs[omegas.len()..], &ys);
            streamed = nstream;
        } else {
            t.absorb_ext(b"whir/final", &coef);
            let nonce = find_grinding_nonce(t, spec);
            check_grinding(t, spec, nonce, j + 1).expect("the nonce was found from this state");
            pow_nonces.extend(nonce);
            let queries = sample_queries(t, spec);
            rp.opening = Oracle::Later(streamed).open(&queries);
            rounds.push(rp);
            break;
        }
        rounds.push(rp);
    }
    debug_assert_eq!(coef.len(), params.schedule.final_dim);
    Ok(PairProof {
        ood: [ra.ood, rb.ood],
        sumcheck0: [ra.first.sumcheck, rb.first.sumcheck],
        mask0: [ra.first.mask_claim, rb.first.mask_claim],
        g_root,
        g_ood,
        opening0,
        rounds,
        final_poly: coef,
        pow_nonces,
    })
}

/// Verify a [`PairProof`] of `claims[0]` on `commitments[0]` and `claims[1]` on `commitments[1]`.
pub fn verify_pair(
    params: &PairParams,
    commitments: [&Commitment; 2],
    claims: [&[(Vec<Ext5>, Ext5)]; 2],
    proof: &PairProof,
    transcript: &mut Transcript,
) -> Result<(), WhirError> {
    let ps = &params.schedule;
    let r0 = ps.single.rounds[0];
    let grind = r0.grind_bits;
    let canonical =
        PairSchedule::with_grinding(ps.config, r0.log_domain, r0.fold_vars, params.g_folds(), grind).map_err(|_| WhirError::Shape)?;
    if *ps != canonical {
        return Err(WhirError::Shape);
    }
    let t = transcript;
    let single = bind_pair(params, commitments, claims, t)?;
    let s = &single.schedule;
    let (m, zk, k0) = (s.vars, single.zk(), r0.fold_vars);
    let nonces = if grind > 0 { 1 + ps.g_rounds.len() } else { 0 };
    if proof.rounds.len() != ps.g_rounds.len()
        || proof.final_poly.len() != ps.final_dim
        || proof.g_ood.len() != ps.g_ood
        || proof.pow_nonces.len() != nonces
    {
        return Err(WhirError::Shape);
    }

    // Round 0 of each commitment: the terms become terms on `G` with point `(b, p[k0..])` and
    // coefficient `coef eq(p[..k0], r_X)` (times `xi` for `B`).
    let mut zterms: [Vec<Term>; 2] = [Vec::new(), Vec::new()];
    let mut sigmas = [Ext5::ZERO; 2];
    let mut rs: [Vec<Ext5>; 2] = [Vec::new(), Vec::new()];
    let mut betas = [None, None];
    for x in 0..2 {
        if proof.ood[x].len() != s.ood0 || proof.sumcheck0[x].len() != k0 || proof.mask0[x].is_some() != zk {
            return Err(WhirError::Shape);
        }
        let omegas = t.challenge_exts(s.ood0);
        t.absorb_ext(b"whir/ood", &proof.ood[x]);
        let gamma = t.challenge_ext();
        let mut points: Vec<Vec<Ext5>> = claims[x].iter().map(|(z, _)| claim_point(z, m)).collect();
        points.extend(omegas.iter().map(|w| pow_point(*w, m)));
        let values = claims[x].iter().map(|c| c.1).chain(proof.ood[x].iter().copied());
        let mut coef = Ext5::ONE;
        for (point, v) in points.into_iter().zip(values) {
            sigmas[x] += coef * v;
            zterms[x].push(Term { coef, offset: 0, point });
            coef *= gamma;
        }
        for msg in &proof.sumcheck0[x] {
            let (ri, next) = sumcheck_step(t, sigmas[x], *msg);
            sigmas[x] = next;
            rs[x].push(ri);
        }
        betas[x] = proof.mask0[x].map(|mu| {
            t.absorb_ext(b"whir/mask", &[mu]);
            let beta = t.challenge_ext();
            sigmas[x] += beta * mu;
            beta
        });
    }
    let xi = t.challenge_ext();
    let mut sigma = sigmas[0] + xi * sigmas[1];
    let mut terms = Vec::new();
    for x in 0..2 {
        let scale = if x == 0 { Ext5::ONE } else { xi };
        for term in &zterms[x] {
            let mut point = vec![if x == 0 { Ext5::ZERO } else { Ext5::ONE }];
            point.extend_from_slice(&term.point[k0..]);
            terms.push(Term { coef: scale * term.coef * eq_eval(&term.point[..k0], &rs[x]), offset: 0, point });
        }
    }

    let g_vars = m - k0 + 1;
    t.absorb_digest(b"whir/root", &proof.g_root);
    let omegas = t.challenge_exts(ps.g_ood);
    t.absorb_ext(b"whir/ood", &proof.g_ood);
    check_grinding(t, &r0, proof.pow_nonces.first().copied(), 0)?;
    let queries = sample_queries(t, &r0);
    let mut shift = Vec::with_capacity(2 * queries.len());
    for x in 0..2 {
        let nonce = commitments[x].tree_nonce.as_ref();
        shift.extend(folded_values(&single, 0, &commitments[x].root, nonce, &proof.opening0[x], &queries, &rs[x], betas[x])?);
    }
    if weak() {
        shift.truncate(queries.len());
    }
    let gamma = t.challenge_ext();
    let cs = powers_from_one(gamma, omegas.len() + shift.len());
    for ((c, v), w) in cs.iter().zip(proof.g_ood.iter()).zip(&omegas) {
        sigma += *c * *v;
        terms.push(Term { coef: *c, offset: 0, point: pow_point(*w, g_vars) });
    }
    let q = queries.len();
    for (i, v) in shift.iter().enumerate() {
        let c = cs[omegas.len() + i];
        sigma += c * *v;
        let y = Ext5::from_base(fiber_point(r0.log_domain, r0.fold_vars, queries[i % q]));
        let mut point = vec![if i < q { Ext5::ZERO } else { Ext5::ONE }];
        point.extend(pow_point(y, g_vars - 1));
        terms.push(Term { coef: c, offset: 0, point });
    }

    let mut r_all = Vec::new();
    let mut root = proof.g_root;
    let last = ps.g_rounds.len() - 1;
    for (j, (spec, rp)) in ps.g_rounds.iter().zip(&proof.rounds).enumerate() {
        if rp.sumcheck.len() != spec.fold_vars || rp.mask_claim.is_some() || rp.next_root.is_some() != (j < last) || rp.next_ood.len() != spec.ood_next {
            return Err(WhirError::Shape);
        }
        let mut r = Vec::with_capacity(spec.fold_vars);
        for msg in &rp.sumcheck {
            let (ri, next) = sumcheck_step(t, sigma, *msg);
            sigma = next;
            r.push(ri);
        }
        r_all.extend_from_slice(&r);
        if j < last {
            let next_root = rp.next_root.expect("shape checked");
            t.absorb_digest(b"whir/root", &next_root);
            let omegas = t.challenge_exts(spec.ood_next);
            t.absorb_ext(b"whir/ood", &rp.next_ood);
            check_grinding(t, spec, proof.pow_nonces.get(j + 1).copied(), j + 1)?;
            let queries = sample_queries(t, spec);
            let shift = folded_values_at(*spec, j + 1, false, &root, None, &rp.opening, &queries, &r, None)?;
            let gamma = t.challenge_ext();
            let cs = powers_from_one(gamma, omegas.len() + queries.len());
            let offset = r_all.len();
            let ys = queries.iter().map(|&q| Ext5::from_base(fiber_point(spec.log_domain, spec.fold_vars, q)));
            for ((c, v), y) in cs.iter().zip(rp.next_ood.iter().chain(&shift)).zip(omegas.iter().copied().chain(ys)) {
                sigma += *c * *v;
                terms.push(Term { coef: *c, offset, point: pow_point(y, g_vars - offset) });
            }
            root = next_root;
        } else {
            t.absorb_ext(b"whir/final", &proof.final_poly);
            check_grinding(t, spec, proof.pow_nonces.get(j + 1).copied(), j + 1)?;
            let queries = sample_queries(t, spec);
            let folded = folded_values_at(*spec, j + 1, false, &root, None, &rp.opening, &queries, &r, None)?;
            for (&q, v) in queries.iter().zip(&folded) {
                let y = Ext5::from_base(fiber_point(spec.log_domain, spec.fold_vars, q));
                if horner(&proof.final_poly, y) != *v {
                    return Err(WhirError::FinalFold);
                }
            }
        }
    }
    if final_weighted_sum(&terms, &r_all, &proof.final_poly, ps.final_vars) != sigma {
        return Err(WhirError::FinalClaim);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schedule::{DEFAULT_TARGET_BITS, Regime};
    use crate::{commit, open, verify};
    use dsig_field::poly::mle_eval_base;
    use dsig_field::rng::XofRng;

    /// The fixed-fold unique-decoding plan, with `G`'s last fold one larger (`G` has one more
    /// variable).
    fn params(n: usize, zk: bool) -> PairParams {
        let cfg = Config { num_vars: n, fold: crate::schedule::DEFAULT_FOLD, regime: Regime::UniqueDecoding, target_bits: DEFAULT_TARGET_BITS, zk };
        let single = WhirParams::with_config(cfg).unwrap();
        let s = &single.schedule;
        let mut g: Vec<usize> = s.rounds[1..].iter().map(|r| r.fold_vars).collect();
        *g.last_mut().unwrap() += 1;
        let cfg = Config { regime: Regime::UniqueDecoding, target_bits: DEFAULT_TARGET_BITS, ..s.config };
        PairParams::new(cfg, s.rounds[0].log_domain, s.rounds[0].fold_vars, g).expect("pair schedule")
    }

    type Claims = Vec<(Vec<Ext5>, Ext5)>;

    fn instance(p: &PairParams, n: usize, seed: u8) -> ([Commitment; 2], [ProverState; 2], [Claims; 2]) {
        let mut rng = XofRng::from_seed([seed; 32]);
        let single = p.single();
        let mut out = Vec::new();
        for _ in 0..2 {
            let evals: Vec<Fp> = (0..1 << n).map(|_| rng.fp()).collect();
            let (c, st) = commit(&single, &evals, &mut rng);
            let claims: Claims = (0..3)
                .map(|_| {
                    let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
                    let v = mle_eval_base(&evals, &z);
                    (z, v)
                })
                .collect();
            out.push((c, st, claims));
        }
        let (b, a) = (out.pop().unwrap(), out.pop().unwrap());
        ([a.0, b.0], [a.1, b.1], [a.2, b.2])
    }

    fn prove(p: &PairParams, st: [ProverState; 2], claims: &[Claims; 2]) -> PairProof {
        let [a, b] = st;
        open_pair(p, a, b, [&claims[0], &claims[1]], &mut Transcript::new(b"pair")).unwrap()
    }

    fn check(p: &PairParams, c: &[Commitment; 2], claims: &[Claims; 2], proof: &PairProof) -> Result<(), WhirError> {
        verify_pair(p, [&c[0], &c[1]], [&claims[0], &claims[1]], proof, &mut Transcript::new(b"pair"))
    }

    #[test]
    fn honest_pair_verifies_and_bound_holds() {
        for zk in [false, true] {
            let n = 12;
            let p = params(n, zk);
            let (c, st, claims) = instance(&p, n, 1);
            let proof = prove(&p, st, &claims);
            assert_eq!(check(&p, &c, &claims, &proof), Ok(()), "zk={zk}");
            assert!(proof.to_bytes().len() <= p.schedule.proof_bytes_max, "zk={zk}");
        }
    }

    /// Against two single openings at the same parameters: the pair pays round 0 twice and the
    /// rest once.
    #[test]
    fn pair_is_smaller_than_two_single_openings() {
        let n = 14;
        let p = params(n, true);
        let single = p.single();
        let (c, st, claims) = instance(&p, n, 2);
        let proof = prove(&p, st, &claims);
        assert_eq!(check(&p, &c, &claims, &proof), Ok(()));
        let pair = proof.to_bytes().len();
        let (c2, st2, claims2) = instance(&p, n, 2);
        let mut two = 0;
        for (x, st) in st2.into_iter().enumerate() {
            let proof = open(&single, st, &claims2[x], &mut Transcript::new(b"one")).unwrap();
            verify(&single, &c2[x], &claims2[x], &proof, &mut Transcript::new(b"one")).unwrap();
            two += proof.to_bytes().len();
        }
        assert!(pair < two, "pair {pair} >= two singles {two}");
    }

    #[test]
    fn false_claim_on_either_commitment_is_rejected() {
        let n = 12;
        let p = params(n, true);
        for x in 0..2 {
            let (c, st, mut claims) = instance(&p, n, 3);
            claims[x][1].1 += Ext5::ONE;
            let proof = prove(&p, st, &claims);
            assert!(check(&p, &c, &claims, &proof).is_err(), "commitment {x}");
        }
    }

    #[test]
    fn swapped_commitments_and_tampered_openings_are_rejected() {
        let n = 12;
        let p = params(n, true);
        let (c, st, claims) = instance(&p, n, 4);
        let proof = prove(&p, st, &claims);
        assert!(check(&p, &[c[1], c[0]], &claims, &proof).is_err());
        let mut bad = proof.clone();
        bad.opening0[1].base[0] += Fp::ONE;
        assert_eq!(check(&p, &c, &claims, &bad), Err(WhirError::Merkle { round: 0 }));
        let mut bad = proof.clone();
        bad.rounds[0].sumcheck[0][0] += Ext5::ONE;
        assert!(check(&p, &c, &claims, &bad).is_err());
        let mut bad = proof.clone();
        bad.rounds[0].opening.ext[0] += Ext5::ONE;
        assert_eq!(check(&p, &c, &claims, &bad), Err(WhirError::Merkle { round: 1 }));
    }

    /// The shipped pair (Johnson-linear at this size): the lists exceed one, so `G` has
    /// out-of-domain samples; they are answered, absorbed and constrained.
    #[test]
    fn johnson_linear_pair_uses_and_checks_g_ood() {
        let n = 12;
        let p = PairParams::shipped(n).expect("shipped pair");
        assert_eq!(p.schedule.config.regime, Regime::JohnsonLinear);
        assert!(p.schedule.g_ood > 0);
        let (c, st, claims) = instance(&p, n, 6);
        let proof = prove(&p, st, &claims);
        assert_eq!(check(&p, &c, &claims, &proof), Ok(()));
        let mut bad = proof.clone();
        bad.g_ood[0] += Ext5::ONE;
        assert!(check(&p, &c, &claims, &bad).is_err());
    }

    /// The encoding round-trips and the decoded proof verifies; truncation, a trailing byte, a
    /// flag other than `0`/`1` and a non-canonical base element are refused.
    #[test]
    fn encoding_round_trips_and_is_strict() {
        let n = 12;
        let p = params(n, true);
        let (c, st, claims) = instance(&p, n, 7);
        let proof = prove(&p, st, &claims);
        let bytes = proof.to_bytes();
        let back = PairProof::from_bytes(&bytes).unwrap();
        assert_eq!(back, proof);
        assert_eq!(check(&p, &c, &claims, &back), Ok(()));
        assert_eq!(PairProof::from_bytes(&bytes[..bytes.len() - 1]), Err(WhirError::Encoding));
        let mut long = bytes.clone();
        long.push(0);
        assert_eq!(PairProof::from_bytes(&long), Err(WhirError::Encoding));
        // Commitment A's mask flag follows its out-of-domain answers and round-0 sumcheck.
        let flag = 4 + 40 * proof.ood[0].len() + 4 + 80 * proof.sumcheck0[0].len();
        assert_eq!(bytes[flag], 1);
        let mut bad = bytes.clone();
        bad[flag] = 2;
        assert_eq!(PairProof::from_bytes(&bad), Err(WhirError::Encoding));
        // The first base value of A's opening, set to `p` (non-canonical).
        let base = flag + 1 + 40 + 4;
        let mut bad = bytes.clone();
        bad[base..base + 8].copy_from_slice(&(dsig_field::fp::P).to_le_bytes());
        assert_eq!(PairProof::from_bytes(&bad), Err(WhirError::Encoding));
        // The first limb of the final polynomial's first coefficient (an extension element),
        // set to `p`.
        let ext = bytes.len() - 40 * proof.final_poly.len();
        let mut bad = bytes.clone();
        bad[ext..ext + 8].copy_from_slice(&(dsig_field::fp::P).to_le_bytes());
        assert_eq!(PairProof::from_bytes(&bad), Err(WhirError::Encoding));
    }

    /// The tooth of the batching: with a false claim on `B`, the forging prover moves `G`'s
    /// `b = 1` half by a constant so the sumcheck balances. A verifier without the constraints
    /// `G~(1, pow(y)) = Fold_B(y)` accepts it; the real verifier rejects it.
    #[test]
    fn b_half_constraints_are_load_bearing() {
        let n = 12;
        let p = params(n, true);
        let (c, st, mut claims) = instance(&p, n, 5);
        claims[1][0].1 += Ext5::ONE;
        hooks::FORGE.with(|f| f.set(true));
        hooks::WEAK.with(|f| f.set(true));
        let forged = prove(&p, st, &claims);
        let weak = check(&p, &c, &claims, &forged);
        hooks::WEAK.with(|f| f.set(false));
        hooks::FORGE.with(|f| f.set(false));
        assert_eq!(weak, Ok(()), "the weakened verifier accepts the forgery");
        assert!(check(&p, &c, &claims, &forged).is_err(), "the real verifier rejects it");
    }

    /// The shipped pair of `2^12` variables with 10 bits of proof of work on every query
    /// challenge: honest proofs verify and round-trip; every changed nonce, a missing nonce
    /// section and nonce 0 from a prover that skips the search are refused.
    #[test]
    fn ground_pair_verifies_and_refuses_changed_or_unground_nonces() {
        use crate::verifier::grind_hooks::{UNCHECKED, UNGROUND};
        let n = 12;
        let pp = crate::plans::pair_plan(n).unwrap();
        let cfg = Config { num_vars: n, fold: crate::schedule::DEFAULT_FOLD, regime: pp.regime, target_bits: DEFAULT_TARGET_BITS, zk: true };
        let p = PairParams::with_grinding(cfg, pp.log_domain0, pp.k0, pp.g_folds.to_vec(), 10).unwrap();
        let plain = PairParams::shipped(n).unwrap();
        assert!(p.schedule.proof_bytes_max < plain.schedule.proof_bytes_max);
        let (c, st, claims) = instance(&p, n, 9);
        let proof = prove(&p, st, &claims);
        assert_eq!(proof.pow_nonces.len(), 1 + p.schedule.g_rounds.len());
        assert_eq!(check(&p, &c, &claims, &proof), Ok(()));
        assert!(proof.to_bytes().len() <= p.schedule.proof_bytes_max);
        assert_eq!(PairProof::from_bytes(&proof.to_bytes()).as_ref(), Ok(&proof));
        for i in 0..proof.pow_nonces.len() {
            let mut bad = proof.clone();
            bad.pow_nonces[i] ^= 1;
            assert_eq!(check(&p, &c, &claims, &bad), Err(WhirError::ProofOfWork { round: i }), "nonce {i}");
        }
        let mut bad = proof.clone();
        bad.pow_nonces.clear();
        assert_eq!(check(&p, &c, &claims, &bad), Err(WhirError::Shape));

        // The descriptor binds the bits of every round of `G`, and is unchanged without grinding.
        assert_eq!(plain.schedule.descriptor(), PairParams::shipped(n).unwrap().schedule.descriptor());
        let mut g_changed = p.clone();
        let last = g_changed.schedule.g_rounds.len() - 1;
        g_changed.schedule.g_rounds[last].grind_bits += 1;
        assert_ne!(g_changed.schedule.descriptor(), p.schedule.descriptor());
        assert_eq!(check(&g_changed, &c, &claims, &proof), Err(WhirError::Shape), "not a canonical pair schedule");

        UNGROUND.with(|x| x.set(true));
        UNCHECKED.with(|x| x.set(true));
        let (c, st, claims) = instance(&p, n, 10);
        let lazy = prove(&p, st, &claims);
        UNGROUND.with(|x| x.set(false));
        assert_eq!(check(&p, &c, &claims, &lazy), Ok(()), "a verifier without proof of work accepts it");
        UNCHECKED.with(|x| x.set(false));
        assert!(matches!(check(&p, &c, &claims, &lazy), Err(WhirError::ProofOfWork { .. })));
    }
}
