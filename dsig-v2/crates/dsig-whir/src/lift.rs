//! Lifted openings: LiftWHIR (Zhang, Zhang, Wei, Qin and Deng, ePrint 2026/1561) over this
//! crate's field, codes and WHIR rounds.
//!
//! The `2^n` hypercube values are `m = 2^a` rows of `k = 2^(n - a)` values: the high `a`
//! variables index the rows. Row `i` is a multilinear polynomial in the low variables with
//! monomial coefficients `U_i`, encoded alone on a domain of `N` points. One Merkle tree commits
//! to all rows, a leaf holding the `m` fibers at one folding position, and the commitment carries
//! `c = (P_i(alpha))_i` at out-of-domain points `alpha` drawn from the root.
//!
//! An opening at `z = (z_lo, z_hi)` never encodes or commits to anything of the full size. The
//! prover sends the row values `v_i = U_i(z_lo)`, which the verifier combines into the claim,
//! `sum_i eq(z_hi, i) v_i = y`. Then `m` challenges `r` replace the rows by `U_r = sum_i r_i U_i`,
//! whose codeword is the same combination of the committed rows, so the verifier reads it from
//! the leaves it opens. WHIR runs on that word of dimension `k`, from its first sumcheck, with
//! the claims `U_r(z_lo) = <r, v>` and `U_r(alpha) = <r, c>` combined by powers of a challenge.
//! Against one opening of the unlifted polynomial, the first oracle the prover encodes and
//! hashes during the opening is `m` times smaller.
//!
//! # Soundness
//!
//! `Dsig.Crypto.LiftWhirSound` (Lean) proves the reduction for any field and any list of
//! candidate row matrices: outside counted sets of `alpha`, `r` and the combining challenge, a
//! polynomial close to the combined word that meets the combined claim comes from the one
//! candidate the commitment's out-of-domain values select, and that candidate has the claimed
//! evaluation. The terms are those of [`crate::schedule`], sized under the proven regimes only:
//!
//! * out-of-domain values, [`TermKind::OutOfDomain`] of round 0: `C(l, 2) ((k - 1) / |E|)^s` for
//!   `s` points and an interleaved list of `l <= 1 / (2 eta sqrt(rho))` candidates (the Johnson
//!   bound holds for interleaved words unchanged: two candidates agree on fewer than `k`
//!   columns). The points are drawn from all of `E`, so no domain point is excluded;
//! * the row challenge, [`TermKind::Lift`]: `(m - 1) err* + (l + 1) / |E|`;
//! * the combination of `K` claims and `s` out-of-domain claims, [`TermKind::Combine`]:
//!   `l (K + s) / |E|`;
//! * every term of the WHIR rounds on the combined word, unchanged.
//!
//! This module commits without blinding: a commitment may be opened any number of times, at any
//! points, by reference.
//!
//! [`TermKind::OutOfDomain`]: crate::schedule::TermKind::OutOfDomain
//! [`TermKind::Lift`]: crate::schedule::TermKind::Lift
//! [`TermKind::Combine`]: crate::schedule::TermKind::Combine

use dsig_field::ext5::dot_base;
use dsig_field::poly::eq_table;
use dsig_field::{Ext5, Fp, WordChannel, par};

use crate::domain::{bit_reverse, encode, fiber_base, fold_fiber, for_each_block_mut, mobius, mono_entries, pow_point};
use crate::merkle::{TurboShake400, WhirHash, hash_leaves_with};
use crate::params::WhirParams;
use crate::proof::{Opening, Reader, RoundProof, WhirError, WhirProof, Writer};
use crate::prover::{Round0, eval_base_polys, finish_rounds, padded_zeta, residue};
use crate::schedule::{
    Config, DEFAULT_TARGET_BITS, EXT_BYTES, FINAL_VARS, MAX_CLAIMS, Regime, RoundSpec, Schedule,
    ScheduleError,
};
use crate::sumcheck::{Term, add_ext_term};
use crate::verifier::{check_canonical, draw_exts, verify_rounds_core};

/// `log2` of the default number of rows, `m = 8`.
pub const DEFAULT_LOG_ROWS: usize = 3;
/// The default first fold of the combined row, `2^2` values per row in a leaf.
pub const DEFAULT_FIRST_FOLD: usize = 2;
/// Largest `log2` of the number of rows.
pub const MAX_LOG_ROWS: usize = 6;
/// Variables of the smallest table with a shipped plan ([`LiftParams::new`]).
pub const MIN_VARS: usize = DEFAULT_LOG_ROWS + FINAL_VARS + 1;
/// Variables of the largest table with a shipped plan.
pub const MAX_VARS: usize = 30;

/// Parameters of a lifted commitment: the shape and the schedule of the combined row.
#[derive(Clone, Debug, PartialEq)]
pub struct LiftParams {
    /// Variables of the committed polynomial.
    pub num_vars: usize,
    /// `log2 m`: the high variables index the `m` rows.
    pub log_rows: usize,
    /// The schedule of the combined row, a polynomial in `num_vars - log_rows` variables
    /// ([`Schedule::from_plan_rows`]). Its `ood0` is the number of out-of-domain points of the
    /// commitment.
    pub schedule: Schedule,
}

impl LiftParams {
    /// The shipped plan of `num_vars` ([`crate::plans::lift_plan`]): `m = 8` rows, first fold
    /// `2`, a proven regime, 128 QROM bits at `2^64` queries and 16 bits of proof of work on
    /// every query challenge. No search is run.
    pub fn new(num_vars: usize) -> Result<Self, ScheduleError> {
        let p = crate::plans::lift_plan(num_vars).ok_or(ScheduleError::Size)?;
        Self::from_plan(
            num_vars,
            p.log_rows,
            p.regime,
            DEFAULT_TARGET_BITS,
            p.log_domains.to_vec(),
            p.folds.to_vec(),
            p.grind_bits,
        )
    }

    /// The widest initial rate the shipped plans search, as `log2` of its inverse: `1/16` up to
    /// `2^21` cells and `1/4` above, as the plain plans do, so that a commitment's rows take the
    /// memory of a plain codeword of the table.
    pub fn shipped_log_inv_rate(num_vars: usize) -> usize {
        if num_vars <= 21 { 4 } else { 2 }
    }

    /// The plan with the smallest proof bound among the proven regimes, initial rates `1/2` to
    /// `2^-max_log_inv_rate`, and later folds of `2..=6` variables with the domain steps of
    /// [`Schedule::adaptive_domains`], for `2^log_rows` rows and a first fold of `first_fold`.
    pub fn optimized(
        num_vars: usize,
        log_rows: usize,
        first_fold: usize,
        max_log_inv_rate: usize,
        target_bits: f64,
        grind: usize,
    ) -> Result<Self, ScheduleError> {
        if !(1..=MAX_LOG_ROWS).contains(&log_rows) || num_vars <= log_rows + FINAL_VARS || max_log_inv_rate == 0 {
            return Err(ScheduleError::Size);
        }
        if !(1..=8).contains(&first_fold) {
            return Err(ScheduleError::Fold);
        }
        let c = num_vars - log_rows;
        let mut best: Option<(usize, Self)> = None;
        let mut last_err = ScheduleError::Infeasible { round: 0 };
        let mut try_plan = |regime: Regime, d0: usize, folds: &[usize]| {
            for cap in [None, Some(9), Some(7), Some(5), Some(4), Some(3)] {
                let domains = Schedule::adaptive_domains(c, d0, folds, cap);
                match Self::from_plan(num_vars, log_rows, regime, target_bits, domains, folds.to_vec(), grind) {
                    Ok(p) => {
                        let bytes = p.proof_bytes_bound(1);
                        if best.as_ref().is_none_or(|(b, _)| bytes < *b) {
                            best = Some((bytes, p));
                        }
                    }
                    Err(e) => last_err = e,
                }
            }
        };
        fn tails(c: usize, folds: &mut Vec<usize>, visit: &mut dyn FnMut(&[usize])) {
            let used: usize = folds.iter().sum();
            if used + 2 <= c && c - used <= 8 {
                visit(folds);
            }
            if folds.len() >= 6 {
                return;
            }
            for kv in 2..=6 {
                if used + kv + 2 <= c {
                    folds.push(kv);
                    tails(c, folds, visit);
                    folds.pop();
                }
            }
        }
        for regime in [Regime::JohnsonLinear, Regime::UniqueDecoding] {
            for d0 in c + 1..=(c + max_log_inv_rate).min(dsig_field::fp::TWO_ADICITY) {
                let mut folds = vec![first_fold];
                tails(c, &mut folds, &mut |f| try_plan(regime, d0, f));
            }
        }
        best.map(|(_, p)| p).ok_or(last_err)
    }

    /// The schedule of an explicit plan: per-round domains and folds of the combined row, with
    /// `grind` bits of proof of work on every query challenge.
    pub fn from_plan(
        num_vars: usize,
        log_rows: usize,
        regime: Regime,
        target_bits: f64,
        log_domains: Vec<usize>,
        folds: Vec<usize>,
        grind: usize,
    ) -> Result<Self, ScheduleError> {
        if !(1..=MAX_LOG_ROWS).contains(&log_rows) || num_vars <= log_rows + FINAL_VARS {
            return Err(ScheduleError::Size);
        }
        let fold = *folds.first().ok_or(ScheduleError::Fold)?;
        let config = Config { num_vars: num_vars - log_rows, fold, regime, target_bits, zk: false };
        let schedule = Schedule::from_plan_rows(config, log_domains, folds, grind, 1 << log_rows)?;
        Ok(Self { num_vars, log_rows, schedule })
    }

    /// The number of rows `m`.
    pub fn rows(&self) -> usize {
        1 << self.log_rows
    }

    /// Variables of a row.
    pub fn row_vars(&self) -> usize {
        self.num_vars - self.log_rows
    }

    /// Coefficients of a row, `k`.
    pub fn row_dim(&self) -> usize {
        1 << self.row_vars()
    }

    /// Out-of-domain points of the commitment.
    pub fn deep_points(&self) -> usize {
        self.schedule.ood0
    }

    /// Base-field values in a leaf: the `2^k0` values of one fiber, for every row.
    pub fn leaf_len(&self) -> usize {
        self.rows() << self.schedule.rounds[0].fold_vars
    }

    /// The descriptor a transcript of hash mode `H` absorbs.
    pub fn descriptor_for<H: WhirHash>(&self) -> Vec<u8> {
        let mut out = b"dsig-whir/lift/v1".to_vec();
        out.extend_from_slice(&(self.num_vars as u64).to_le_bytes());
        out.extend_from_slice(&(self.log_rows as u64).to_le_bytes());
        out.extend_from_slice(&WhirParams { schedule: self.schedule.clone() }.descriptor_for::<H>());
        out
    }

    /// An upper bound on [`LiftProof::to_bytes`] for `claims` claims: exact except for the
    /// Merkle siblings, which take their worst case.
    pub fn proof_bytes_bound(&self, claims: usize) -> usize {
        let s = &self.schedule;
        let r0 = s.rounds[0];
        let q = r0.queries.min(r0.fibers());
        // The combined row's bound, without out-of-domain answers in the proof, with `m` fibers
        // in every opened leaf of the first round, and with the row values of every claim.
        s.proof_bytes_max - EXT_BYTES * s.ood0
            + 8 * (self.rows() - 1) * (q << r0.fold_vars)
            + 4
            + EXT_BYTES * self.rows() * claims
    }

    /// This plan as a row of `liftedPlans` in `lean/Dsig/ConcreteSecurity/WhirLift.lean`, where
    /// `liftCheck` decides every term of its schedule in exact arithmetic: the regime, the
    /// variables of the combined row, the out-of-domain points, and per round the fold, the
    /// domain, the queries, the out-of-domain samples of the next oracle and `j` of
    /// `eta = sqrt(rho) j / 1024`.
    pub fn lean_row(&self) -> String {
        let s = &self.schedule;
        let regime = match s.config.regime {
            Regime::UniqueDecoding => "uniqueDecoding",
            Regime::Johnson => "johnson",
            Regime::JohnsonLinear => "johnsonLinear",
            Regime::ChaiFan => "chaiFan",
        };
        let rounds: Vec<String> = s
            .rounds
            .iter()
            .map(|r| {
                let eta = (r.eta * 1024.0 / r.rate.sqrt()).round() as usize;
                format!("({},{},{},{},{})", r.fold_vars, r.log_domain, r.queries, r.ood_next, eta)
            })
            .collect();
        format!(
            "({}, buildWithDomains .{regime} {} false {} [{}] {})",
            self.num_vars,
            s.config.num_vars,
            s.ood0,
            rounds.join(","),
            s.rounds[0].grind_bits
        )
    }

    /// The shape is in range and the schedule is the one its plan gives.
    fn check(&self) -> Result<(), WhirError> {
        if !(1..=MAX_LOG_ROWS).contains(&self.log_rows) || self.num_vars != self.schedule.config.num_vars + self.log_rows {
            return Err(WhirError::Shape);
        }
        check_canonical(&self.schedule, false, self.rows())
    }
}

/// The commitment: the root over all rows and the rows' values at the out-of-domain points.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiftCommitment<H: WhirHash = TurboShake400> {
    pub root: H::Digest,
    /// `P_i(alpha_t)`, point `t` after point, row `i` after row.
    pub deep: Vec<Ext5>,
}

impl<H: WhirHash> LiftCommitment<H> {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer(self.root.as_ref().to_vec());
        w.exts(&self.deep);
        w.0
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WhirError> {
        let mut r = Reader(bytes);
        let root = r.digest::<H>()?;
        let deep = r.exts()?;
        r.finish()?;
        Ok(Self { root, deep })
    }

    /// Replay the commitment phase on `t` and return the commitment with its out-of-domain
    /// points: the parameters and the root are absorbed, the points drawn, the values absorbed.
    /// `t` must be in the state the committer's channel was in ([`commit`]).
    pub fn pin<T: WordChannel>(&self, params: &LiftParams, t: &mut T) -> Result<Pinned<H>, WhirError> {
        if self.deep.len() != params.deep_points() * params.rows() {
            return Err(WhirError::Shape);
        }
        let alphas = draw_points::<T, H>(params, &self.root, t);
        t.absorb_field(b"whir/lift-deep", &self.deep);
        Ok(Pinned { commitment: self.clone(), alphas })
    }
}

/// A commitment together with the out-of-domain points its root gives. Only [`commit`] and
/// [`LiftCommitment::pin`] make one, so a verifier cannot take the points from a prover.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pinned<H: WhirHash = TurboShake400> {
    commitment: LiftCommitment<H>,
    alphas: Vec<Ext5>,
}

impl<H: WhirHash> Pinned<H> {
    pub fn commitment(&self) -> &LiftCommitment<H> {
        &self.commitment
    }

    pub fn points(&self) -> &[Ext5] {
        &self.alphas
    }
}

fn draw_points<T: WordChannel, H: WhirHash>(params: &LiftParams, root: &H::Digest, t: &mut T) -> Vec<Ext5> {
    t.absorb_bytes(b"whir/params", &params.descriptor_for::<H>());
    t.absorb_bytes(b"whir/root", root.as_ref());
    draw_exts(t, params.deep_points())
}

/// What the prover keeps of a commitment. It is opened by reference, any number of times.
pub struct LiftState<H: WhirHash = TurboShake400> {
    params: LiftParams,
    pinned: Pinned<H>,
    /// Monomial coefficients, row `i` at `[i k, (i + 1) k)`.
    coeffs: Vec<Fp>,
    /// Leaf `j` at `[j w, (j + 1) w)`, `w = m 2^k0`: row after row, the values of fiber `j`.
    leaves: Vec<Fp>,
    tree: H::Tree,
}

impl<H: WhirHash> LiftState<H> {
    pub fn pinned(&self) -> &Pinned<H> {
        &self.pinned
    }

    fn open_fibers(&self, queries: &[usize]) -> Opening<H> {
        let leaf = self.params.leaf_len();
        let mut o = Opening { siblings: H::open(&self.tree, queries), ..Opening::default() };
        for &q in queries {
            o.base.extend_from_slice(&self.leaves[q * leaf..(q + 1) * leaf]);
        }
        o
    }
}

/// Commit to the multilinear polynomial with hypercube values `evals` (length `2^num_vars`,
/// little-endian variables). The commitment phase runs on `t`: the parameters and the root are
/// absorbed, the out-of-domain points drawn, the rows' values there absorbed.
pub fn commit<T: WordChannel>(params: &LiftParams, evals: &[Fp], t: &mut T) -> (LiftCommitment, LiftState) {
    commit_with::<T, TurboShake400>(params, evals, t)
}

/// [`commit`] in hash mode `H`.
pub fn commit_with<T: WordChannel, H: WhirHash>(
    params: &LiftParams,
    evals: &[Fp],
    t: &mut T,
) -> (LiftCommitment<H>, LiftState<H>) {
    commit_owned(params, evals.to_vec(), t)
}

/// [`commit_with`] of a table the caller gives up: the state keeps it, as the rows' coefficients,
/// and no second copy of the table is made.
pub fn commit_owned<T: WordChannel, H: WhirHash>(
    params: &LiftParams,
    evals: Vec<Fp>,
    t: &mut T,
) -> (LiftCommitment<H>, LiftState<H>) {
    assert_eq!(evals.len(), 1 << params.num_vars, "evaluation table length");
    let (m, k) = (params.rows(), params.row_dim());
    let r0 = params.schedule.rounds[0];
    let (k0, bits) = (r0.fold_vars, r0.log_domain - r0.fold_vars);
    let (width, leaf) = (1usize << k0, m << k0);
    let mut coeffs = evals;
    for row in coeffs.chunks_exact_mut(k) {
        mobius(row);
    }
    let mut leaves = vec![Fp::ZERO; leaf << bits];
    for (i, row) in coeffs.chunks_exact(k).enumerate() {
        // `code[bit_reverse(x)]` is the row at the `x`-th domain point; fiber `j` is the block at
        // `bit_reverse(j)`, bit-reversed within ([`crate::domain::to_fibers`]).
        let code = encode(row, r0.log_domain);
        for_each_block_mut(&mut leaves, leaf, leaf << 8, |off, part| {
            for (local, out) in part.chunks_exact_mut(leaf).enumerate() {
                let block = bit_reverse(off / leaf + local, bits) << k0;
                for (s, o) in out[i * width..(i + 1) * width].iter_mut().enumerate() {
                    *o = code[block | bit_reverse(s, k0)];
                }
            }
        });
    }
    let digests = hash_leaves_with::<H>(1 << bits, |j| H::leaf0(None, None, &leaves[j * leaf..(j + 1) * leaf], None));
    let tree = H::tree(digests);
    let root = H::root(&tree);
    let alphas = draw_points::<T, H>(params, &root, t);
    let mut deep = vec![Ext5::ZERO; alphas.len() * m];
    if !alphas.is_empty() {
        for (i, row) in coeffs.chunks_exact(k).enumerate() {
            for (point, value) in eval_base_polys(row, &alphas).into_iter().enumerate() {
                deep[point * m + i] = value;
            }
        }
    }
    t.absorb_field(b"whir/lift-deep", &deep);
    let commitment = LiftCommitment { root, deep };
    let pinned = Pinned { commitment: commitment.clone(), alphas };
    (commitment, LiftState { params: params.clone(), pinned, coeffs, leaves, tree })
}

/// A lifted opening: the row values of every claim and the WHIR proof of the combined row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiftProof<H: WhirHash = TurboShake400> {
    /// `U_i(z_lo)` for every claim, claim after claim, row `i` after row.
    pub rows: Vec<Ext5>,
    /// The rounds on the combined row. Its out-of-domain answers are empty: the commitment
    /// carries them.
    pub inner: WhirProof<H>,
}

impl<H: WhirHash> LiftProof<H> {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer(Vec::new());
        w.exts(&self.rows);
        w.0.extend_from_slice(&self.inner.to_bytes());
        w.0
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, WhirError> {
        let mut r = Reader(bytes);
        let rows = r.exts()?;
        let inner = WhirProof::decode(r.0)?;
        Ok(Self { rows, inner })
    }
}

/// Absorb the parameters, the commitment with its points, and the claims.
fn bind<T: WordChannel, H: WhirHash>(
    params: &LiftParams,
    pinned: &Pinned<H>,
    claims: &[(Vec<Ext5>, Ext5)],
    t: &mut T,
) -> Result<(), WhirError> {
    if claims.is_empty() || claims.len() > MAX_CLAIMS || claims.iter().any(|(z, _)| z.len() != params.num_vars) {
        return Err(WhirError::Claims);
    }
    if pinned.alphas.len() != params.deep_points() || pinned.commitment.deep.len() != params.deep_points() * params.rows() {
        return Err(WhirError::Shape);
    }
    t.absorb_bytes(b"whir/params", &params.descriptor_for::<H>());
    t.absorb_bytes(b"whir/commitment", &pinned.commitment.to_bytes());
    t.absorb_field(b"whir/lift-points", &pinned.alphas);
    t.absorb_words(b"whir/claims", &[claims.len() as u64]);
    for (z, v) in claims {
        t.absorb_field(b"whir/claim-point", z);
        t.absorb_field(b"whir/claim-value", &[*v]);
    }
    Ok(())
}

/// The claims on the combined row after the row challenge `r`, combined by powers of a fresh
/// challenge: `U_r(z_lo) = <r, v>` for every claim, then `U_r(alpha) = <r, c>` for every
/// out-of-domain point.
fn combined_claims<T: WordChannel>(
    params: &LiftParams,
    alphas: &[Ext5],
    deep: &[Ext5],
    claims: &[(Vec<Ext5>, Ext5)],
    rows: &[Ext5],
    r: &[Ext5],
    t: &mut T,
) -> (Vec<Term>, Ext5) {
    let (m, c) = (params.rows(), params.row_vars());
    let gamma = t.challenge::<Ext5>();
    let combine = |v: &[Ext5]| r.iter().zip(v).map(|(a, b)| *a * *b).sum::<Ext5>();
    let points = claims.iter().map(|(z, _)| z[..c].to_vec()).chain(alphas.iter().map(|a| pow_point(*a, c)));
    let values = rows.chunks_exact(m).chain(deep.chunks_exact(m));
    let mut coef = Ext5::ONE;
    let mut sigma = Ext5::ZERO;
    let mut terms = Vec::with_capacity(claims.len() + alphas.len());
    for (point, v) in points.zip(values) {
        sigma += coef * combine(v);
        terms.push(Term { coef, offset: 0, point });
        coef *= gamma;
    }
    (terms, sigma)
}

/// The combined word at the opened fibers, folded by round 0's challenges: fiber value `s` of
/// leaf `j` is `sum_i r_i` times row `i`'s value there.
fn fold_lifted(spec: RoundSpec, m: usize, base: &[Fp], queries: &[usize], r: &[Ext5], r_fold: &[Ext5]) -> Vec<Ext5> {
    let width = 1usize << spec.fold_vars;
    let mut column = vec![Fp::ZERO; m];
    let mut fiber = vec![Ext5::ZERO; width];
    queries
        .iter()
        .zip(base.chunks_exact(m * width))
        .map(|(&q, values)| {
            for (s, o) in fiber.iter_mut().enumerate() {
                for (i, x) in column.iter_mut().enumerate() {
                    *x = values[i * width + s];
                }
                *o = dot_base(r, &column);
            }
            let (x0, zeta) = fiber_base(spec.log_domain, spec.fold_vars, q);
            fold_fiber(&fiber, x0, zeta, r_fold)
        })
        .collect()
}

/// Prove `f(point_i) = value_i` for every claim on the committed polynomial. The statement (the
/// parameters, the commitment with its points, the claims) is absorbed into `t` first, so `t`
/// may be a fresh channel or the one [`commit`] ran on.
pub fn open<T: WordChannel, H: WhirHash>(
    params: &LiftParams,
    state: &LiftState<H>,
    claims: &[(Vec<Ext5>, Ext5)],
    t: &mut T,
) -> Result<LiftProof<H>, WhirError> {
    if *params != state.params {
        return Err(WhirError::Shape);
    }
    bind(params, &state.pinned, claims, t)?;
    let (m, k, c) = (params.rows(), params.row_dim(), params.row_vars());
    let coeffs = &state.coeffs;
    // A row's value is its coefficients against the point's monomials, of which only the nonzero
    // ones are visited: a claim on a slot of the table (Boolean high coordinates) costs the slot's
    // size times the ones among them, for every row, and not the table's.
    let mut rows = Vec::with_capacity(claims.len() * m);
    for (z, _) in claims {
        let mono = mono_entries(&z[..c], k);
        rows.extend((0..m).map(|i| residue(&coeffs[i * k..(i + 1) * k], 0, &mono)[0]));
    }
    t.absorb_field(b"whir/lift-rows", &rows);
    let r = draw_exts(t, m);
    let folded: Vec<Ext5> = par::map_range(k, 1 << 10, |j| {
        let mut column = [Fp::ZERO; 1 << MAX_LOG_ROWS];
        for (i, x) in column[..m].iter_mut().enumerate() {
            *x = coeffs[i * k + j];
        }
        dot_base(&r, &column[..m])
    });
    let (terms, sigma) = combined_claims(params, &state.pinned.alphas, &state.pinned.commitment.deep, claims, &rows, &r, t);
    let mut w = vec![Ext5::ZERO; k];
    for term in &terms {
        add_ext_term(&mut w, term.coef, &term.point);
    }
    let hyp = padded_zeta(&folded, c);
    let first = RoundProof { sumcheck: Vec::new(), mask_claim: None, next_root: None, next_ood: Vec::new(), opening: Opening::default() };
    let start = Round0 { ood: Vec::new(), first, coef: folded, hyp, w, sigma, r: Vec::new(), beta: None, terms };
    let inner = finish_rounds(
        &params.schedule,
        start,
        &|queries| state.open_fibers(queries),
        &|spec, opening, queries, r_fold| fold_lifted(spec, m, &opening.base, queries, &r, r_fold),
        t,
    )?;
    Ok(LiftProof { rows, inner })
}

/// Verify `proof` for `claims` against a pinned commitment (see [`open`] for the transcript).
pub fn verify<T: WordChannel, H: WhirHash>(
    params: &LiftParams,
    pinned: &Pinned<H>,
    claims: &[(Vec<Ext5>, Ext5)],
    proof: &LiftProof<H>,
    t: &mut T,
) -> Result<(), WhirError> {
    params.check()?;
    bind(params, pinned, claims, t)?;
    let (m, c) = (params.rows(), params.row_vars());
    if proof.rows.len() != claims.len() * m || !proof.inner.ood.is_empty() {
        return Err(WhirError::Shape);
    }
    for ((z, y), v) in claims.iter().zip(proof.rows.chunks_exact(m)) {
        let selectors = eq_table(&z[c..]);
        if selectors.iter().zip(v).map(|(a, b)| *a * *b).sum::<Ext5>() != *y {
            return Err(WhirError::RowClaim);
        }
    }
    t.absorb_field(b"whir/lift-rows", &proof.rows);
    let r = draw_exts(t, m);
    let (terms, sigma) = combined_claims(params, &pinned.alphas, &pinned.commitment.deep, claims, &proof.rows, &r, t);
    verify_rounds_core(
        &params.schedule,
        false,
        pinned.commitment.root,
        terms,
        sigma,
        &proof.inner,
        t,
        &mut |spec: &RoundSpec, opening: &Opening<H>, queries: &[usize], r_fold: &[Ext5], _beta: Option<Ext5>, root: &H::Digest| {
            let leaf = m << spec.fold_vars;
            if opening.base.len() != queries.len() * leaf || !opening.ext.is_empty() || !opening.salts.is_empty() {
                return Err(WhirError::Shape);
            }
            let leaves: Vec<(usize, H::Digest)> = queries
                .iter()
                .zip(opening.base.chunks_exact(leaf))
                .map(|(&q, values)| (q, H::leaf0(None, None, values, None)))
                .collect();
            if H::root_from_opening(spec.log_domain - spec.fold_vars, &leaves, &opening.siblings).as_ref() != Some(root) {
                return Err(WhirError::Merkle { round: 0 });
            }
            Ok(fold_lifted(*spec, m, &opening.base, queries, &r, r_fold))
        },
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schedule::{FIELD_BITS, TermKind};
    use dsig_field::Transcript;
    use dsig_field::poly::mle_eval_base;
    use dsig_field::rng::XofRng;

    type Claims = Vec<(Vec<Ext5>, Ext5)>;

    struct Instance {
        params: LiftParams,
        evals: Vec<Fp>,
        commitment: LiftCommitment,
        state: LiftState,
        claims: Claims,
    }

    fn instance(n: usize, claims: usize, seed: u8) -> Instance {
        let params = LiftParams::new(n).unwrap();
        let mut rng = XofRng::from_seed([seed; 32]);
        let evals: Vec<Fp> = (0..1usize << n).map(|_| rng.fp()).collect();
        let (commitment, state) = commit(&params, &evals, &mut Transcript::new(b"lift/commit"));
        let claims = (0..claims)
            .map(|_| {
                let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
                let v = mle_eval_base(&evals, &z);
                (z, v)
            })
            .collect();
        Instance { params, evals, commitment, state, claims }
    }

    fn pin(i: &Instance) -> Pinned {
        i.commitment.pin(&i.params, &mut Transcript::new(b"lift/commit")).unwrap()
    }

    fn prove(i: &Instance) -> LiftProof {
        open(&i.params, &i.state, &i.claims, &mut Transcript::new(b"lift/open")).unwrap()
    }

    fn check(i: &Instance, pinned: &Pinned, claims: &Claims, proof: &LiftProof) -> Result<(), WhirError> {
        verify(&i.params, pinned, claims, proof, &mut Transcript::new(b"lift/open"))
    }

    #[test]
    fn lifted_opening_verifies_round_trips_and_fits_its_bound() {
        for (n, claims) in [(10, 1), (12, 2), (13, 1)] {
            let i = instance(n, claims, n as u8);
            let pinned = pin(&i);
            assert_eq!(&pinned, i.state.pinned(), "the verifier derives the committer's points");
            let proof = prove(&i);
            assert_eq!(check(&i, &pinned, &i.claims, &proof), Ok(()), "n = {n}");
            let bytes = proof.to_bytes();
            assert!(bytes.len() <= i.params.proof_bytes_bound(claims), "{} > bound", bytes.len());
            assert_eq!(LiftProof::decode(&bytes).as_ref(), Ok(&proof));
            assert_eq!(LiftCommitment::decode(&i.commitment.to_bytes()).as_ref(), Ok(&i.commitment));
            assert_eq!(proof.inner.ood.len(), 0);
            assert_eq!(i.commitment.deep.len(), i.params.deep_points() * 8);
            // A second opening of the same commitment, at other points, by reference.
            let mut rng = XofRng::from_seed([200; 32]);
            let z: Vec<Ext5> = (0..n).map(|_| rng.ext5()).collect();
            let again: Claims = vec![(z.clone(), mle_eval_base(&i.evals, &z))];
            let proof2 = open(&i.params, &i.state, &again, &mut Transcript::new(b"lift/open")).unwrap();
            assert_eq!(check(&i, &pinned, &again, &proof2), Ok(()));
        }
    }

    /// The row values are the rows' own evaluations and the out-of-domain values the rows'
    /// polynomials at the points: the two facts the reduction's claims are about.
    #[test]
    fn row_values_and_out_of_domain_values_are_those_of_the_rows() {
        let i = instance(12, 1, 7);
        let (m, k, c) = (i.params.rows(), i.params.row_dim(), i.params.row_vars());
        let proof = prove(&i);
        let z = &i.claims[0].0;
        for row in 0..m {
            assert_eq!(proof.rows[row], mle_eval_base(&i.evals[row * k..(row + 1) * k], &z[..c]));
        }
        let pinned = pin(&i);
        assert!(i.params.deep_points() >= 1, "a list-decoding regime pins by at least one point");
        for (t, alpha) in pinned.points().iter().enumerate() {
            for row in 0..m {
                // The row as a univariate polynomial is its multilinear at (a, a^2, a^4, ...).
                let at = mle_eval_base(&i.evals[row * k..(row + 1) * k], &pow_point(*alpha, c));
                assert_eq!(i.commitment.deep[t * m + row], at);
            }
        }
    }

    /// Claims on slots of the table: Boolean coordinates among a row's own variables and among
    /// the row index. The row values are still every row's evaluation at the low point, the
    /// opening verifies, and a claim on the neighbouring slot with the same value does not.
    #[test]
    fn claims_with_boolean_coordinates_open() {
        let n = 13;
        let mut i = instance(n, 1, 21);
        let (m, k, c) = (i.params.rows(), i.params.row_dim(), i.params.row_vars());
        let mut rng = XofRng::from_seed([77; 32]);
        // Slots of 2^6 cells at five offsets, zero and one bits in both parts of the address.
        i.claims = [0usize, 0b0101101, 0b1111111, 0b1000000, 0b0010010]
            .into_iter()
            .map(|slot| {
                let mut z: Vec<Ext5> = (0..6).map(|_| rng.ext5()).collect();
                z.extend((0..n - 6).map(|b| Ext5::from_u64((slot >> b & 1) as u64)));
                let v = mle_eval_base(&i.evals, &z);
                (z, v)
            })
            .collect();
        let proof = prove(&i);
        for (j, (z, _)) in i.claims.iter().enumerate() {
            for row in 0..m {
                assert_eq!(proof.rows[j * m + row], mle_eval_base(&i.evals[row * k..(row + 1) * k], &z[..c]), "claim {j}, row {row}");
            }
        }
        let pinned = pin(&i);
        assert_eq!(check(&i, &pinned, &i.claims, &proof), Ok(()));
        let mut moved = i.claims.clone();
        moved[1].0[7] = Ext5::ONE - moved[1].0[7];
        assert!(check(&i, &pinned, &moved, &proof).is_err());
    }

    #[test]
    fn false_and_inconsistent_statements_are_refused() {
        let i = instance(12, 2, 9);
        let pinned = pin(&i);
        let proof = prove(&i);
        let m = i.params.rows();

        // A claimed value the rows do not combine to.
        let mut wrong = i.claims.clone();
        wrong[1].1 += Ext5::ONE;
        assert_eq!(check(&i, &pinned, &wrong, &proof), Err(WhirError::RowClaim));

        // Row values that still combine to the claimed value but are not the rows' values: the
        // outer check passes and the combined row's claim is false.
        let mut bad = proof.clone();
        let selectors = eq_table(&i.claims[0].0[i.params.row_vars()..]);
        bad.rows[0] += selectors[1];
        bad.rows[1] -= selectors[0];
        assert!(matches!(check(&i, &pinned, &i.claims, &bad), Err(e) if e != WhirError::RowClaim));

        // A proof made for the false row values from the start (every later message follows
        // them) is refused too.
        let mut cheat = LiftState {
            params: i.params.clone(),
            pinned: i.state.pinned.clone(),
            coeffs: i.state.coeffs.clone(),
            leaves: i.state.leaves.clone(),
            tree: i.state.tree.clone(),
        };
        cheat.coeffs[0] += Fp::ONE;
        let mut moved = i.claims.clone();
        for (z, v) in &mut moved {
            // Row 0's constant coefficient moved by one: the polynomial moved by eq(z_hi, 0).
            *v += eq_table(&z[i.params.row_vars()..])[0];
        }
        let forged = open(&i.params, &cheat, &moved, &mut Transcript::new(b"lift/open")).unwrap();
        assert!(check(&i, &pinned, &moved, &forged).is_err());

        // A changed out-of-domain value, in the commitment the verifier holds.
        let mut other = i.commitment.clone();
        other.deep[m - 1] += Ext5::ONE;
        let repinned = other.pin(&i.params, &mut Transcript::new(b"lift/commit")).unwrap();
        assert!(check(&i, &repinned, &i.claims, &proof).is_err());

        // Points from another commitment-phase channel.
        let elsewhere = i.commitment.pin(&i.params, &mut Transcript::new(b"lift/other")).unwrap();
        assert_ne!(elsewhere.points(), pinned.points());
        assert!(check(&i, &elsewhere, &i.claims, &proof).is_err());

        // An opened leaf with one value changed, and a leaf of the wrong width.
        let mut leaf = proof.clone();
        leaf.inner.rounds[0].opening.base[3] += Fp::ONE;
        assert_eq!(check(&i, &pinned, &i.claims, &leaf), Err(WhirError::Merkle { round: 0 }));
        let mut short = proof.clone();
        short.inner.rounds[0].opening.base.pop();
        assert_eq!(check(&i, &pinned, &i.claims, &short), Err(WhirError::Shape));

        // Out-of-domain answers in the proof, a missing row value, another opening's transcript.
        let mut extra = proof.clone();
        extra.inner.ood.push(Ext5::ONE);
        assert_eq!(check(&i, &pinned, &i.claims, &extra), Err(WhirError::Shape));
        let mut fewer = proof.clone();
        fewer.rows.pop();
        assert_eq!(check(&i, &pinned, &i.claims, &fewer), Err(WhirError::Shape));
        assert!(verify(&i.params, &pinned, &i.claims, &proof, &mut Transcript::new(b"lift/else")).is_err());
    }

    /// One row far from the code: half of its fibers replaced, the tree rebuilt over them,
    /// everything else honest. The combined word is far too, and the queries find it.
    #[test]
    fn a_row_far_from_the_code_is_refused() {
        let mut i = instance(12, 1, 11);
        let (m, leaf) = (i.params.rows(), i.params.leaf_len());
        let width = leaf / m;
        let mut rng = XofRng::from_seed([5; 32]);
        let fibers = i.params.schedule.rounds[0].fibers();
        for j in (0..fibers).step_by(2) {
            for v in &mut i.state.leaves[j * leaf + 3 * width..j * leaf + 4 * width] {
                *v = rng.fp();
            }
        }
        let digests = hash_leaves_with::<TurboShake400>(fibers, |j| {
            TurboShake400::leaf0(None, None, &i.state.leaves[j * leaf..(j + 1) * leaf], None)
        });
        i.state.tree = TurboShake400::tree(digests);
        let root = TurboShake400::root(&i.state.tree);
        // The out-of-domain points follow the new root; the values are the honest rows' there.
        let mut t = Transcript::new(b"lift/commit");
        let alphas = draw_points::<_, TurboShake400>(&i.params, &root, &mut t);
        let k = i.params.row_dim();
        let mut deep = vec![Ext5::ZERO; alphas.len() * m];
        for (row, coeffs) in i.state.coeffs.chunks_exact(k).enumerate() {
            for (point, value) in eval_base_polys(coeffs, &alphas).into_iter().enumerate() {
                deep[point * m + row] = value;
            }
        }
        i.commitment = LiftCommitment { root, deep };
        i.state.pinned = Pinned { commitment: i.commitment.clone(), alphas };
        let pinned = pin(&i);
        assert_eq!(&pinned, i.state.pinned());
        let proof = prove(&i);
        assert!(check(&i, &pinned, &i.claims, &proof).is_err());
    }

    #[test]
    fn schedule_counts_the_row_challenge_and_meets_its_target() {
        for n in MIN_VARS..=MAX_VARS {
            let p = LiftParams::new(n).unwrap();
            let s = &p.schedule;
            assert_eq!((p.rows(), s.rounds[0].fold_vars, s.config.num_vars), (8, 2, n - 3));
            assert!(s.config.regime.is_proven());
            assert!(s.rbr_bits >= s.required_rbr_bits && s.qrom_bits >= DEFAULT_TARGET_BITS, "n = {n}");
            let lift: Vec<_> = s.terms.iter().filter(|t| t.kind == TermKind::Lift).collect();
            assert_eq!(lift.len(), 1);
            assert!(lift[0].bits >= s.required_rbr_bits);
            // (m - 1) err* + (l + 1) / |E| is above its field part alone.
            assert!(lift[0].bits <= FIELD_BITS - (s.rounds[0].list + 1.0).log2());
            // The same plan without rows is a plain schedule: no row term, one challenge round
            // fewer; and a lifted schedule is not accepted as a plain one.
            let domains: Vec<usize> = s.rounds.iter().map(|r| r.log_domain).collect();
            let folds: Vec<usize> = s.rounds.iter().map(|r| r.fold_vars).collect();
            let plain = Schedule::from_plan_with_domains(s.config, domains, folds, s.rounds[0].grind_bits).unwrap();
            assert!(plain.terms.iter().all(|t| t.kind != TermKind::Lift));
            assert_eq!(plain.challenge_rounds + 1, s.challenge_rounds);
            assert_eq!(check_canonical(s, false, 1), Err(WhirError::Shape));
            assert_eq!(check_canonical(s, false, 8), Ok(()));
            if s.config.regime != Regime::UniqueDecoding {
                assert!(p.deep_points() >= 1 && s.terms.iter().any(|t| t.round == 0 && t.kind == TermKind::OutOfDomain));
            }
        }
    }

    /// Every shipped plan is a row of `Dsig.ConcreteSecurity.Whir.liftedPlans`, which
    /// `liftedPlans_checked` checks in exact arithmetic, and Lean has no other row: the rows of
    /// the Lean source are those the shipped plans print, in order.
    #[test]
    fn shipped_plans_are_the_ones_lean_checks() {
        const LEAN: &str = include_str!("../../../lean/Dsig/ConcreteSecurity/WhirLift.lean");
        let lean: Vec<&str> = LEAN
            .lines()
            .skip_while(|l| !l.starts_with("def liftedPlans"))
            .skip(1)
            .take_while(|l| !l.trim().is_empty())
            .map(|l| l.trim().trim_start_matches('[').trim_end_matches(']').trim_end_matches(','))
            .collect();
        let shipped: Vec<String> =
            crate::plans::LIFT_PLANS.iter().map(|p| LiftParams::new(p.num_vars).unwrap().lean_row()).collect();
        assert_eq!(lean, shipped);
        // The three sizes the note measures, as they were first checked.
        for (n, row) in [
            (16, "(16, buildWithDomains .johnsonLinear 13 false 1 [(2,17,126,1,15),(3,16,100,0,8)] 16)"),
            (18, "(18, buildWithDomains .johnsonLinear 15 false 1 [(2,19,127,1,25),(3,18,101,1,13),(2,17,72,0,16)] 16)"),
            (20, "(20, buildWithDomains .johnsonLinear 17 false 1 [(2,21,128,1,40),(3,20,101,1,21),(4,19,72,0,26)] 16)"),
        ] {
            assert_eq!(LiftParams::new(n).unwrap().lean_row(), row);
        }
    }

    #[test]
    fn shapes_outside_the_range_are_refused() {
        assert_eq!(LiftParams::optimized(9, 3, 2, 4, DEFAULT_TARGET_BITS, 16).err(), Some(ScheduleError::Size));
        assert_eq!(LiftParams::optimized(16, 0, 2, 4, DEFAULT_TARGET_BITS, 16).err(), Some(ScheduleError::Size));
        assert_eq!(LiftParams::optimized(16, 7, 2, 4, DEFAULT_TARGET_BITS, 16).err(), Some(ScheduleError::Size));
        assert_eq!(LiftParams::optimized(16, 3, 2, 0, DEFAULT_TARGET_BITS, 16).err(), Some(ScheduleError::Size));
        assert_eq!(LiftParams::optimized(16, 3, 0, 4, DEFAULT_TARGET_BITS, 16).err(), Some(ScheduleError::Fold));
        assert_eq!(LiftParams::new(9).err(), Some(ScheduleError::Size));
        assert_eq!(LiftParams::new(31).err(), Some(ScheduleError::Size));
        let mut p = LiftParams::new(12).unwrap();
        p.log_rows = 2;
        assert_eq!(p.check(), Err(WhirError::Shape));
    }
}
