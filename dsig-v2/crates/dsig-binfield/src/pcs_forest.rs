//! One opening of several committed tables: every claim on `2^k` separately committed
//! [`BinPcs`](super) tables of one shape is proved by one sum-check, one fold chain and one set
//! of query positions, read in each table's own stage-0 tree.
//!
//! # Construction
//!
//! Tables `T_0 .. T_(N-1)`, `N = 2^k`, each committed by [`commit`] under the same parameters,
//! with roots `R_i` and claims `T_i~(z) = v`. Read them as one table `T(i, x) = T_i(x)` of
//! `N 2^w` words whose commitment is the `N` roots; a claim on `T_i` at `z` is a claim on `T` at
//! `(z, i)`. The opening of `T` is the opening of [`super`] with `k` rounds in front that bind
//! the table index:
//!
//! 1. *Lanes, `eta`, `alpha`, `gamma`.* Each claim sends its 64 lane evaluations of its own
//!    table; then `eta`, `alpha` and `gamma` are drawn. Claim `j` of a table is weighted by
//!    `eta^j`, counted within the table from `1`, exactly as that table's own opening weights it.
//!    Table `i` gets the claim `sigma_i` ([`ring_sigma`] of its combined lanes) and the dual
//!    weight `W_i = phi_alpha(sum_j eta^j z_j^c)`, so `<p_i, W_i> = sigma_i` for its committed
//!    coefficients `p_i` is the ring-switched claim of its own opening. The tables are combined
//!    by powers of `gamma` outside `phi_alpha`: the claim proved is
//!    `sum_i gamma^i <p_i, W_i> = sum_i gamma^i sigma_i`, with weights `gamma^i W_i`.
//! 2. *Index rounds.* Round `j` pairs the tables `(2a, 2a + 1)` and sends `(c0, c2)` of the
//!    quadratic `g(X) = sum_a <p_2a + X (p_2a + p_(2a+1)), W_2a + X (W_2a + W_(2a+1))>`, whose
//!    values at `0` and `1` sum to the claim. At the challenge `r_j` the claim becomes `g(r_j)`
//!    and each pair becomes one table `p_2a + r_j (p_2a + p_(2a+1))` with the weight bound the
//!    same way. After `k` rounds one polynomial `p* = sum_i e_i p_i` and one weight
//!    `W* = sum_i e_i W_i` remain, `e_i = eq(r, i)` ([`index_weights`]).
//! 3. *The opening of `p*`.* The sum-check `<p*, W*> = claim`, its lockstep affine folds, the
//!    inner trees, the final polynomial and the grinding are those of [`super`]. The stage-0
//!    word of `p*` is `sum_i e_i c_i` for the committed codewords `c_i`: it has no tree. A query
//!    opens the same fiber in every table's stage-0 tree, the verifier checks each against its
//!    root and combines the fibers with `e_i`; from there on the query is a query of [`super`].
//!
//! # What is proved, and from what
//!
//! Each root is opened once, with all its claims: inside the Johnson radius a root fixes a short
//! list of codewords, and two openings of one root in different transcripts may bind different
//! members of it. `gamma` is drawn after every lane evaluation, `eta` and `alpha`, so each
//! difference `<p_i, W_i> - sigma_i` is fixed before it; if one is not zero, their combination
//! `sum_i gamma^i (<p_i, W_i> - sigma_i)` is a nonzero polynomial of degree at most `N - 1` in
//! `gamma` and vanishes for at most `N - 1` values. The index rounds are a sum-check: a false
//! claim survives a round for at most two values of `r_j` (`PanZk.Zkvm.ForestRound.round_bound`).
//! The combination `sum_i e_i c_i` is a line through the words of each pair, `k` times: by the proximity gap for lines (BCIKS20,
//! Theorem 1.4, any evaluation domain, radius up to the Johnson bound), if the combination is
//! within the opening's radius of the code for more than a `k eps` fraction of `r`, the words
//! agree with codewords on one common set, with `eps` of order `n^2 / (rho^(3/2) |F|)`
//! (`2^-235` at `n = 2^25`, rate `1/16`, `|F| = 2^320`). The query count and the agreement of
//! the opening are unchanged; the ledger gains `(N - 1) / |F| + k (eps + 2 / |F|)`. The line
//! gap is taken from the paper; the tree's kernel-checked statement is the affine combiner of the
//! fold rounds.
//!
//! # Cost
//!
//! Against `N` openings: one sum-check, fold chain, final polynomial and one set of inner trees
//! in place of `N`; stage 0 is still read `N` times. A verifier hashes
//! `N q (leaf + h_0) + q sum_(s > 0) (leaf_s + h_s)` nodes where `N` openings hash
//! `N q sum_s (leaf_s + h_s)`. The prover holds every table's coefficients and codeword.

use super::*;

/// One opening of `2^k` committed tables ([`open`], [`verify`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForestProof {
    /// Per table, per claim on it, the 64 lane evaluations.
    pub lane_evals: Vec<Vec<[BinExt; 64]>>,
    /// `(c0, c2)` of each round over the table index, low bit first.
    pub index_rounds: Vec<[BinExt; 2]>,
    /// Per table, its stage-0 fibers at the shared (sorted, distinct) query positions and their
    /// siblings in its own tree.
    pub stage0: Vec<TreeOpening>,
    /// The opening of the combined polynomial: no lane evaluations and an empty first opening.
    pub rest: BinPcsProof,
}

impl ForestProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.count(self.lane_evals.len());
        for lanes in &self.lane_evals {
            w.count(lanes.len());
            lanes.iter().for_each(|s| w.exts(s));
        }
        w.count(self.index_rounds.len());
        self.index_rounds.iter().for_each(|c| w.exts(c));
        w.count(self.stage0.len());
        for op in &self.stage0 {
            w.count(op.base_fibers.len());
            w.gf64s(&op.base_fibers);
            w.count(op.siblings.len());
            w.digests(&op.siblings);
        }
        let rest = self.rest.to_bytes();
        w.count(rest.len());
        w.part(&rest);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let n = r.count_within(MAX_TABLES, 2 * COUNT_BYTES)?;
        let mut lane_evals = Vec::with_capacity(n);
        for _ in 0..n {
            let claims = r.count_within(MAX_CLAIMS, 64 * BIN_EXT_BYTES)?;
            lane_evals.push(
                (0..claims)
                    .map(|_| r.exts(64).map(|v| <[BinExt; 64]>::try_from(v).expect("64 elements")))
                    .collect::<Option<Vec<_>>>()?,
            );
        }
        let rounds = r.count_within(MAX_TABLES.trailing_zeros() as usize, 2 * BIN_EXT_BYTES)?;
        let index_rounds = (0..rounds).map(|_| Some([r.ext()?, r.ext()?])).collect::<Option<Vec<_>>>()?;
        let trees = r.count_within(MAX_TABLES, 2 * COUNT_BYTES)?;
        let mut stage0 = Vec::with_capacity(trees);
        for _ in 0..trees {
            let nb = r.count_within(1 << 20, 8)?;
            let base_fibers = r.gf64s(nb)?;
            let ns = r.count_within(1 << 20, BIN_DIGEST_BYTES)?;
            let siblings = r.digests(ns)?;
            stage0.push(TreeOpening { base_fibers, ext_fibers: Vec::new(), siblings });
        }
        let len = r.count()?;
        let rest = BinPcsProof::from_bytes(r.part(len)?)?;
        r.finish()?;
        Some(Self { lane_evals, index_rounds, stage0, rest })
    }
}

/// The most tables one opening takes.
pub const MAX_TABLES: usize = 256;

/// A table's claims: bit-level points and values, as [`open`](super::open) takes them.
pub type Claims = [(Vec<BinExt>, BinExt)];

fn shape(params: &BinPcsParams, tables: usize, claims: &[&Claims]) -> Result<usize, BinPcsError> {
    if !tables.is_power_of_two() || !(2..=MAX_TABLES).contains(&tables) || claims.len() != tables {
        return Err(BinPcsError::Shape);
    }
    if claims.iter().map(|c| c.len()).sum::<usize>() > MAX_CLAIMS {
        return Err(BinPcsError::Claims);
    }
    for c in claims {
        validate_pcs_claims(params, c, None)?;
    }
    Ok(tables.trailing_zeros() as usize)
}

/// Bind the statement: the parameters, each root and each claim, unless the caller's transcript
/// already depends on all of them (`bound`); then the table count.
fn bind(params: &BinPcsParams, roots: &[BinDigest], claims: &[&Claims], bound: bool, t: &mut BinTranscript) {
    if !bound {
        t.absorb_words(b"binpcs/params", &params.descriptor_words());
        for (root, table) in roots.iter().zip(claims) {
            t.absorb_digest(b"binpcs/root0", root);
            t.absorb_count(b"binpcs/num_claims", table.len());
            for (z, v) in table.iter() {
                t.absorb_ext(b"binpcs/point", z);
                t.absorb_ext(b"binpcs/value", &[*v]);
            }
        }
    }
    t.absorb_count(b"binpcs/forest", roots.len());
    t.align();
}

/// `e_i = eq(r, i)`, bit `j` of `i` bound by `r[j]`: the weight of table `i` after the index rounds.
pub fn index_weights(r: &[BinExt]) -> Vec<BinExt> {
    let mut e = vec![BinExt::ONE];
    for &rj in r.iter().rev() {
        e = e.iter().flat_map(|&x| [x ^ (x * rj), x * rj]).collect();
    }
    e
}

/// Each claim's power of `eta`, counted within its own table from `1`: a table's claims are
/// batched as its own opening batches them.
fn eta_powers(eta: BinExt, claims: &[&Claims]) -> Vec<Vec<BinExt>> {
    claims
        .iter()
        .map(|table| {
            let mut cur = BinExt::ONE;
            table
                .iter()
                .map(|_| {
                    let p = cur;
                    cur *= eta;
                    p
                })
                .collect()
        })
        .collect()
}

/// `gamma^i` for each of `n` tables.
fn gamma_powers(gamma: BinExt, n: usize) -> Vec<BinExt> {
    core::iter::successors(Some(BinExt::ONE), |&g| Some(g * gamma)).take(n).collect()
}

/// Each table's weight at the sum-check point `r'`: `gamma^i W_i~(r')`, where `W_i~(r')` is the
/// weight of table `i`'s own opening (its claims at the powers of `eta` from `1`). `gamma^i`
/// multiplies outside `phi_alpha`, as `e_i` does.
fn table_weights(frob: &RingFrobCoeffs, r_prime: &[BinExt], claims: &[&Claims], eta: BinExt, gamma: BinExt) -> Vec<BinExt> {
    claims
        .iter()
        .zip(eta_powers(eta, claims))
        .zip(gamma_powers(gamma, claims.len()))
        .map(|((table, eps), g)| g * frob.eval_sum(r_prime, table.iter().zip(eps).map(|((z, _), ep)| (&z[6..], ep))))
        .collect()
}

/// `sigma_i` of one table: [`ring_sigma`] of its lanes combined with its claims' powers.
fn table_sigma(lanes: &[[BinExt; 64]], powers: &[BinExt], pows: &[BinExt; 320]) -> BinExt {
    let mut combined = [BinExt::ZERO; 64];
    for (s, &ep) in lanes.iter().zip(powers) {
        for u in 0..64 {
            combined[u] ^= ep * s[u];
        }
    }
    ring_sigma(&combined, pows)
}

const CHUNK: usize = 1 << 12;

/// `(c0, c2)` of one pair of an index round: `<a, wa>` and `<a + b, wa + wb>`.
fn pair_terms<P: Coeffs>(a: &[P], b: &[P], wa: &[BinExt], wb: &[BinExt], lift: impl Fn(P) -> BinExt + Sync) -> [BinExt; 2] {
    let n = a.len();
    par::fold_range(
        n.div_ceil(CHUNK),
        1,
        || ([BinExt::ZERO; 2], vec![BinExt::ZERO; CHUNK], vec![BinExt::ZERO; CHUNK], vec![BinExt::ZERO; CHUNK]),
        |(acc, mut pa, mut ps, mut ws), blk| {
            let at = blk * CHUNK;
            let len = CHUNK.min(n - at);
            for i in 0..len {
                pa[i] = lift(a[at + i]);
                ps[i] = pa[i] ^ lift(b[at + i]);
                ws[i] = wa[at + i] ^ wb[at + i];
            }
            let c0 = dot(&pa[..len], &wa[at..at + len]);
            let c2 = dot(&ps[..len], &ws[..len]);
            ([acc[0] ^ c0, acc[1] ^ c2], pa, ps, ws)
        },
        |(a, pa, ps, ws), (b, _, _, _)| ([a[0] ^ b[0], a[1] ^ b[1]], pa, ps, ws),
    )
    .0
}

/// `a + r (a + b)`, entry by entry.
fn bind_pair<P: Coeffs>(a: &[P], b: &[P], r: BinExt, lift: impl Fn(P) -> BinExt + Sync) -> Vec<BinExt> {
    par::fill_vec(a.len(), BinExt::ZERO, CHUNK, |off, out| {
        for (i, slot) in out.iter_mut().enumerate() {
            let x = lift(a[off + i]);
            *slot = x ^ (r * (x ^ lift(b[off + i])));
        }
    })
}

/// The message of the first fold round on the tables `p`, `w` at the `times_y` scales `scales`:
/// [`block_message`] over the blocks, each block's first `t` read from the whole of `p`.
fn round_message(p: &[BinExt], w: &[BinExt], scales: &[GF2_64]) -> RoundMessage {
    let n = p.len();
    let len = (2 * FOLD_BLOCK).min(n);
    let zero: RoundMessage = ([BinExt::ZERO; 2], [BinExt::ZERO; 2]);
    par::fold_range(
        n / len,
        1,
        || (zero, PairScratch::new(len / 2)),
        |(acc, mut s), blk| {
            let at = blk * len;
            let first_t = times_y_odd_ext(p, at / 2, scales);
            let part = block_message(&p[at..at + len], &w[at..at + len], Some(scales), first_t, &mut s);
            (xor_messages(acc, part), s)
        },
        |(a, s), (b, _)| (xor_messages(a, b), s),
    )
    .0
}

/// Open every claim of `claims[i]` on `tables[i]` together. With `bound`, `t` already depends
/// on every root and claim and nothing of the statement is absorbed.
pub fn open(
    params: &BinPcsParams,
    tables: &[&BinProverState],
    claims: &[&Claims],
    bound: bool,
    t: &mut BinTranscript,
) -> Result<ForestProof, BinPcsError> {
    let k = shape(params, tables.len(), claims)?;
    if tables.iter().any(|s| s.params != *params || s.accel.is_some())
        || t.is_evm()
        || params.encoding != OpeningEncoding::Merged
    {
        return Err(BinPcsError::Shape);
    }
    let mut trace = PhaseTrace::start();
    let roots: Vec<BinDigest> = tables.iter().map(|s| s.commitment.root).collect();
    bind(params, &roots, claims, bound, t);
    let n_words = 1usize << params.word_vars;

    let mut lane_evals = Vec::with_capacity(tables.len());
    for (state, table) in tables.iter().zip(claims) {
        let coeffs = &state.coeffs[..];
        let mut lanes = Vec::with_capacity(table.len());
        for (z, _) in table.iter() {
            let s = lane_evals_by(n_words, 1, |c| coeffs[c].0, &StreamingEq::new_monomial(&z[6..]))[0];
            t.absorb_ext(b"binpcs/lanes", &s);
            lanes.push(s);
        }
        lane_evals.push(lanes);
    }
    let eta = t.challenge_ext();
    let alpha = t.challenge_ext();
    let gamma = t.challenge_ext();
    let pows = powers_alpha(alpha);
    let phi = PhiLut::new(&pows);
    let powers = eta_powers(eta, claims);
    let gammas = gamma_powers(gamma, tables.len());

    let subs = params.subspaces(params.word_vars + 1);
    let total_folds = params.total_folds();
    let scales_at = |step: usize| subs.times_y_scales(step + 1, params.word_vars - step - 1);
    let mut scales = scales_at(0);

    // Each table's weight `gamma^i W_i`, and the claim `sum_i gamma^i sigma_i`.
    let mut claim = BinExt::ZERO;
    let mut weights: Vec<Vec<BinExt>> = Vec::with_capacity(tables.len());
    for (((state, table), (lanes, eps)), &g) in tables.iter().zip(claims).zip(lane_evals.iter().zip(&powers)).zip(&gammas) {
        claim ^= g * table_sigma(lanes, eps, &pows);
        let monos: Vec<(StreamingEq, BinExt)> =
            table.iter().zip(eps).map(|((z, _), &ep)| (StreamingEq::new_monomial(&z[6..]), ep)).collect();
        let mut w = first_round(&state.coeffs, &monos, &phi, &scales, None).0;
        if g != BinExt::ONE {
            par::for_each_chunk_mut(&mut w, CHUNK, |_, chunk| chunk.iter_mut().for_each(|x| *x *= g));
        }
        weights.push(w);
    }
    trace.lap(format_args!("forest: lanes and weights of {} tables", tables.len()));

    // The index rounds: the first on the committed coefficients, the rest on bound tables.
    let mut index_rounds = Vec::with_capacity(k);
    let mut r_index = Vec::with_capacity(k);
    let gf = |x: GF2_64| BinExt::from_gf64(x);
    let mut msg = [BinExt::ZERO; 2];
    for a in 0..tables.len() / 2 {
        let part = pair_terms(&tables[2 * a].coeffs, &tables[2 * a + 1].coeffs, &weights[2 * a], &weights[2 * a + 1], gf);
        msg = [msg[0] ^ part[0], msg[1] ^ part[1]];
    }
    index_rounds.push(msg);
    let r = sumcheck_challenge(t, &mut claim, msg);
    r_index.push(r);
    let id = |x: BinExt| x;
    let mut polys: Vec<Vec<BinExt>> =
        (0..tables.len() / 2).map(|a| bind_pair(&tables[2 * a].coeffs, &tables[2 * a + 1].coeffs, r, gf)).collect();
    weights = (0..weights.len() / 2).map(|a| bind_pair(&weights[2 * a], &weights[2 * a + 1], r, id)).collect();
    while polys.len() > 1 {
        let mut msg = [BinExt::ZERO; 2];
        for a in 0..polys.len() / 2 {
            let part = pair_terms(&polys[2 * a], &polys[2 * a + 1], &weights[2 * a], &weights[2 * a + 1], id);
            msg = [msg[0] ^ part[0], msg[1] ^ part[1]];
        }
        index_rounds.push(msg);
        let r = sumcheck_challenge(t, &mut claim, msg);
        r_index.push(r);
        polys = (0..polys.len() / 2).map(|a| bind_pair(&polys[2 * a], &polys[2 * a + 1], r, id)).collect();
        weights = (0..weights.len() / 2).map(|a| bind_pair(&weights[2 * a], &weights[2 * a + 1], r, id)).collect();
    }
    let e = index_weights(&r_index);
    let mut p_cur = polys.pop().expect("one polynomial");
    let mut w_table = weights.pop().expect("one weight");
    trace.lap(format_args!("forest: {k} index rounds"));

    // The opening of the combined polynomial: [`open_pre_and_post`] from its sum-check on, with
    // the stage-0 code folded table by table.
    let d0 = params.word_vars + params.log_inv_rate;
    let mut msg = round_message(&p_cur, &w_table, &scales);
    let mut sumcheck = Vec::with_capacity(params.word_vars);
    let mut fold_terms = Vec::with_capacity(total_folds);
    let mut inner_roots = Vec::with_capacity(params.fold_schedule.len() - 1);
    let mut inner_trees: Vec<(Vec<BinExt>, BinMerkleTree, usize)> = Vec::with_capacity(params.fold_schedule.len() - 1);
    let mut high = BinExt::ZERO;
    let mut step = 0usize;
    for (stage_idx, &k_fold) in params.fold_schedule.iter().enumerate() {
        let stage_first = step;
        let mut stage_coins = Vec::with_capacity(k_fold);
        for _ in 0..k_fold {
            let m = params.word_vars - step - 1;
            let (c, e_terms) = msg;
            sumcheck.push(c);
            fold_terms.push(e_terms);
            let (alpha, beta) = fold_challenge(t, &mut claim, c, e_terms);
            stage_coins.push((alpha, beta));
            high ^= beta * p_cur[p_cur.len() - 1].mul_gf64(scales[m]);
            let next_scales = (step + 1 < total_folds).then(|| scales_at(step + 1));
            let next = match &next_scales {
                Some(next_scales) => NextRound::Fold(next_scales),
                None if params.final_vars > 0 => NextRound::Tail,
                None => NextRound::End,
            };
            (p_cur, w_table, msg) = fold_round(&p_cur, &w_table, alpha, Some((beta, &scales)), next);
            if let Some(next_scales) = next_scales {
                scales = next_scales;
            }
            step += 1;
        }
        if stage_idx + 1 < params.fold_schedule.len() {
            let code_ext = match inner_trees.last() {
                None => {
                    let mut sum = vec![BinExt::ZERO; (1usize << d0) >> k_fold];
                    for (state, &ei) in tables.iter().zip(&e) {
                        let folded = fold_code(Code::Base(&state.code0), stage_first, &stage_coins, &subs);
                        mul_add_slice(ei, &folded, &mut sum);
                    }
                    sum
                }
                Some((code, _, _)) => fold_code(Code::Ext(code), stage_first, &stage_coins, &subs),
            };
            let next_fold = params.fold_schedule[stage_idx + 1];
            let tree = params.merkle_hash().tree_of_ext_fibers((stage_idx + 1) as u64, &code_ext, 1 << next_fold);
            let root = tree.root();
            t.absorb_digest(b"binpcs/inner_root", &root);
            inner_roots.push(root);
            inner_trees.push((code_ext, tree, next_fold));
        }
        trace.lap(format_args!("forest: stage {stage_idx}"));
    }
    let mut final_coeffs = p_cur.clone();
    final_coeffs.push(high);
    t.absorb_ext(b"binpcs/final", &final_coeffs);
    for i in 0..params.final_vars {
        let (c, _) = msg;
        sumcheck.push(c);
        let r = sumcheck_challenge(t, &mut claim, c);
        let next = if i + 1 < params.final_vars { NextRound::Tail } else { NextRound::End };
        (p_cur, w_table, msg) = fold_round(&p_cur, &w_table, r, None, next);
    }
    debug_assert!(claim == p_cur[0] * w_table[0], "the sum-check ends at the folded polynomial and weight");
    drop((p_cur, w_table));

    let pow_nonce = if params.pow_bits > 0 { t.find_pow_nonce(b"binpcs/pow", params.pow_bits, None) } else { 0 };
    t.absorb_word(b"binpcs/pow", pow_nonce);
    let word = t.draw_word();
    if params.pow_bits > 0 && (word & ((1u64 << params.pow_bits) - 1)) != 0 {
        return Err(BinPcsError::Pow);
    }

    let mut queries = draw_queries(params.queries, d0 - params.fold_schedule[0], t);
    queries.sort_unstable();
    queries.dedup();
    let f0 = 1usize << params.fold_schedule[0];
    let stage0 = tables
        .iter()
        .map(|state| {
            let mut base_fibers = Vec::with_capacity(queries.len() * f0);
            for &q in &queries {
                base_fibers.extend_from_slice(&state.code0[q * f0..(q + 1) * f0]);
            }
            TreeOpening {
                base_fibers,
                ext_fibers: Vec::new(),
                siblings: state.tree0.as_ref().expect("CPU tree0 present").open(&queries),
            }
        })
        .collect();
    let mut openings = vec![TreeOpening { base_fibers: Vec::new(), ext_fibers: Vec::new(), siblings: Vec::new() }];
    let mut stage_queries = queries;
    for (fibers_code, tree, k_fold) in &inner_trees {
        let mut next_q: Vec<usize> = stage_queries.iter().map(|&q| q >> *k_fold).collect();
        next_q.dedup();
        let width = 1usize << *k_fold;
        let mut ext_fibers = Vec::with_capacity(next_q.len() * width - stage_queries.len());
        for_each_inner_symbol(&next_q, *k_fold, &stage_queries, |idx, off, elided| {
            if elided.is_none() {
                ext_fibers.push(fibers_code[next_q[idx] * width + off]);
            }
        });
        openings.push(TreeOpening { base_fibers: Vec::new(), ext_fibers, siblings: tree.open(&next_q) });
        stage_queries = next_q;
    }
    trace.lap(format_args!("forest: grinding and queries"));

    Ok(ForestProof {
        lane_evals,
        index_rounds,
        stage0,
        rest: BinPcsProof {
            lane_evals: Vec::new(),
            sumcheck,
            fold_terms,
            inner_roots,
            final_coeffs,
            openings,
            pow_nonce,
            canopies: Vec::new(),
        },
    })
}

/// Verify `proof` for the claims `claims[i]` on the table committed at `roots[i]`.
pub fn verify(
    params: &BinPcsParams,
    roots: &[BinCommitment],
    claims: &[&Claims],
    proof: &ForestProof,
    bound: bool,
    t: &mut BinTranscript,
) -> Result<(), BinPcsError> {
    if *params != params.canonical()? || params.encoding != OpeningEncoding::Merged {
        return Err(BinPcsError::Shape);
    }
    let k = shape(params, roots.len(), claims)?;
    let total_folds = params.word_vars - params.final_vars;
    let n_stages = params.fold_schedule.len();
    let rest = &proof.rest;
    if proof.lane_evals.len() != roots.len()
        || proof.lane_evals.iter().zip(claims).any(|(l, c)| l.len() != c.len())
        || proof.index_rounds.len() != k
        || proof.stage0.len() != roots.len()
        || !rest.lane_evals.is_empty()
        || !rest.canopies.is_empty()
        || rest.sumcheck.len() != params.word_vars
        || rest.inner_roots.len() != n_stages - 1
        || rest.fold_terms.len() != total_folds
        || rest.final_coeffs.len() != (1 << params.final_vars) + 1
        || rest.openings.len() != n_stages
        || !(rest.openings[0].base_fibers.is_empty() && rest.openings[0].ext_fibers.is_empty() && rest.openings[0].siblings.is_empty())
    {
        return Err(BinPcsError::Shape);
    }
    let digests: Vec<BinDigest> = roots.iter().map(|c| c.root).collect();
    bind(params, &digests, claims, bound, t);

    for (lanes, table) in proof.lane_evals.iter().zip(claims) {
        for (s, (z, expected)) in lanes.iter().zip(table.iter()) {
            t.absorb_ext(b"binpcs/lanes", s);
            let eq_lo = eq_table(&z[..6]);
            let got = s.iter().zip(&eq_lo).fold(BinExt::ZERO, |acc, (&su, &eu)| acc ^ (su * eu));
            if got != *expected {
                return Err(BinPcsError::RingSwitch);
            }
        }
    }
    let eta = t.challenge_ext();
    let alpha = t.challenge_ext();
    let gamma = t.challenge_ext();
    let pows = powers_alpha(alpha);
    let powers = eta_powers(eta, claims);
    let mut claim = BinExt::ZERO;
    for ((lanes, eps), g) in proof.lane_evals.iter().zip(&powers).zip(gamma_powers(gamma, roots.len())) {
        claim ^= g * table_sigma(lanes, eps, &pows);
    }
    let r_index: Vec<BinExt> = proof.index_rounds.iter().map(|msg| sumcheck_challenge(t, &mut claim, *msg)).collect();
    let e = index_weights(&r_index);

    let mut r_prime = Vec::with_capacity(params.word_vars);
    let mut fold_challenges = Vec::with_capacity(total_folds);
    let mut rounds = rest.sumcheck.iter();
    let mut terms = rest.fold_terms.iter();
    for (stage_idx, &k_fold) in params.fold_schedule.iter().enumerate() {
        for _ in 0..k_fold {
            let (alpha, beta) = fold_challenge(t, &mut claim, *rounds.next().expect("word_vars rounds"), *terms.next().expect("total_folds terms"));
            r_prime.push(alpha);
            fold_challenges.push((alpha, beta));
        }
        if stage_idx + 1 < n_stages {
            t.absorb_digest(b"binpcs/inner_root", &rest.inner_roots[stage_idx]);
        }
    }
    t.absorb_ext(b"binpcs/final", &rest.final_coeffs);
    for msg in rounds {
        r_prime.push(sumcheck_challenge(t, &mut claim, *msg));
    }
    let low = 1usize << params.final_vars;
    let mut final_hyp = rest.final_coeffs[..low].to_vec();
    hypercube_monomial_transform(&mut final_hyp);
    let final_mle = crate::poly::mle_eval(&final_hyp, &r_prime[total_folds..]);
    // `W*~(r') = sum_i e_i gamma^i W_i~(r')`: `e_i` and `gamma^i` multiply outside `phi_alpha`,
    // so each table's weight is evaluated on its own.
    let frob = RingFrobCoeffs::new(&pows);
    let w_eval = table_weights(&frob, &r_prime, claims, eta, gamma).iter().zip(&e).fold(BinExt::ZERO, |acc, (&w, &ei)| acc ^ (ei * w));
    if claim != final_mle * w_eval {
        return Err(BinPcsError::Sumcheck);
    }

    if params.pow_bits == 0 && rest.pow_nonce != 0 {
        return Err(BinPcsError::Shape);
    }
    t.absorb_word(b"binpcs/pow", rest.pow_nonce);
    let word = t.draw_word();
    if params.pow_bits > 0 && (word & ((1u64 << params.pow_bits) - 1)) != 0 {
        return Err(BinPcsError::Pow);
    }

    let d0 = params.word_vars + params.log_inv_rate;
    let subs = params.subspaces(params.word_vars + 1);
    let f0 = params.fold_schedule[0];
    let mut queries = draw_queries(params.queries, d0 - f0, t);
    queries.sort_unstable();
    queries.dedup();

    // Stage 0: every table's fibers against its own root, then their combination.
    for (op, root) in proof.stage0.iter().zip(roots) {
        if !op.ext_fibers.is_empty() || op.base_fibers.len() != queries.len() << f0 {
            return Err(BinPcsError::Shape);
        }
        MerkleOpeningCheck {
            params,
            tree_id: 0,
            height: d0 - f0,
            positions: &queries,
            width: 1 << f0,
            siblings: &op.siblings,
            root: root.root,
        }
        .verify_gf64(&op.base_fibers)?;
    }
    let fibers = combined_fibers(params, proof, &e, queries, &fold_challenges, &subs)?;
    let mut d_cur = d0 - f0;
    for (stage_idx, stage) in fibers.stages.iter().enumerate().skip(1) {
        let k_fold = params.fold_schedule[stage_idx];
        MerkleOpeningCheck {
            params,
            tree_id: stage_idx as u64,
            height: d_cur - k_fold,
            positions: &stage.queries,
            width: 1 << k_fold,
            siblings: &rest.openings[stage_idx].siblings,
            root: rest.inner_roots[stage_idx - 1],
        }
        .verify_ext(&stage.fibers)?;
        d_cur -= k_fold;
    }
    let mut evaluate = final_evaluator(params, &rest.final_coeffs, &subs, fibers.last_folds.len(), &mut final_hyp);
    for &(pos, folded) in &fibers.last_folds {
        if evaluate(pos) != folded {
            return Err(BinPcsError::FinalPoly);
        }
    }
    Ok(())
}

/// The fibers of the combined word at the stage-0 fiber indices `queries` (sorted, distinct): every
/// table's stage-0 fibers combined by the index weights `e` ([`index_weights`] of the index
/// challenges), and the later stages' fibers with the symbols folded from the stage before put
/// back ([`OpenedFibers::rebuild`]). It checks only lengths: [`verify`] and a circuit of the
/// verifier check each table's fibers against its root, and the later stages against theirs.
pub fn combined_fibers(
    params: &BinPcsParams,
    proof: &ForestProof,
    e: &[BinExt],
    queries: Vec<usize>,
    fold_challenges: &[(BinExt, BinExt)],
    subs: &Subspaces,
) -> Result<OpenedFibers, BinPcsError> {
    let len = queries.len() << params.fold_schedule[0];
    if e.len() != proof.stage0.len() || proof.rest.openings.is_empty() {
        return Err(BinPcsError::Shape);
    }
    let mut combined = vec![BinExt::ZERO; len];
    for (op, &ei) in proof.stage0.iter().zip(e) {
        if !op.ext_fibers.is_empty() || op.base_fibers.len() != len {
            return Err(BinPcsError::Shape);
        }
        mul_gf64_add_slice(ei, &op.base_fibers, &mut combined);
    }
    OpenedFibers::rebuild_from(params, &combined, &proof.rest.openings[1..], queries, fold_challenges, subs)
}

/// Hash calls of a verifier that hashes every opened leaf and every node of every path
/// separately, as a circuit of fixed shape does: per query and stage, the leaf's blocks of
/// `block_bytes` and one call per level. `(stage 0 of one table, all later stages)`.
pub fn unshared_hash_calls(params: &BinPcsParams, block_bytes: usize) -> (usize, usize) {
    let mut d = params.word_vars + params.log_inv_rate;
    let mut per_stage = Vec::with_capacity(params.fold_schedule.len());
    for (i, &k) in params.fold_schedule.iter().enumerate() {
        let leaf_bytes = (if i == 0 { 8 } else { BIN_EXT_BYTES }) << k;
        d -= k;
        per_stage.push(params.queries * (leaf_bytes.div_ceil(block_bytes) + d));
    }
    (per_stage[0], per_stage[1..].iter().sum())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::poly::mle_eval_bits;
    use dsig_field::rng::SplitMix64;

    fn rand_ext(rng: &mut SplitMix64) -> BinExt {
        BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
    }

    struct Table {
        commitment: BinCommitment,
        state: BinProverState,
        claims: Vec<(Vec<BinExt>, BinExt)>,
    }

    fn table(params: &BinPcsParams, rng: &mut SplitMix64, n_claims: usize) -> Table {
        let words: Vec<u64> = (0..1usize << params.word_vars).map(|_| rng.next_u64()).collect();
        let (commitment, state) = commit(params, &words);
        let claims = (0..n_claims)
            .map(|_| {
                let z: Vec<BinExt> = (0..params.bit_vars).map(|_| rand_ext(rng)).collect();
                let v = mle_eval_bits(&words, &z);
                (z, v)
            })
            .collect();
        Table { commitment, state, claims }
    }

    fn run(params: &BinPcsParams, tables: &[Table]) -> (ForestProof, Vec<BinCommitment>) {
        let states: Vec<&BinProverState> = tables.iter().map(|t| &t.state).collect();
        let claims: Vec<&Claims> = tables.iter().map(|t| &t.claims[..]).collect();
        let proof = open(params, &states, &claims, false, &mut BinTranscript::new(b"forest-test")).unwrap();
        (proof, tables.iter().map(|t| t.commitment.clone()).collect())
    }

    fn check(params: &BinPcsParams, roots: &[BinCommitment], claims: &[Vec<(Vec<BinExt>, BinExt)>], proof: &ForestProof) -> Result<(), BinPcsError> {
        let claims: Vec<&Claims> = claims.iter().map(|c| &c[..]).collect();
        verify(params, roots, &claims, proof, false, &mut BinTranscript::new(b"forest-test"))
    }

    /// Two and four tables with one to three claims each open together, the proof survives its
    /// wire form, and a receiver that is given another claim value, lanes and a value moved
    /// together, the roots in another order, another stage-0 symbol in one table, another
    /// index-round message or another table's siblings does not accept.
    #[test]
    fn tables_open_together_and_each_part_is_checked() {
        let mut rng = SplitMix64::new(0xF0_4E57);
        for (params, counts) in [
            (BinPcsParams::new_with_schedule(19, 2, vec![4, 2], 7, BinTarget::Classical128, 0).unwrap(), vec![1usize, 2]),
            (BinPcsParams::new_with_schedule(16, 3, vec![2, 2], 6, BinTarget::Classical128, 8).unwrap(), vec![2, 1, 3, 1]),
            (BinPcsParams::new_with_schedule(16, 1, vec![4], 6, BinTarget::Classical128, 0).unwrap(), vec![1, 1]),
        ] {
            let tables: Vec<Table> = counts.iter().map(|&c| table(&params, &mut rng, c)).collect();
            let claims: Vec<Vec<(Vec<BinExt>, BinExt)>> = tables.iter().map(|t| t.claims.clone()).collect();
            let (proof, roots) = run(&params, &tables);
            assert_eq!(check(&params, &roots, &claims, &proof), Ok(()));
            assert_eq!(ForestProof::from_bytes(&proof.to_bytes()).as_ref(), Some(&proof));

            let mut other = claims.clone();
            other[1][0].1 ^= BinExt::ONE;
            assert_eq!(check(&params, &roots, &other, &proof), Err(BinPcsError::RingSwitch));

            // A claim's lanes and value moved together pass the lane check; the sum-check, which
            // ties the lanes to the committed polynomial, refuses them.
            let mut lanes = proof.clone();
            let mut moved = claims.clone();
            lanes.lane_evals[1][0][0] ^= BinExt::ONE;
            let shift = eq_table(&moved[1][0].0[..6])[0];
            moved[1][0].1 ^= shift;
            assert_eq!(check(&params, &roots, &moved, &lanes), Err(BinPcsError::Sumcheck));

            let mut swapped = roots.clone();
            swapped.swap(0, 1);
            assert!(check(&params, &swapped, &claims, &proof).is_err());

            let mut fiber = proof.clone();
            fiber.stage0[1].base_fibers[3] = GF2_64(fiber.stage0[1].base_fibers[3].0 ^ 1);
            assert!(check(&params, &roots, &claims, &fiber).is_err());

            let mut round = proof.clone();
            round.index_rounds[0][1] ^= BinExt::ONE;
            assert!(check(&params, &roots, &claims, &round).is_err());

            let mut siblings = proof.clone();
            siblings.stage0.swap(0, 1);
            assert!(check(&params, &roots, &claims, &siblings).is_err());
        }
    }

    /// A table whose lane evaluations are those of another table's polynomial at the same point
    /// (so the lane check passes for that polynomial's value) is not accepted: the claim is on
    /// the polynomial under the table's own root.
    #[test]
    fn a_claim_is_on_the_table_under_its_own_root() {
        let mut rng = SplitMix64::new(0x0BAD_C1A1);
        let params = BinPcsParams::new_with_schedule(19, 2, vec![4, 2], 7, BinTarget::Classical128, 0).unwrap();
        let a = table(&params, &mut rng, 1);
        let mut b = table(&params, &mut rng, 1);
        // Claim on `b` the value `a` has at `b`'s point, and prove with `a`'s polynomial twice.
        let z = b.claims[0].0.clone();
        let a_at_z = {
            let s = lane_evals_by(1 << params.word_vars, 1, |c| a.state.coeffs[c].0, &StreamingEq::new_monomial(&z[6..]))[0];
            let eq_lo = eq_table(&z[..6]);
            s.iter().zip(&eq_lo).fold(BinExt::ZERO, |acc, (&su, &eu)| acc ^ (su * eu))
        };
        b.claims[0].1 = a_at_z;
        let states = [&a.state, &a.state];
        let claims: Vec<&Claims> = vec![&a.claims[..], &b.claims[..]];
        let proof = open(&params, &states, &claims, true, &mut BinTranscript::new(b"forest-test")).unwrap();
        let roots = [a.commitment.clone(), b.commitment.clone()];
        assert!(verify(&params, &roots, &claims, &proof, true, &mut BinTranscript::new(b"forest-test")).is_err());
        let same = [a.commitment.clone(), a.commitment.clone()];
        assert_eq!(verify(&params, &same, &claims, &proof, true, &mut BinTranscript::new(b"forest-test")), Ok(()));
    }

    /// The tables are batched outside the ring switch: with two tables of one claim each, the
    /// weight the verifier evaluates for table 1 is that table's own single-opening weight
    /// (its one claim at power `1`) times `gamma`, and table 0's is its own unscaled.
    #[test]
    fn a_table_keeps_the_weight_of_its_own_opening() {
        let mut rng = SplitMix64::new(0x6A_33A);
        let point = |rng: &mut SplitMix64| -> Vec<BinExt> { (0..19).map(|_| rand_ext(rng)).collect() };
        let a = vec![(point(&mut rng), rand_ext(&mut rng))];
        let b = vec![(point(&mut rng), rand_ext(&mut rng))];
        let claims: Vec<&Claims> = vec![&a[..], &b[..]];
        let (eta, gamma) = (rand_ext(&mut rng), rand_ext(&mut rng));
        let frob = RingFrobCoeffs::new(&powers_alpha(rand_ext(&mut rng)));
        let r_prime: Vec<BinExt> = (0..13).map(|_| rand_ext(&mut rng)).collect();
        let own = |c: &[(Vec<BinExt>, BinExt)]| frob.eval_sum(&r_prime, [(&c[0].0[6..], BinExt::ONE)]);
        assert_eq!(table_weights(&frob, &r_prime, &claims, eta, gamma), vec![own(&a[..]), gamma * own(&b[..])]);
    }

    /// The counts a fixed-shape verifier pays at the parameters of the 27-variable recursion key:
    /// 87 queries, 2,001 calls for one table's stage 0 and 3,045 for the later stages, 5,046 for
    /// one whole opening.
    #[test]
    fn hash_calls_at_the_compact_recursion_shape() {
        let p = BinPcsParams::new_with_schedule(27, 4, vec![6, 3, 3], 9, BinTarget::Classical128, 22).unwrap();
        assert_eq!(p.queries, 87);
        assert_eq!(unshared_hash_calls(&p, 128), (2001, 3045));
    }
}
