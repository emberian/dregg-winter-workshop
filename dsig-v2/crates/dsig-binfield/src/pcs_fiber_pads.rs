//! The fiber-pad experiment of `dsig-v2/notes/hiding.md`, section 5: what uniform words in the
//! committed table hide of an opening of the transparent [`BinPcs`](super), and what they do not.
//!
//! An opening shows, of the table, four things that are all `GF(2^64)`-linear in its words once the
//! verifier's coins are fixed: the 64 lane evaluations (as the 320 words `c_k` the verifier packs
//! them into), the four elements of each fold round of the first stage, the polynomial after the
//! first stage (every later message is a function of it) and the opened stage-0 fibers. "Hidden"
//! is a statement of linear algebra: every change of the data is matched by a change of the
//! uniform words that leaves all of it unchanged. The tests below decide that by elimination over
//! `GF(2^64)`, on the opening's own prover functions with the coins injected
//! ([`algebra`], checked against a real proof in `the_model_is_the_opening`).
//!
//! The table is `2^f0` rows of the first fold stage: row `u` is the words `u + 2^f0 y`. Row `u`'s
//! part of the fiber at index `o` is its multilinear extension at `(What_f0(o), ..)`.

use super::*;
use dsig_field::rng::SplitMix64;

#[derive(Clone, Copy)]
struct Shape {
    /// Word variables.
    k: usize,
    log_inv_rate: usize,
    /// The first stage's fold.
    f0: usize,
    /// `log2` of a pad block's entries in each row.
    s: usize,
}

/// Where a row's uniform entries sit.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Pads {
    /// One block at the low end of the row.
    LowEnd,
    /// One block at the low end of each level `[2^t, 2^(t + 1))` of the row.
    PerLevel,
}

/// Where the code is evaluated.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Domain {
    /// `U^(0) = span(1, X, .., X^(d0 - 1))`, the transparent opening's.
    Subspace,
    /// `X^d0 + U^(0)`: no point in the message subspace.
    Coset,
}

impl Shape {
    fn d0(&self) -> usize {
        self.k + self.log_inv_rate
    }
    fn rows(&self) -> usize {
        1 << self.f0
    }
    fn row_len(&self) -> usize {
        1 << (self.k - self.f0)
    }
    fn word(&self, u: usize, y: usize) -> usize {
        u | (y << self.f0)
    }
    /// Fiber indices of stage 0.
    fn columns(&self) -> usize {
        1 << (self.d0() - self.f0)
    }
    /// The fibers inside the first `2^k` points of the domain are the first `row_len` of them.
    fn message_columns(&self) -> usize {
        self.row_len()
    }
    fn pad_entries(&self, pads: Pads) -> Vec<usize> {
        let mut out: Vec<usize> = (0..1 << self.s).collect();
        if pads == Pads::PerLevel {
            for t in self.s..self.k - self.f0 {
                out.extend((1 << t)..(1 << t) + (1 << self.s));
            }
        }
        out
    }
    /// The words of the pad entries of the rows `rows`.
    fn pad_words(&self, pads: Pads, rows: impl Iterator<Item = usize> + Clone) -> Vec<usize> {
        self.pad_entries(pads).into_iter().flat_map(|y| rows.clone().map(move |u| (u, y))).map(|(u, y)| self.word(u, y)).collect()
    }
    /// Every word of the rows `rows`.
    fn row_words(&self, rows: impl Iterator<Item = usize>) -> Vec<usize> {
        rows.flat_map(|u| (0..self.row_len()).map(move |y| (u, y))).map(|(u, y)| self.word(u, y)).collect()
    }
    fn subspaces(&self) -> Subspaces {
        Subspaces::new(self.d0(), self.k + 1)
    }
    fn point(&self, domain: Domain, idx: usize) -> GF2_64 {
        GF2_64(idx as u64 | self.offset(domain))
    }
    /// The opening's parameter for the domain ([`BinPcsParams::on_coset`]).
    fn offset(&self, domain: Domain) -> u64 {
        if domain == Domain::Coset { 1 << self.d0() } else { 0 }
    }
    /// One stage of fold `f0`, then the final polynomial.
    fn params(&self, domain: Domain) -> BinPcsParams {
        BinPcsParams::new_with_schedule(self.k + 6, self.log_inv_rate, vec![self.f0], self.k - self.f0, BinTarget::Classical128, 0)
            .unwrap()
            .on_coset(self.offset(domain))
            .unwrap()
    }
}

/// The verifier's coins of one claim's opening, up to the end of the first stage.
struct Coins {
    z: Vec<BinExt>,
    ring_alpha: BinExt,
    folds: Vec<(BinExt, BinExt)>,
}

fn rand_ext(rng: &mut SplitMix64) -> BinExt {
    BinExt([(); 5].map(|_| GF2_64(rng.next_u64())))
}

impl Coins {
    fn random(sh: &Shape, rng: &mut SplitMix64) -> Self {
        Self {
            z: (0..sh.k + 6).map(|_| rand_ext(rng)).collect(),
            ring_alpha: rand_ext(rng),
            folds: (0..sh.f0).map(|_| (rand_ext(rng), rand_ext(rng))).collect(),
        }
    }
}

/// What the prover sends up to the end of the first stage, at the coins `coins`: the lane
/// evaluations, `(c0, c2, e0, e1)` of each fold round, and the polynomial after the stage (its low
/// coefficients, then the high one), by [`uniform::first_stage`].
fn algebra(sh: &Shape, subs: &Subspaces, coins: &Coins, table: &[u64]) -> ([BinExt; 64], Vec<[BinExt; 4]>, Vec<BinExt>) {
    let mut coeffs: Vec<GF2_64> = table.iter().map(|&w| GF2_64(w)).collect();
    mobius_gf64(&mut coeffs);
    let z_hi = &coins.z[6..];
    let lanes = lane_evals_by(1 << sh.k, 1, |c| coeffs[c].0, &StreamingEq::new_monomial(z_hi))[0];
    let phi = PhiLut::new(&powers_alpha(coins.ring_alpha));
    let monos = vec![(StreamingEq::new_monomial(z_hi), BinExt::ONE)];
    let (rounds, stage_one) = uniform::first_stage(&coeffs, &monos, &phi, None, &coins.folds, subs);
    (lanes, rounds, stage_one)
}

/// The weight of each table word in the code symbol at the field element `x`: the symbol is the
/// table's multilinear extension at `(What_0(x), .., What_(k - 1)(x))`.
fn symbol_weights(subs: &Subspaces, x: GF2_64, k: usize) -> Vec<GF2_64> {
    let mut out = vec![GF2_64::ONE];
    let mut y = x;
    for s in 0..k {
        let mut next = Vec::with_capacity(out.len() * 2);
        next.extend(out.iter().map(|&o| o * (GF2_64::ONE ^ y)));
        next.extend(out.iter().map(|&o| o * y));
        out = next;
        y = (y.square() ^ y) * subs.leading[s + 1].inverse();
    }
    out
}

/// One weight vector per symbol of the fibers at `columns`.
fn fiber_weights(sh: &Shape, subs: &Subspaces, domain: Domain, columns: &[usize]) -> Vec<Vec<GF2_64>> {
    columns
        .iter()
        .flat_map(|&o| (0..sh.rows()).map(move |j| (o << sh.f0) | j))
        .map(|idx| symbol_weights(subs, sh.point(domain, idx), sh.k))
        .collect()
}

/// Which parts of the opening a test looks at, besides the opened fibers.
#[derive(Clone, Copy)]
struct Parts {
    stage_one: bool,
    rounds: bool,
    lanes: bool,
}

const FIBERS: Parts = Parts { stage_one: false, rounds: false, lanes: false };
const STAGE_ONE: Parts = Parts { stage_one: true, rounds: false, lanes: false };
const EVERYTHING: Parts = Parts { stage_one: true, rounds: true, lanes: true };

/// The chosen parts of the opening of `table` as `GF(2^64)` coordinates: linear in the table.
fn view(sh: &Shape, subs: &Subspaces, coins: &Coins, fibers: &[Vec<GF2_64>], parts: Parts, table: &[u64]) -> Vec<GF2_64> {
    let mut out = Vec::new();
    if parts.stage_one || parts.rounds || parts.lanes {
        let (lanes, rounds, stage_one) = algebra(sh, subs, coins, table);
        if parts.stage_one {
            out.extend(stage_one.iter().flat_map(|e| e.0));
        }
        if parts.rounds {
            out.extend(rounds.iter().flatten().flat_map(|e| e.0));
        }
        if parts.lanes {
            // The words `c_k = sum_u bit_k(s_u) X^u = sum_y bit_k(eq(z_hi, y)) P(y)` of the verifier.
            out.extend((0..320).map(|k| GF2_64((0..64).fold(0u64, |ck, u| ck | (lanes[u].bit(k) << u)))));
        }
    }
    let nonzero: Vec<(usize, GF2_64)> = table.iter().enumerate().filter(|(_, w)| **w != 0).map(|(p, &w)| (p, GF2_64(w))).collect();
    out.extend(fibers.iter().map(|wt| nonzero.iter().fold(GF2_64::ZERO, |acc, &(p, w)| acc ^ (wt[p] * w))));
    out
}

use uniform::eliminate;

fn rank(cols: &[Vec<GF2_64>]) -> usize {
    let m = cols.first().map_or(0, Vec::len);
    let mut rows: Vec<Vec<GF2_64>> = (0..m).map(|i| cols.iter().map(|c| c[i]).collect()).collect();
    eliminate(&mut rows, cols.len()).len()
}

/// Some `x` with `sum_j x_j cols[j] = b`, or `None` when there is none.
fn solve(cols: &[Vec<GF2_64>], b: &[GF2_64]) -> Option<Vec<GF2_64>> {
    let n = cols.len();
    let mut rows: Vec<Vec<GF2_64>> = (0..b.len()).map(|i| cols.iter().map(|c| c[i]).chain([b[i]]).collect()).collect();
    let pivots = eliminate(&mut rows, n);
    if rows[pivots.len()..].iter().any(|row| row[n] != GF2_64::ZERO) {
        return None;
    }
    let mut x = vec![GF2_64::ZERO; n];
    for (i, &c) in pivots.iter().enumerate().rev() {
        x[c] = (c + 1..n).filter(|&j| x[j] != GF2_64::ZERO).fold(rows[i][n], |v, j| v ^ (rows[i][j] * x[j]));
    }
    Some(x)
}

/// The view's columns for one unit of each word of `words`.
fn columns_of(sh: &Shape, subs: &Subspaces, coins: &Coins, fibers: &[Vec<GF2_64>], parts: Parts, words: &[usize]) -> Vec<Vec<GF2_64>> {
    words
        .iter()
        .map(|&p| {
            let mut unit = vec![0u64; 1 << sh.k];
            unit[p] = 1;
            view(sh, subs, coins, fibers, parts, &unit)
        })
        .collect()
}

fn random_on(sh: &Shape, words: &[usize], rng: &mut SplitMix64) -> Vec<u64> {
    let mut table = vec![0u64; 1 << sh.k];
    words.iter().for_each(|&p| table[p] = rng.next_u64());
    table
}

fn complement(sh: &Shape, words: &[usize]) -> Vec<usize> {
    let mut taken = vec![false; 1 << sh.k];
    words.iter().for_each(|&p| taken[p] = true);
    (0..1 << sh.k).filter(|&p| !taken[p]).collect()
}

/// The model is the opening: at the coins of a real proof that verifies, [`algebra`] gives the
/// proof's lane evaluations, first-stage rounds and (the schedule having one stage) final
/// polynomial, and [`symbol_weights`] gives the opened fibers, on the subspace and on the coset
/// (the opening's `domain_offset`).
#[test]
fn the_model_is_the_opening() {
    model_is_the_opening(Domain::Subspace);
    model_is_the_opening(Domain::Coset);
}

fn model_is_the_opening(domain: Domain) {
    let sh = Shape { k: 10, log_inv_rate: 2, f0: 4, s: 3 };
    let params = sh.params(domain);
    let mut rng = SplitMix64::new(0x51be);
    let table: Vec<u64> = (0..1 << sh.k).map(|_| rng.next_u64()).collect();
    let z: Vec<BinExt> = (0..sh.k + 6).map(|_| rand_ext(&mut rng)).collect();
    let claims = vec![(z.clone(), crate::poly::mle_eval_bits(&table, &z))];
    let (commitment, state) = commit(&params, &table);
    let proof = open(&params, &state, &claims, &mut BinTranscript::new(b"fiber-pads")).unwrap();
    verify(&params, &commitment, &claims, &proof, &mut BinTranscript::new(b"fiber-pads")).unwrap();

    // The verifier's coins and query positions, by its own transcript steps.
    let mut t = BinTranscript::new(b"fiber-pads");
    bind_pcs_statement(&params, &commitment, &claims, None, &mut t).unwrap();
    t.absorb_ext(b"binpcs/lanes", &proof.lane_evals[0]);
    let _eta = t.challenge_ext();
    let ring_alpha = t.challenge_ext();
    let mut claim = BinExt::ZERO;
    let folds: Vec<(BinExt, BinExt)> = (0..sh.f0).map(|i| fold_challenge(&mut t, &mut claim, proof.sumcheck[i], proof.fold_terms[i])).collect();
    t.absorb_ext(b"binpcs/final", &proof.final_coeffs);
    proof.sumcheck[sh.f0..].iter().for_each(|msg| {
        sumcheck_challenge(&mut t, &mut claim, *msg);
    });
    assert_eq!(params.pow_bits, 0);
    let mut queries: Vec<usize> = (0..params.queries).map(|_| t.challenge_index(sh.d0() - sh.f0)).collect();
    queries.sort_unstable();
    queries.dedup();

    let subs = sh.subspaces();
    let coins = Coins { z, ring_alpha, folds };
    let (lanes, rounds, stage_one) = algebra(&sh, &subs, &coins, &table);
    assert_eq!(lanes, proof.lane_evals[0]);
    for (i, r) in rounds.iter().enumerate() {
        assert_eq!([r[0], r[1]], proof.sumcheck[i]);
        assert_eq!([r[2], r[3]], proof.fold_terms[i]);
    }
    assert_eq!(stage_one, proof.final_coeffs);
    let symbols = view(&sh, &subs, &coins, &fiber_weights(&sh, &subs, domain, &queries), FIBERS, &table);
    assert_eq!(symbols, proof.openings[0].base_fibers);
    assert!(queries.iter().any(|&q| q < sh.message_columns()), "this proof opens inside the first 2^k points");
}

/// The encoder on a coset: every symbol of the committed code is the table's multilinear
/// extension at the normalized coordinates of the point `offset + idx` ([`symbol_weights`], which
/// knows the polynomials `What_s` and no domain), and the domain's coordinates are those of the
/// upper half of the subspace one dimension larger.
#[test]
fn the_coset_code_is_the_table_at_the_shifted_points() {
    let sh = Shape { k: 9, log_inv_rate: 2, f0: 3, s: 2 };
    let mut rng = SplitMix64::new(0xc05e7);
    let table: Vec<u64> = (0..1 << sh.k).map(|_| rng.next_u64()).collect();
    let subs = sh.subspaces();
    for domain in [Domain::Subspace, Domain::Coset] {
        let (_, state) = commit(&sh.params(domain), &table);
        for idx in 0..1usize << sh.d0() {
            let wt = symbol_weights(&subs, sh.point(domain, idx), sh.k);
            let want = wt.iter().zip(&table).fold(GF2_64::ZERO, |acc, (&w, &t)| acc ^ (w * GF2_64(t)));
            assert_eq!(state.code0[idx], want, "{domain:?} symbol {idx}");
        }
    }
    let (d0, steps) = (sh.d0(), sh.k + 1);
    let coset = Subspaces::on_coset(d0, steps, GF2_64(1 << d0));
    let larger = Subspaces::new(d0 + 1, steps);
    for step in 0..steps {
        for idx in 0..1usize << (d0 - step) {
            assert_eq!(coset.point(step, idx), larger.point(step, idx | (1 << (d0 - step))), "step {step} index {idx}");
        }
    }
    // No coordinate of a coset point is 0 or 1 at a step below `d0`: the factor `1 + What_t` a
    // low-end pad block is read through never vanishes.
    let all_steps = Subspaces::on_coset(d0, d0, GF2_64(1 << d0));
    for step in 0..d0 {
        for idx in 0..1usize << (d0 - step) {
            assert!(all_steps.point(step, idx).0 > 1, "step {step} index {idx}");
        }
    }
    // An offset inside the subspace is refused: it would permute the same domain.
    assert_eq!(sh.params(Domain::Subspace).on_coset(1 << (d0 - 1)), Err(BinPcsError::Size));
    assert_ne!(sh.params(Domain::Coset).descriptor(), sh.params(Domain::Subspace).descriptor());
    assert_eq!(sh.params(Domain::Coset).canonical().unwrap(), sh.params(Domain::Coset));
}

/// A claim on the committed words ([`WordClaim`]) beside two evaluation claims, on both domains:
/// the opening verifies; a changed value, weight or index, a missing or an added word claim and
/// the other domain's parameters are each refused; and a prover whose committed table does not
/// satisfy the word claim (it runs the sum-check on a table that does, and opens the committed
/// one) is refused by the query phase.
#[test]
fn a_word_claim_is_proved_in_the_one_sumcheck_and_refused_when_false() {
    let sh = Shape { k: 10, log_inv_rate: 2, f0: 4, s: 3 };
    let mut rng = SplitMix64::new(0x30bd);
    let table: Vec<u64> = (0..1 << sh.k).map(|_| rng.next_u64()).collect();
    let eval_claims = |table: &[u64], rng: &mut SplitMix64| -> Vec<(Vec<BinExt>, BinExt)> {
        (0..2)
            .map(|_| {
                let z: Vec<BinExt> = (0..sh.k + 6).map(|_| rand_ext(rng)).collect();
                let v = crate::poly::mle_eval_bits(table, &z);
                (z, v)
            })
            .collect()
    };
    let value_of = |table: &[u64], terms: &[(usize, BinExt)]| terms.iter().fold(BinExt::ZERO, |acc, &(i, w)| acc ^ w.mul_gf64(GF2_64(table[i])));
    // Indices in three aligned places of the table, one of them twice.
    let mut terms: Vec<(usize, BinExt)> = [0usize, 1, 5, 64, 67, 64 + 256, 5].iter().map(|&i| (i, rand_ext(&mut rng))).collect();
    terms.push((1 << (sh.k - 1), rand_ext(&mut rng)));
    let words = WordClaim { value: value_of(&table, &terms), terms };
    // The verifier's evaluation of the weights is their multilinear extension.
    let r: Vec<BinExt> = (0..sh.k).map(|_| rand_ext(&mut rng)).collect();
    let eq = crate::poly::eq_table(&r);
    assert_eq!(words.mle(&r), words.terms.iter().fold(BinExt::ZERO, |acc, &(i, w)| acc ^ (w * eq[i])));

    for domain in [Domain::Subspace, Domain::Coset] {
        let params = sh.params(domain);
        let (commitment, state) = commit(&params, &table);
        let claims = eval_claims(&table, &mut rng);
        let proof = open_with_words(&params, &state, &claims, &words, &mut BinTranscript::new(b"word-claim")).unwrap();
        let check = |params: &BinPcsParams, w: Option<&WordClaim>| match w {
            Some(w) => verify_with_words(params, &commitment, &claims, w, &proof, &mut BinTranscript::new(b"word-claim")),
            None => verify(params, &commitment, &claims, &proof, &mut BinTranscript::new(b"word-claim")),
        };
        check(&params, Some(&words)).unwrap();
        // The word claim costs no proof bytes.
        let plain = open(&params, &state, &claims, &mut BinTranscript::new(b"word-claim")).unwrap();
        verify(&params, &commitment, &claims, &plain, &mut BinTranscript::new(b"word-claim")).unwrap();
        assert_eq!(proof.to_bytes().len() - proof.openings.iter().map(opening_bytes).sum::<usize>(), plain.to_bytes().len() - plain.openings.iter().map(opening_bytes).sum::<usize>());

        let mut bad = words.clone();
        bad.value ^= BinExt::ONE;
        assert_eq!(check(&params, Some(&bad)), Err(BinPcsError::Sumcheck), "value");
        let mut bad = words.clone();
        bad.terms[2].1 ^= BinExt::ONE;
        assert_eq!(check(&params, Some(&bad)), Err(BinPcsError::Sumcheck), "weight");
        let mut bad = words.clone();
        bad.terms[2].0 ^= 2;
        assert_eq!(check(&params, Some(&bad)), Err(BinPcsError::Sumcheck), "index");
        assert_eq!(check(&params, None), Err(BinPcsError::Sumcheck), "no word claim");
        assert!(verify_with_words(&params, &commitment, &claims, &words, &plain, &mut BinTranscript::new(b"word-claim")).is_err(), "a proof without it");
        let other = sh.params(if domain == Domain::Coset { Domain::Subspace } else { Domain::Coset });
        assert!(check(&other, Some(&words)).is_err(), "the other domain");
        let mut out_of_range = words.clone();
        out_of_range.terms[0].0 = 1 << sh.k;
        assert_eq!(check(&params, Some(&out_of_range)), Err(BinPcsError::Claims));

        // The committed table does not satisfy the claim: `lie` differs from it in one word the
        // claim reads, and the claim (and the evaluation claims) are true of `lie`.
        let mut lie = table.clone();
        lie[words.terms[0].0] ^= 1;
        let (_, lie_state) = commit(&params, &lie);
        let forged_state = BinProverState { params: params.clone(), commitment: commitment.clone(), coeffs: lie_state.coeffs, code0: state.code0.clone(), tree0: crate::merkle::tree_of_gf64_fibers(&state.code0, 1 << sh.f0) };
        let lie_claims = eval_claims(&lie, &mut rng);
        let lie_words = WordClaim { value: value_of(&lie, &words.terms), terms: words.terms.clone() };
        assert_ne!(lie_words.value, words.value);
        let forged = open_with_words(&params, &forged_state, &lie_claims, &lie_words, &mut BinTranscript::new(b"word-claim")).unwrap();
        assert_eq!(
            verify_with_words(&params, &commitment, &lie_claims, &lie_words, &forged, &mut BinTranscript::new(b"word-claim")),
            Err(BinPcsError::FinalPoly),
            "{domain:?}: the committed code is not the code of the table the sum-check ran on"
        );
    }
}

fn opening_bytes(op: &TreeOpening) -> usize {
    12 + 8 * op.base_fibers.len() + BIN_EXT_BYTES * op.ext_fibers.len() + 50 * op.siblings.len()
}

/// Fiber by fiber: can the pads of a layout take the fiber to any value, whatever the data? One
/// low-end block per row cannot on the fibers inside the first `2^k` points whose level has no
/// pad, a fraction `rho - 2^(s + f0 - d0)` of all positions: there the symbols do not read the
/// block at all. Per-level blocks can everywhere, and so can the low-end block on a coset.
#[test]
fn a_low_end_block_does_not_reach_the_fibers_of_the_message_subspace() {
    let sh = Shape { k: 10, log_inv_rate: 2, f0: 4, s: 3 };
    let subs = sh.subspaces();
    let reached = |pads: Pads, domain: Domain| -> Vec<bool> {
        let words = sh.pad_words(pads, 0..sh.rows());
        (0..sh.columns())
            .map(|o| {
                let fw = fiber_weights(&sh, &subs, domain, &[o]);
                let cols: Vec<Vec<GF2_64>> = words.iter().map(|&p| fw.iter().map(|wt| wt[p]).collect()).collect();
                rank(&cols) == sh.rows()
            })
            .collect()
    };
    let low_end = reached(Pads::LowEnd, Domain::Subspace);
    for (o, &ok) in low_end.iter().enumerate() {
        let unpadded_level = o < sh.message_columns() && o >= 1 << sh.s;
        assert_eq!(ok, !unpadded_level, "fiber {o}");
        if unpadded_level {
            let fw = fiber_weights(&sh, &subs, Domain::Subspace, &[o]);
            let words = sh.pad_words(Pads::LowEnd, 0..sh.rows());
            assert!(fw.iter().all(|wt| words.iter().all(|&p| wt[p] == GF2_64::ZERO)), "fiber {o} reads no pad");
        }
    }
    let missed = low_end.iter().filter(|ok| !**ok).count();
    assert_eq!(missed, sh.message_columns() - (1 << sh.s));
    eprintln!("low-end block, subspace: {missed} of {} fibers not reached ({:.1}%)", sh.columns(), 100.0 * missed as f64 / sh.columns() as f64);
    assert!(reached(Pads::PerLevel, Domain::Subspace).iter().all(|&ok| ok));
    assert!(reached(Pads::LowEnd, Domain::Coset).iter().all(|&ok| ok));
}

/// `2^s` opened fibers together: the three candidate layouts take them to any values, and one
/// fiber more is too many for each.
#[test]
fn the_three_layouts_explain_two_to_the_s_opened_fibers_and_no_more() {
    let sh = Shape { k: 10, log_inv_rate: 2, f0: 4, s: 3 };
    let subs = sh.subspaces();
    let explained = |pads: Pads, domain: Domain, columns: &[usize]| {
        let fw = fiber_weights(&sh, &subs, domain, columns);
        let words = sh.pad_words(pads, 0..sh.rows());
        let cols: Vec<Vec<GF2_64>> = words.iter().map(|&p| fw.iter().map(|wt| wt[p]).collect()).collect();
        rank(&cols) == fw.len()
    };
    let m = sh.message_columns();
    // Per-level blocks, every position allowed: a full level's worth in one level, a spread over
    // levels and the rest of the domain, and the low levels.
    assert!(explained(Pads::PerLevel, Domain::Subspace, &[32, 35, 40, 47, 50, 55, 60, 63]));
    assert!(explained(Pads::PerLevel, Domain::Subspace, &[0, 1, 5, 9, 17, 33, m + 3, 4 * m - 1]));
    assert!(!explained(Pads::PerLevel, Domain::Subspace, &[32, 35, 40, 47, 50, 55, 60, 62, 63]));
    // A low-end block and no query inside the message subspace.
    assert!(explained(Pads::LowEnd, Domain::Subspace, &[m, m + 1, m + 7, 2 * m, 2 * m + 9, 3 * m, 3 * m + 5, 4 * m - 1]));
    assert!(!explained(Pads::LowEnd, Domain::Subspace, &[m, m + 1, m + 7, 2 * m, 2 * m + 9, 3 * m, 3 * m + 5, 4 * m - 2, 4 * m - 1]));
    assert!(!explained(Pads::LowEnd, Domain::Subspace, &[m - 1, m + 1, m + 7, 2 * m, 2 * m + 9, 3 * m, 3 * m + 5, 4 * m - 1]));
    // A low-end block, the code on a coset: every position allowed.
    assert!(explained(Pads::LowEnd, Domain::Coset, &[0, 1, 9, 33, m - 1, m + 3, 3 * m, 4 * m - 1]));
    assert!(!explained(Pads::LowEnd, Domain::Coset, &[0, 1, 9, 33, m - 1, m + 3, 3 * m, 4 * m - 2, 4 * m - 1]));
}

/// The message after the first stage and `opened` opened fibers, with `masks` uniform rows and a
/// pad block of `2^s` entries in each other row: is every change of the data explained?
fn stage_one_explained(sh: &Shape, masks: usize, plain_fold: bool, opened: usize, seed: u64) -> bool {
    let subs = sh.subspaces();
    let mut rng = SplitMix64::new(seed);
    let mut coins = Coins::random(sh, &mut rng);
    if plain_fold {
        coins.folds.iter_mut().for_each(|f| f.1 = BinExt::ZERO);
    }
    let m = sh.message_columns();
    let columns: Vec<usize> = (0..opened).map(|i| m + 11 * i + 2).collect();
    let fw = fiber_weights(sh, &subs, Domain::Subspace, &columns);
    let data_rows = sh.rows() - masks;
    let mut uniform = sh.pad_words(Pads::LowEnd, 0..data_rows);
    uniform.extend(sh.row_words(data_rows..sh.rows()));
    let cols = columns_of(sh, &subs, &coins, &fw, STAGE_ONE, &uniform);
    let change = random_on(sh, &complement(sh, &uniform), &mut rng);
    solve(&cols, &view(sh, &subs, &coins, &fw, STAGE_ONE, &change)).is_some()
}

/// How many uniform rows the first stage needs. With the plain fold `p_e + alpha p_o` the message
/// after the stage is `sum_u c_u f_u` with `c_u` in `GF(2^320)`, and five rows explain it. With the
/// affine fold `p_e + (alpha + beta Y) p_o` it is `sum_u (c_u0 + c_u1 Y) f_u`, one coefficient
/// longer: five rows are short by that one element (five words) when the pad blocks are exactly
/// the opened fibers, and a sixth row, or pad blocks with two entries to spare, closes it.
#[test]
fn five_uniform_rows_are_one_element_short_under_the_affine_fold() {
    let sh = Shape { k: 10, log_inv_rate: 2, f0: 4, s: 3 };
    let full = 1 << sh.s;
    for seed in 7..11 {
        assert!(!stage_one_explained(&sh, 4, true, full, seed), "plain fold, four rows");
        assert!(stage_one_explained(&sh, 5, true, full, seed), "plain fold, five rows");
        assert!(!stage_one_explained(&sh, 5, false, full, seed), "affine fold, five rows, pads all used");
        assert!(stage_one_explained(&sh, 6, false, full, seed), "affine fold, six rows");
        assert!(stage_one_explained(&sh, 5, false, full - 2, seed), "affine fold, five rows, two pad entries a row to spare");
        assert!(!stage_one_explained(&sh, 4, false, full - 2, seed), "affine fold, four rows");
    }
}

/// Two tables, one view. With six uniform rows and a pad block in each other row, the data of a
/// second table is given uniform words under which its message after the first stage and its
/// opened fibers are those of the first table, at the same coins and positions. What the shift
/// does not explain is what is sent before the first stage ends: the lane evaluations and the
/// rounds of the stage differ.
#[test]
fn a_shift_of_the_uniform_words_explains_stage_one_and_the_fibers_of_another_table() {
    let sh = Shape { k: 10, log_inv_rate: 2, f0: 4, s: 3 };
    let subs = sh.subspaces();
    let mut rng = SplitMix64::new(0xf1be);
    let coins = Coins::random(&sh, &mut rng);
    let m = sh.message_columns();
    let columns = [m + 1, m + 20, 2 * m + 5, 3 * m, 3 * m + 40, 4 * m - 1];
    let fw = fiber_weights(&sh, &subs, Domain::Subspace, &columns);
    let masks = 6;
    let mut uniform = sh.pad_words(Pads::LowEnd, 0..sh.rows() - masks);
    uniform.extend(sh.row_words(sh.rows() - masks..sh.rows()));
    let data = complement(&sh, &uniform);

    let one: Vec<u64> = (0..1 << sh.k).map(|_| rng.next_u64()).collect();
    let mut two = one.clone();
    data.iter().for_each(|&p| two[p] = rng.next_u64());
    let target = view(&sh, &subs, &coins, &fw, STAGE_ONE, &one);
    let before = view(&sh, &subs, &coins, &fw, STAGE_ONE, &two);
    assert_ne!(target, before);
    let gap: Vec<GF2_64> = target.iter().zip(&before).map(|(&a, &b)| a ^ b).collect();
    let cols = columns_of(&sh, &subs, &coins, &fw, STAGE_ONE, &uniform);
    let shift = solve(&cols, &gap).expect("the uniform words explain the change");
    uniform.iter().zip(&shift).for_each(|(&p, &x)| two[p] ^= x.0);
    assert!(data.iter().any(|&p| one[p] != two[p]));
    assert_eq!(view(&sh, &subs, &coins, &fw, STAGE_ONE, &two), target);

    let (lanes_one, rounds_one, stage_one) = algebra(&sh, &subs, &coins, &one);
    let (lanes_two, rounds_two, stage_two) = algebra(&sh, &subs, &coins, &two);
    assert_eq!(stage_one, stage_two);
    assert_ne!(lanes_one, lanes_two);
    assert_ne!(rounds_one, rounds_two);
}

/// Everything the opening shows before its queries, and the fibers: `masks` uniform rows and the
/// pads, in general position, explain a change of the data (or not).
fn everything_explained(sh: &Shape, masks: usize, seed: u64) -> (bool, usize, usize) {
    let subs = sh.subspaces();
    let mut rng = SplitMix64::new(seed);
    let coins = Coins::random(sh, &mut rng);
    let m = sh.message_columns();
    let columns: Vec<usize> = (0..6).map(|i| m + 37 * i + 2).collect();
    let fw = fiber_weights(sh, &subs, Domain::Subspace, &columns);
    let data_rows = sh.rows() - masks;
    let mut uniform = sh.pad_words(Pads::LowEnd, 0..data_rows);
    uniform.extend(sh.row_words(data_rows..sh.rows()));
    let cols = columns_of(sh, &subs, &coins, &fw, EVERYTHING, &uniform);
    let change = random_on(sh, &complement(sh, &uniform), &mut rng);
    let gap = view(sh, &subs, &coins, &fw, EVERYTHING, &change);
    (solve(&cols, &gap).is_some(), uniform.len(), gap.len())
}

/// The lane evaluations (320 words) and the first stage's rounds (`20 f0` words) are also linear
/// in the table and are sent before any uniform row is folded in. Uniform rows in general
/// position do explain them as soon as there are enough words: here `645 + 96 + 80 + 320` words
/// of view against `128` words a row, so eight rows cannot and nine do.
#[test]
fn uniform_rows_in_general_position_explain_the_lanes_and_the_first_rounds() {
    let sh = Shape { k: 11, log_inv_rate: 2, f0: 4, s: 3 };
    let results: Vec<(usize, (bool, usize, usize))> = [8, 9, 10].iter().map(|&j| (j, everything_explained(&sh, j, 21))).collect();
    eprintln!("uniform rows -> (explained, uniform words, words of view): {results:?}");
    assert!(!results[0].1.0, "eight rows are fewer words than the view");
    assert!(results[1].1.0 && results[2].1.0, "nine and ten rows in general position explain it");
    assert!(everything_explained(&sh, 9, 22).0 && everything_explained(&sh, 9, 23).0);
}

/// The opening's coins for [`uniform::UniformPlan::general_position`]: one claim at `coins.z`.
fn opening_coins(coins: &Coins, columns: &[usize]) -> (Vec<(Vec<BinExt>, BinExt)>, OpeningCoins) {
    let oc = OpeningCoins { eta: BinExt::ONE, ring_alpha: coins.ring_alpha, folds: coins.folds.clone(), queries: columns.to_vec() };
    (vec![(coins.z.clone(), BinExt::ZERO)], oc)
}

/// The prover's check ([`uniform::UniformPlan::general_position`]) against elimination on the whole
/// view, on the coset with fibers opened anywhere (two of them inside the first `2^k` points):
/// where the check passes, a random change of the data is explained by the uniform words, for the
/// lanes, the first stage's rounds, the polynomial after it and the opened fibers together.
#[test]
fn where_the_general_position_check_passes_elimination_explains_the_whole_view() {
    let sh = Shape { k: 11, log_inv_rate: 2, f0: 4, s: 3 };
    let subs = sh.subspaces();
    let m = sh.message_columns();
    let columns: Vec<usize> = vec![3, m - 2, m + 39, 2 * m + 5, 3 * m + 76, 4 * m - 1];
    let fw = fiber_weights(&sh, &subs, Domain::Coset, &columns);
    for (seed, masks) in [(21u64, 9usize), (22, 9), (23, 10)] {
        let mut rng = SplitMix64::new(seed);
        let coins = Coins::random(&sh, &mut rng);
        let plan = uniform::UniformPlan { params: sh.params(Domain::Coset), uniform_rows: masks, pad_bits: sh.s };
        let (claims, oc) = opening_coins(&coins, &columns);
        assert!(plan.general_position(&claims, None, &oc), "seed {seed}, {masks} rows");
        let data_rows = sh.rows() - masks;
        let mut uniform_words = sh.pad_words(Pads::LowEnd, 0..data_rows);
        uniform_words.extend(sh.row_words(data_rows..sh.rows()));
        assert!(uniform_words.iter().all(|&p| plan.is_uniform((p >> sh.f0) | ((p & (sh.rows() - 1)) << (sh.k - sh.f0)))));
        let cols = columns_of(&sh, &subs, &coins, &fw, EVERYTHING, &uniform_words);
        let change = random_on(&sh, &complement(&sh, &uniform_words), &mut rng);
        let gap = view(&sh, &subs, &coins, &fw, EVERYTHING, &change);
        assert!(solve(&cols, &gap).is_some(), "seed {seed}, {masks} rows: the change is explained");
    }
}

/// The check refuses coins that are not in general position, and layouts with too little room:
/// the plain fold (`beta = 0`: no row reaches the high coefficient), a claim point whose word
/// coordinates are all zero (the lanes are then one word of the table), more opened fibers than a
/// pad block holds, and eight uniform rows on rows this short.
#[test]
fn the_general_position_check_refuses_degenerate_coins_and_short_layouts() {
    let sh = Shape { k: 11, log_inv_rate: 2, f0: 4, s: 3 };
    let mut rng = SplitMix64::new(77);
    let coins = Coins::random(&sh, &mut rng);
    let plan = |rows: usize| uniform::UniformPlan { params: sh.params(Domain::Coset), uniform_rows: rows, pad_bits: sh.s };
    let columns: Vec<usize> = vec![3, 100, 200, 300, 400, 500];
    let (claims, oc) = opening_coins(&coins, &columns);
    assert!(plan(9).general_position(&claims, None, &oc));

    let mut plain = oc.clone();
    plain.folds.iter_mut().for_each(|f| f.1 = BinExt::ZERO);
    assert!(!plan(9).general_position(&claims, None, &plain), "beta = 0");
    let mut at_zero = claims.clone();
    at_zero[0].0[6..].iter_mut().for_each(|c| *c = BinExt::ZERO);
    assert!(!plan(9).general_position(&at_zero, None, &oc), "a claim at word 0");
    let mut many = oc.clone();
    many.queries = (0..9).collect();
    assert!(!plan(9).general_position(&claims, None, &many), "nine fibers on a pad block of eight");
    assert!(!plan(8).general_position(&claims, None, &oc), "eight rows of 128 words");
}

/// A plan-table size end to end: a `2^21`-bit table with 8 and with 16 uniform rows of 32, one
/// evaluation claim and a word claim on data words. The opening passes its own check and
/// verifies, a false value is refused, and the proof is the transparent opening's proof of that
/// size up to which fibers the queries opened.
#[test]
fn a_table_with_uniform_words_opens_and_verifies_at_a_plan_size() {
    for uniform_rows in [8usize, 16] {
        let plan = uniform::UniformPlan::new(21, BinTarget::Classical128, uniform_rows).unwrap();
        let k = plan.params.word_vars;
        let mut rng = SplitMix64::new(0x21 + uniform_rows as u64);
        let data: Vec<u64> = (0..1usize << k).map(|i| if plan.is_uniform(i) { 0 } else { rng.next_u64() }).collect();
        let reserved: usize = plan.reserved_blocks().iter().map(|b| b.1).sum();
        assert_eq!(reserved + plan.data_words(), 1 << k);
        assert_eq!((0..1usize << k).filter(|&i| plan.is_uniform(i)).count(), reserved);
        let mut seed = SplitMix64::new(0xabc);
        let (commitment, state) = plan.commit(&data, || seed.next_u64());
        let mut seed = SplitMix64::new(0xabc);
        let full: Vec<u64> = (0..1usize << k).map(|i| if plan.is_uniform(i) { seed.next_u64() } else { data[i] }).collect();
        let z: Vec<BinExt> = (0..k + 6).map(|_| rand_ext(&mut rng)).collect();
        let claims = vec![(z.clone(), crate::poly::mle_eval_bits(&full, &z))];
        let free: Vec<usize> = (0..1usize << k).filter(|&i| !plan.is_uniform(i)).take(40).collect();
        let terms: Vec<(usize, BinExt)> = free.iter().map(|&i| (i, rand_ext(&mut rng))).collect();
        let words = WordClaim { value: terms.iter().fold(BinExt::ZERO, |acc, &(i, w)| acc ^ w.mul_gf64(GF2_64(full[i]))), terms };
        let proof = plan.open(&state, &claims, Some(&words), &mut BinTranscript::new(b"uniform")).expect("general position");
        plan.verify(&commitment, &claims, Some(&words), &proof, &mut BinTranscript::new(b"uniform")).unwrap();
        let mut bad = claims.clone();
        bad[0].1 ^= BinExt::ONE;
        assert_eq!(plan.verify(&commitment, &bad, Some(&words), &proof, &mut BinTranscript::new(b"uniform")), Err(BinPcsError::RingSwitch));
        let mut bad = words.clone();
        bad.value ^= BinExt::ONE;
        assert_eq!(plan.verify(&commitment, &claims, Some(&bad), &proof, &mut BinTranscript::new(b"uniform")), Err(BinPcsError::Sumcheck));
        let transparent = BinPcsParams::for_target(21, BinTarget::Classical128).unwrap();
        let expected = transparent.expected_proof_bytes(1).total();
        let bytes = proof.to_bytes().len() as f64;
        assert!((bytes - expected).abs() < 0.05 * expected, "{bytes} B against {expected} B expected of the transparent opening");
        eprintln!(
            "2^21 bits, {uniform_rows} uniform rows of {}: data {} of {} words ({:.1}%), proof {} B (transparent expected {:.0} B)",
            plan.rows(),
            plan.data_words(),
            1usize << k,
            100.0 * plan.data_words() as f64 / (1usize << k) as f64,
            proof.to_bytes().len(),
            expected
        );
    }
}

/// How often the check fails at random coins, at a plan-table size: `ROUTE_I_TRIALS` trials
/// (default 20) for 8 and for 16 uniform rows of a `2^bits`-bit table (`ROUTE_I_BITS`, default 21),
/// each with fresh coins and query positions. Prints the count and the time of one check.
#[test]
#[ignore = "a measurement; run by name"]
fn route_i_failure_rate_at_random_coins() {
    let env = |name: &str, default: usize| std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default);
    let (trials, bits) = (env("ROUTE_I_TRIALS", 20), env("ROUTE_I_BITS", 21));
    for uniform_rows in [8usize, 16] {
        let plan = uniform::UniformPlan::new(bits, BinTarget::Classical128, uniform_rows).unwrap();
        let k = plan.params.word_vars;
        let fiber_bits = k + plan.params.log_inv_rate - plan.f0();
        let mut rng = SplitMix64::new(0x5eed + uniform_rows as u64);
        let (mut failures, mut millis) = (0usize, 0.0f64);
        for _ in 0..trials {
            let z: Vec<BinExt> = (0..k + 6).map(|_| rand_ext(&mut rng)).collect();
            let mut queries: Vec<usize> = (0..plan.params.queries).map(|_| (rng.next_u64() as usize) & ((1 << fiber_bits) - 1)).collect();
            queries.sort_unstable();
            queries.dedup();
            let oc = OpeningCoins {
                eta: rand_ext(&mut rng),
                ring_alpha: rand_ext(&mut rng),
                folds: (0..plan.params.total_folds()).map(|_| (rand_ext(&mut rng), rand_ext(&mut rng))).collect(),
                queries,
            };
            let terms: Vec<(usize, BinExt)> = (0..64).map(|i| (plan.code_index(i + (1 << plan.pad_bits)), rand_ext(&mut rng))).collect();
            let words = WordClaim { terms, value: BinExt::ZERO };
            let start = std::time::Instant::now();
            let ok = plan.general_position(&[(plan.code_point(&z), BinExt::ZERO)], Some(&words), &oc);
            millis += start.elapsed().as_secs_f64() * 1e3;
            failures += !ok as usize;
        }
        eprintln!("route (i), 2^{bits} bits, {uniform_rows} uniform rows: {failures} failures in {trials} trials, {:.0} ms a check", millis / trials as f64);
        assert_eq!(failures, 0);
    }
}
