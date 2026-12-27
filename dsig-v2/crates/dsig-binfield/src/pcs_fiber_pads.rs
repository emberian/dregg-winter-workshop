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
        Subspaces::on_coset(self.d0(), self.k + 1, GF2_64::ZERO)
    }
    fn point(&self, domain: Domain, idx: usize) -> GF2_64 {
        GF2_64(idx as u64 | self.offset(domain))
    }
    fn offset(&self, domain: Domain) -> u64 {
        if domain == Domain::Coset { 1 << self.d0() } else { 0 }
    }
    /// One stage of fold `f0`, then the final polynomial (on the coset `X^d0 + U^(0)`).
    fn params(&self) -> BinPcsParams {
        BinPcsParams::new_with_schedule(self.k + 6, self.log_inv_rate, vec![self.f0], self.k - self.f0, BinTarget::Classical128, 0)
            .unwrap()
    }
}

/// The verifier's coins of one claim's opening, up to the end of the first stage.
struct Coins {
    z: Vec<BinExt>,
    ring_alpha: BinExt,
    folds: Vec<(BinExt, BinExt)>,
}

fn rand_at<E: ChallengeField>(rng: &mut SplitMix64) -> E {
    let mut x = E::ZERO;
    for w in x.words_mut() {
        *w = GF2_64(rng.next_u64());
    }
    x
}

fn rand_ext(rng: &mut SplitMix64) -> BinExt {
    rand_at(rng)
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
    let sh = Shape { k: 10, log_inv_rate: 2, f0: 4, s: 3 };
    let params = sh.params();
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
    t.absorb_word(b"binpcs/pow", proof.pow_nonce);
    let _ = t.draw_word();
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
    let symbols = view(&sh, &subs, &coins, &fiber_weights(&sh, &subs, Domain::Coset, &queries), FIBERS, &table);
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
    let (_, state) = commit(&sh.params(), &table);
    for idx in 0..1usize << sh.d0() {
        let wt = symbol_weights(&subs, sh.point(Domain::Coset, idx), sh.k);
        let want = wt.iter().zip(&table).fold(GF2_64::ZERO, |acc, (&w, &t)| acc ^ (w * GF2_64(t)));
        assert_eq!(state.code0[idx], want, "coset symbol {idx}");
    }
    let (d0, steps) = (sh.d0(), sh.k + 1);
    let coset = Subspaces::on_coset(d0, steps, GF2_64(1 << d0));
    let larger = Subspaces::on_coset(d0 + 1, steps, GF2_64::ZERO);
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
    assert_eq!(sh.params().domain_offset, 1u64 << d0);
    assert_eq!(sh.params().canonical().unwrap(), sh.params());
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

    {
        let params = sh.params();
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

        // The compiled verifier (`BinPcsC.verifyBoundAll`, bare) refuses each at the sum-check's
        // last claim (`sumcheckWC`, `sumcheckC`).
        let mut bad = words.clone();
        bad.value ^= BinExt::ONE;
        assert_eq!(check(&params, Some(&bad)), Err(BinPcsError::Refused), "value");
        let mut bad = words.clone();
        bad.terms[2].1 ^= BinExt::ONE;
        assert_eq!(check(&params, Some(&bad)), Err(BinPcsError::Refused), "weight");
        let mut bad = words.clone();
        bad.terms[2].0 ^= 2;
        assert_eq!(check(&params, Some(&bad)), Err(BinPcsError::Refused), "index");
        assert_eq!(check(&params, None), Err(BinPcsError::Refused), "no word claim");
        assert!(verify_with_words(&params, &commitment, &claims, &words, &plain, &mut BinTranscript::new(b"word-claim")).is_err(), "a proof without it");
        let non_coset = BinPcsParams { domain_offset: 0, ..params.clone() };
        assert_eq!(check(&non_coset, Some(&words)), Err(BinPcsError::Shape), "non-coset domain refused");
        let mut out_of_range = words.clone();
        out_of_range.terms[0].0 = 1 << sh.k;
        // The compiled word claim's check (`BinPcsC.wcOk`: every index below `2^wordVars`) refuses.
        assert_eq!(check(&params, Some(&out_of_range)), Err(BinPcsError::Refused));

        // The committed table does not satisfy the claim: `lie` differs from it in one word the
        // claim reads, and the claim (and the evaluation claims) are true of `lie`.
        let mut lie = table.clone();
        lie[words.terms[0].0] ^= 1;
        let (_, lie_state) = commit(&params, &lie);
        let forged_state = BinProverState { params: params.clone(), commitment: commitment.clone(), coeffs: lie_state.coeffs, code0: state.code0.clone(), code_parts: Vec::new(), tree0: Some(crate::merkle::tree_of_gf64_fibers(0, &state.code0, 1 << sh.f0)), accel: None };
        let lie_claims = eval_claims(&lie, &mut rng);
        let lie_words = WordClaim { value: value_of(&lie, &words.terms), terms: words.terms.clone() };
        assert_ne!(lie_words.value, words.value);
        let forged = open_with_words(&params, &forged_state, &lie_claims, &lie_words, &mut BinTranscript::new(b"word-claim")).unwrap();
        assert_refused_at::<BinExt>(
            verify_with_words(&params, &commitment, &lie_claims, &lie_words, &forged, &mut BinTranscript::new(b"word-claim")),
            verify_replay(Binding::Bare, &params, &commitment, &lie_claims, Some(&lie_words), &forged, FiberWire::Full, &mut BinTranscript::new(b"word-claim")),
            BinPcsError::FinalPoly,
            "the committed code is not the code of the table the sum-check ran on",
        );
    }
}

fn opening_bytes(op: &TreeOpening) -> usize {
    3 * crate::wire::COUNT_BYTES + 8 * op.base_fibers.len() + BIN_EXT_BYTES * op.ext_fibers.len() + crate::merkle::BIN_DIGEST_BYTES * op.siblings.len()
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
        let plan = uniform::UniformPlan { params: sh.params(), uniform_rows: masks, pad_bits: sh.s };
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
    let plan = |rows: usize| uniform::UniformPlan { params: sh.params(), uniform_rows: rows, pad_bits: sh.s };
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

/// The lanes (as the verifier's words) and the first-stage rounds of the coefficients `coeffs`
/// (`2^(f0 + c)` of them) at an opening's coins, and the polynomial after the stage, by the
/// opening's own prover functions.
fn forward_view(
    plan: &uniform::UniformPlan,
    claims: &[(Vec<BinExt>, BinExt)],
    words: Option<&WordClaim>,
    coins: &OpeningCoins,
    coeffs: &[GF2_64],
) -> (Vec<GF2_64>, Vec<BinExt>) {
    let vars = coeffs.len().trailing_zeros() as usize;
    let subs = plan.params.subspaces(plan.params.word_vars + 1);
    let phi = PhiLut::new(&powers_alpha(coins.ring_alpha));
    let mut power = BinExt::ONE;
    let monos: Vec<(StreamingEq, BinExt)> = claims
        .iter()
        .map(|(z, _)| {
            let m = (StreamingEq::new_monomial(&z[6..6 + vars]), power);
            power *= coins.eta;
            m
        })
        .collect();
    let dual = words.map(|w| w.dual(power));
    let (rounds, poly) = uniform::first_stage(coeffs, &monos, &phi, dual.as_ref(), &coins.folds[..plan.f0()], &subs);
    let mut out = Vec::new();
    for (z, _) in claims {
        let lanes = lane_evals_by(coeffs.len(), 1, |c| coeffs[c].0, &StreamingEq::new_monomial(&z[6..6 + vars]))[0];
        out.extend((0..320).map(|k| GF2_64((0..64).fold(0u64, |ck, u| ck | (lanes[u].bit(k) << u)))));
    }
    out.extend(rounds.iter().flatten().flat_map(|e| e.0));
    (out, poly)
}

/// Random coins of an opening of `plan` with `claims` claims (points in committed order), a word
/// claim on words of the data rows or none, and `opened` distinct opened fibers.
fn random_opening(plan: &uniform::UniformPlan, claims: usize, with_words: bool, opened: usize, rng: &mut SplitMix64) -> (Vec<(Vec<BinExt>, BinExt)>, Option<WordClaim>, OpeningCoins) {
    random_opening_at(plan, claims, with_words, opened, rng)
}

fn random_opening_at<E: ChallengeField>(plan: &uniform::UniformPlan, claims: usize, with_words: bool, opened: usize, rng: &mut SplitMix64) -> (Vec<(Vec<E>, E)>, Option<WordClaim<E>>, OpeningCoins<E>) {
    let k = plan.params.word_vars;
    let fiber_bits = k + plan.params.log_inv_rate - plan.f0();
    let claims: Vec<(Vec<E>, E)> = (0..claims).map(|_| ((0..k + 6).map(|_| rand_at(rng)).collect(), E::ZERO)).collect();
    let words = with_words.then(|| {
        let terms = (0..64).map(|i| (plan.code_index(i + (1 << plan.pad_bits)), rand_at(rng))).collect();
        WordClaim { terms, value: E::ZERO }
    });
    let mut queries: Vec<usize> = Vec::new();
    while queries.len() < opened {
        let q = (rng.next_u64() as usize) & ((1 << fiber_bits) - 1);
        if !queries.contains(&q) {
            queries.push(q);
        }
    }
    queries.sort_unstable();
    let coins = OpeningCoins {
        eta: rand_at(rng),
        ring_alpha: rand_at(rng),
        folds: (0..plan.params.total_folds()).map(|_| (rand_at(rng), rand_at(rng))).collect(),
        queries,
    };
    (claims, words, coins)
}

/// The transpose of the first stage ([`uniform::stage_rounds_transpose`]) against the stage
/// itself, on dense random tables: every round message of [`uniform::first_stage`] is the inner
/// product of its functional with the coefficients, with one, two and three claims, with and
/// without a word claim's weight, at several sizes.
#[test]
fn the_transposed_rounds_are_the_rounds_of_the_first_stage() {
    let sh = Shape { k: 11, log_inv_rate: 2, f0: 4, s: 3 };
    let plan = uniform::UniformPlan { params: sh.params(), uniform_rows: 9, pad_bits: sh.s };
    let subs = plan.params.subspaces(sh.k + 1);
    let mut rng = SplitMix64::new(0x7a);
    for (n_claims, with_words, vars) in [(1usize, false, 5usize), (1, true, 8), (2, false, 9), (3, true, 11)] {
        let (claims, words, coins) = random_opening(&plan, n_claims, with_words, 6, &mut rng);
        let coeffs: Vec<GF2_64> = (0..1usize << vars).map(|_| GF2_64(rng.next_u64())).collect();
        let (view, _) = forward_view(&plan, &claims, words.as_ref(), &coins, &coeffs);
        let rounds = &view[320 * n_claims..];
        assert_eq!(rounds.len(), 20 * sh.f0);

        let phi = PhiLut::new(&powers_alpha(coins.ring_alpha));
        let mut power = BinExt::ONE;
        let monos: Vec<(StreamingEq, BinExt)> = claims
            .iter()
            .map(|(z, _)| {
                let m = (StreamingEq::new_monomial(&z[6..6 + vars]), power);
                power *= coins.eta;
                m
            })
            .collect();
        let dual = words.as_ref().map(|w| w.dual(power));
        let (weight, _) = first_round(&vec![GF2_64::ZERO; coeffs.len()], &monos, &phi, &subs.times_y_scales(1, vars - 1), dual.as_ref());
        let functionals = uniform::stage_rounds_transpose(weight, &coins.folds[..sh.f0], &subs, coeffs.len(), |i| i);
        assert_eq!(functionals.len(), 4 * sh.f0);
        for (f, b) in functionals.iter().enumerate() {
            assert_eq!(dot_gf64(b, &coeffs).0, rounds[5 * f..5 * f + 5], "round {}, message {}, {n_claims} claims, 2^{vars} coefficients", f / 4, f % 4);
        }
    }
}

/// The check's family ([`uniform::Family`]) member by member, against the opening's own functions:
/// each table `sigma_v V w^e` on the uniform rows leaves the polynomial after the first stage at
/// zero and has the lanes and rounds the check computes for it without running the stage on it;
/// and, on a sample, as a table of the full size it has zero opened fibers (by the code's
/// symbols, [`symbol_weights`]) and the same lanes and rounds (the check works on the first
/// columns only, which is exact because a member's degree is two below their count).
#[test]
fn the_family_is_in_the_kernel_and_its_views_are_the_first_stage() {
    for (sh, masks, n_claims, with_words, seed) in [
        (Shape { k: 11, log_inv_rate: 2, f0: 4, s: 3 }, 9usize, 1usize, false, 41u64),
        (Shape { k: 11, log_inv_rate: 2, f0: 4, s: 3 }, 10, 1, true, 42),
        (Shape { k: 12, log_inv_rate: 2, f0: 4, s: 3 }, 11, 2, true, 43),
    ] {
        let plan = uniform::UniformPlan { params: sh.params(), uniform_rows: masks, pad_bits: sh.s };
        let mut rng = SplitMix64::new(seed);
        let (claims, words, coins) = random_opening(&plan, n_claims, with_words, 6, &mut rng);
        let family = plan.family(&claims, words.as_ref(), &coins).expect("general position");
        assert_eq!(family.generators.len(), masks - 5, "one generator a row beyond five");
        // The stored vw rows omit trailing zeros. Rebuild the power-of-two table for forward_view.
        let (_, _, col_bits) = plan.check_shape(claims.len(), coins.queries.len()).expect("family shape");
        let cols = 1usize << col_bits;
        let subs = sh.subspaces();
        let fw = fiber_weights(&sh, &subs, Domain::Coset, &coins.queries);
        let unused = Coins::random(&sh, &mut rng);
        let need = 320 * n_claims + 20 * sh.f0;
        let mut views = Vec::new();
        for (m, &(g, e)) in family.members.iter().enumerate() {
            let (sigma, d) = &family.generators[g];
            let mut coeffs = vec![GF2_64::ZERO; cols << sh.f0];
            for (at, &s) in sigma[..d * masks].iter().enumerate() {
                let u = sh.rows() - masks + at % masks;
                family.vw[e + at / masks].iter().enumerate().for_each(|(c, &x)| coeffs[(c << sh.f0) | u] ^= s * x);
            }
            assert!(coeffs.iter().any(|&x| x != GF2_64::ZERO));
            let (view, poly) = forward_view(&plan, &claims, words.as_ref(), &coins, &coeffs);
            assert!(poly.iter().all(|&x| x == BinExt::ZERO), "member {m}: the polynomial after the stage");
            assert_eq!(family.view(m), view, "member {m}: lanes and rounds");
            if m % 29 == 0 {
                let mut full = vec![GF2_64::ZERO; 1 << sh.k];
                full[..coeffs.len()].copy_from_slice(&coeffs);
                let (full_view, full_poly) = forward_view(&plan, &claims, words.as_ref(), &coins, &full);
                assert!(full_poly.iter().all(|&x| x == BinExt::ZERO), "member {m}: the polynomial after the stage, full size");
                assert_eq!(full_view, view, "member {m}: lanes and rounds, full size");
                // The table's words from its coefficients (the transform is its own inverse).
                mobius_gf64(&mut full);
                let table: Vec<u64> = full.iter().map(|x| x.0).collect();
                assert!(view_of_fibers(&sh, &subs, &unused, &fw, &table).iter().all(|&x| x == GF2_64::ZERO), "member {m}: the opened fibers");
            }
            views.push(view);
        }
        assert_eq!(rank(&views), need - 5, "the family's lanes and rounds span all they can");
        assert!(plan.general_position(&claims, words.as_ref(), &coins));
    }
}

fn view_of_fibers(sh: &Shape, subs: &Subspaces, coins: &Coins, fibers: &[Vec<GF2_64>], table: &[u64]) -> Vec<GF2_64> {
    view(sh, subs, coins, fibers, FIBERS, table)
}

/// A table of `2^bits` bits with `uniform_rows` uniform rows end to end, one evaluation claim
/// and a word claim on data words: the opening passes its own check and verifies, a false value
/// is refused, a prover whose committed table does not satisfy the word claim (it runs the
/// sum-check on a table that does and opens the committed one) is refused by the query phase,
/// and the proof's bytes are within 5% of a transparent opening's proof of the same table and claim
/// at that size.
fn uniform_round_trip(bits: usize, uniform_rows: usize) {
    {
        let plan = if uniform_rows >= uniform::MIN_UNIFORM_ROWS_128 {
            uniform::UniformPlan::new(bits, BinTarget::Classical128, uniform_rows).unwrap()
        } else {
            assert_eq!(uniform::UniformPlan::new(bits, BinTarget::Classical128, uniform_rows), Err(BinPcsError::Size));
            uniform::UniformPlan::new_toy_for_test(bits, BinTarget::Classical128, uniform_rows).unwrap()
        };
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
        let toy = uniform_rows < uniform::MIN_UNIFORM_ROWS_128;
        let proof = if toy {
            assert_eq!(
                plan.open(&state, &claims, Some(&words), &mut BinTranscript::new(b"uniform")),
                Err(uniform::UniformError::Pcs(BinPcsError::Size))
            );
            plan.open_toy_for_test(&state, &claims, Some(&words), &mut BinTranscript::new(b"uniform")).expect("general position")
        } else {
            plan.open(&state, &claims, Some(&words), &mut BinTranscript::new(b"uniform")).expect("general position")
        };
        let do_verify = |c: &[(Vec<BinExt>, BinExt)], w: Option<&WordClaim>, p: &BinPcsProof| {
            if toy {
                plan.verify_toy_for_test(&commitment, c, w, p, &mut BinTranscript::new(b"uniform"))
            } else {
                plan.verify(&commitment, c, w, p, &mut BinTranscript::new(b"uniform"))
            }
        };
        if toy {
            assert_eq!(
                plan.verify(&commitment, &claims, Some(&words), &proof, &mut BinTranscript::new(b"uniform")),
                Err(BinPcsError::Size)
            );
        }
        do_verify(&claims, Some(&words), &proof).unwrap();
        let mut bad = claims.clone();
        bad[0].1 ^= BinExt::ONE;
        // The compiled column checks (`BinPcsC.colsC`) refuse a changed claim value, the sum-check's
        // last claim (`sumcheckWC`) a changed word claim value.
        assert_eq!(do_verify(&bad, Some(&words), &proof), Err(BinPcsError::Refused));
        let mut bad = words.clone();
        bad.value ^= BinExt::ONE;
        assert_eq!(do_verify(&claims, Some(&bad), &proof), Err(BinPcsError::Refused));

        // The committed table does not satisfy the claim: `lie` differs from it in one data word
        // the claim reads, the claims are true of `lie`, and the code and tree opened are the
        // committed table's.
        let mut lie = full.clone();
        lie[words.terms[0].0] ^= 1;
        let mut seed = SplitMix64::new(0xabc);
        let (_, lie_state) = plan.commit(&lie, || seed.next_u64());
        let forged_state = BinProverState {
            params: plan.params.clone(),
            commitment: commitment.clone(),
            coeffs: lie_state.coeffs,
            code0: state.code0.clone(),
            code_parts: Vec::new(), tree0: Some(crate::merkle::tree_of_gf64_fibers(0, &state.code0, plan.rows())),
            accel: None,
        };
        let lie_claims = vec![(z.clone(), crate::poly::mle_eval_bits(&lie, &z))];
        let lie_words = WordClaim { value: words.terms.iter().fold(BinExt::ZERO, |acc, &(i, w)| acc ^ w.mul_gf64(GF2_64(lie[i]))), terms: words.terms.clone() };
        assert_ne!(lie_words.value, words.value);
        let forged = if toy {
            plan.open_toy_for_test(&forged_state, &lie_claims, Some(&lie_words), &mut BinTranscript::new(b"uniform")).expect("general position")
        } else {
            plan.open(&forged_state, &lie_claims, Some(&lie_words), &mut BinTranscript::new(b"uniform")).expect("general position")
        };
        // Stage 0 opens the committed table's code, while the sum-check and any later stage
        // (`encode_stage` for stage 1) run on `lie`. On a one-stage schedule the mismatch surfaces
        // against `final_coeffs`; on a multi-stage schedule the folded stage-0 symbols spliced into
        // stage 1's fibers fail tree 1's Merkle check first.
        let expected_refusal = if plan.params.fold_schedule.len() > 1 {
            BinPcsError::Merkle { tree: 1 }
        } else {
            BinPcsError::FinalPoly
        };
        assert_refused_at::<BinExt>(
            do_verify(&lie_claims, Some(&lie_words), &forged),
            plan.replay_for_test(Binding::Bare, &commitment, &lie_claims, Some(&lie_words), &forged, &mut BinTranscript::new(b"uniform")),
            expected_refusal,
            "the committed code is not the code of the table the sum-check ran on",
        );

        let transparent = BinPcsParams::for_target(bits, BinTarget::Classical128).unwrap();
        let (_, t_state) = commit(&transparent, &full);
        let t_proof = open(&transparent, &t_state, &claims, &mut BinTranscript::new(b"uniform")).unwrap();
        let (bytes, t_bytes) = (proof.to_bytes().len() as f64, t_proof.to_bytes().len() as f64);
        assert!((bytes - t_bytes).abs() < 0.05 * t_bytes, "{bytes} B against {t_bytes} B of the transparent opening");
        eprintln!(
            "2^{bits} bits, {uniform_rows} uniform rows of {}: data {} of {} words ({:.1}%), proof {bytes} B (transparent {t_bytes} B)",
            plan.rows(),
            plan.data_words(),
            1usize << k,
            100.0 * plan.data_words() as f64 / (1usize << k) as f64,
        );
    }
}

/// [`uniform_round_trip`] at a plan-table size, `2^21` bits with 8 and with 16 uniform rows of 32.
#[test]
fn a_table_with_uniform_words_opens_and_verifies_at_a_plan_size() {
    uniform_round_trip(21, 8);
    uniform_round_trip(21, 16);
}

/// [`uniform_round_trip`] at the sizes of `tree 13`'s table and the one below it, `2^27` and
/// `2^26` bits with 8 and with 16 uniform rows of 64 (`ROUND_TRIP_BITS` for one size alone).
#[test]
#[ignore = "a quarter of a gigabyte of code and four commits a size; run by name"]
fn a_table_with_uniform_words_opens_and_verifies_at_the_sizes_of_tree_13() {
    let sizes: Vec<usize> = std::env::var("ROUND_TRIP_BITS").ok().and_then(|v| v.parse().ok()).map_or(vec![26, 27], |b| vec![b]);
    for bits in sizes {
        uniform_round_trip(bits, 8);
        uniform_round_trip(bits, 16);
    }
}

/// How many of `trials` draws of an opening's coins fail the check, and the mean milliseconds of
/// one check. `opened` distinct fibers, or what `plan.params.queries` samples with replacement
/// leave.
fn failures_at_random_coins(plan: &uniform::UniformPlan, n_claims: usize, with_words: bool, opened: Option<usize>, trials: usize, rng: &mut SplitMix64) -> (usize, f64) {
    let fiber_bits = plan.params.word_vars + plan.params.log_inv_rate - plan.f0();
    let (mut failures, mut millis) = (0usize, 0.0f64);
    for _ in 0..trials {
        let (claims, words, mut coins) = random_opening(plan, n_claims, with_words, opened.unwrap_or(0), rng);
        if opened.is_none() {
            coins.queries = (0..plan.params.queries).map(|_| (rng.next_u64() as usize) & ((1 << fiber_bits) - 1)).collect();
            coins.queries.sort_unstable();
            coins.queries.dedup();
        }
        let start = std::time::Instant::now();
        let ok = plan.general_position(&claims, words.as_ref(), &coins);
        millis += start.elapsed().as_secs_f64() * 1e3;
        failures += !ok as usize;
    }
    (failures, millis / trials.max(1) as f64)
}

fn env_or(name: &str, default: usize) -> usize {
    std::env::var(name).ok().and_then(|v| v.parse().ok()).unwrap_or(default)
}

/// How often the check fails at random coins, at a plan-table size: `ROUTE_I_TRIALS` trials
/// (default 20) for 8 and for 16 uniform rows of a `2^bits`-bit table (`ROUTE_I_BITS`, default 21),
/// one claim and a word claim, each with fresh coins and query positions. Prints the count and
/// the time of one check.
#[test]
#[ignore = "a measurement; run by name"]
fn route_i_failure_rate_at_random_coins() {
    let (trials, bits) = (env_or("ROUTE_I_TRIALS", 20), env_or("ROUTE_I_BITS", 21));
    for uniform_rows in [8usize, 16] {
        let plan = if uniform_rows >= uniform::MIN_UNIFORM_ROWS_128 {
            uniform::UniformPlan::new(bits, BinTarget::Classical128, uniform_rows).unwrap()
        } else {
            uniform::UniformPlan::new_toy_for_test(bits, BinTarget::Classical128, uniform_rows).unwrap()
        };
        let mut rng = SplitMix64::new(0x5eed + uniform_rows as u64);
        let (failures, millis) = failures_at_random_coins(&plan, 1, true, None, trials, &mut rng);
        eprintln!("route (i), 2^{bits} bits, {uniform_rows} uniform rows: {failures} failures in {trials} trials, {millis:.1} ms a check");
        assert_eq!(failures, 0);
    }
}

/// The same count at small shapes (`2^17` and `2^18` bits, one stage of fold 4, nine to eleven
/// uniform rows of sixteen, one to eight opened fibers, one or two claims, with and without a
/// word claim): `ROUTE_I_TRIALS` trials each (default 1000).
#[test]
#[ignore = "a measurement; run by name"]
fn route_i_failure_rate_at_small_shapes() {
    let trials = env_or("ROUTE_I_TRIALS", 1000);
    for (k, masks, n_claims, with_words) in [(11usize, 9usize, 1usize, false), (11, 10, 1, true), (12, 11, 2, true)] {
        let sh = Shape { k, log_inv_rate: 2, f0: 4, s: 3 };
        let plan = uniform::UniformPlan { params: sh.params(), uniform_rows: masks, pad_bits: sh.s };
        let mut rng = SplitMix64::new(0x51a11 + masks as u64);
        let (mut failures, mut millis) = (0usize, 0.0f64);
        for opened in 1..=8 {
            let (f, ms) = failures_at_random_coins(&plan, n_claims, with_words, Some(opened), trials / 8, &mut rng);
            failures += f;
            millis += ms / 8.0;
        }
        eprintln!("route (i), 2^{} bits, {masks} uniform rows of 16, {n_claims} claims, word claim {with_words}: {failures} failures in {} trials, {millis:.1} ms a check", k + 6, 8 * (trials / 8));
        assert_eq!(failures, 0);
    }
}

/// Chain's two candidate layouts at the spend size, in the order tried by
/// select_uniform_plan. The bank and pieces of Pool5Spend fit the second.
/// Pin the schedules and the machine's encoding, including the first candidate
/// so a change to the table order or either plan cannot silently skip a test.
fn machine_spend_plans() -> [uniform::UniformPlan; 2] {
    use crate::pcs_plan::{Destination, hiding_plans};
    let mut rows = hiding_plans(21, BinTarget::Common128, Destination::Chain);
    let plans = [5, 6].map(|f0| {
        let row = rows.next().expect("Common128 Chain spend row");
        assert_eq!(row.folds, &[f0, 2]);
        assert_eq!((row.log_inv_rate, row.final_vars, row.pow_bits, row.queries), (5, 13 - f0, 20, 45));
        let witness = if f0 == 5 { (194177, 1990, 71671) } else { (197889, 18917, 496086) };
        assert_eq!((row.agreement, row.mca_m, row.mca_d), witness);
        let params = BinPcsParams::from_row(row).unwrap().with_encoding(OpeningEncoding::CanopyPaths);
        let plan = uniform::UniformPlan::from_params(params, uniform::MIN_UNIFORM_ROWS_128).unwrap();
        assert_eq!((plan.pad_bits, plan.row_bits()), (6, 15 - f0));
        plan
    });
    assert!(rows.next().is_none());
    plans
}

/// Differential byte-agreement test tying the Lean shipped-proof bridge
/// (`Dsig.Crypto.UniformShippedBridge`) to the actual `UniformPlan::open_hidden_batch_encoded`
/// prover and `UniformPlan::verify_bound_encoded` verifier on shipped plans
/// (the Qrom128 and Classical128 micro plans and both 21-bit Common128 Chain candidates):
///
/// 1. `table_index` / `code_index` bijection and `code_point` permutation match Lean
///    `tableIndex`, `codeIndex`, `codePointList`.
/// 2. `proof.lane_evals[0]` matches Lean `shippedLaneEval` on `codeWord` (`flat rb x (tableIndex f0 rb c)`).
/// 3. `proof.sumcheck[..f0]` and `proof.fold_terms[..f0]` match `stage_rounds_transpose` (`shippedRounds`)
///    byte-for-byte.
/// 4. Lean's `padRowMatrix` (GF(2) rank of `padEval` over the row's `pad_null` kernel) matches
///    `open_hidden_batch_encoded`'s `pad_row_rank == E::BITS` gate on BOTH accepting and rejecting draws
///    (including the tight square `320 x 320` `for_slab_128(18, Classical128)` micro-row, where a
///    random binary draw fails rank 320 with probability `1 - prod_{k=1}^{320} (1 - 2^-k) ~= 71.1%`
///    and triggers witness-independent retry).
/// 5. All three negative teeth of `UniformShippedBridge` (`hiNe`, Boolean zero low point, `topNe`)
///    are rejected with `UniformError::GeneralPosition` by `open_hidden_batch_encoded`.
#[test]
fn shipped_plan_maps_and_checks_match_lean_bridge() {
    use uniform::{UniformError, UniformPlan};

    fn lean_pad_row_rank<E: ChallengeField>(plan: &UniformPlan, subs: &Subspaces, z: &[E], queries: &[usize]) -> usize {
        let f0 = plan.f0();
        let s = plan.pad_bits;
        let rb = plan.row_bits();
        if z[6 + s..6 + rb].contains(&E::ONE) {
            return 0;
        }
        let pad_len = 1usize << s;
        let q = queries.len();
        let mut mat = vec![vec![GF2_64::ZERO; pad_len]; q];
        for (i, &o) in queries.iter().enumerate() {
            let row = &mut mat[i];
            row[0] = GF2_64::ONE;
            for t in 0..s {
                let y = subs.point(f0 + t, o >> t);
                for j in 0..1usize << t {
                    let hi = row[j] * y;
                    row[j + (1 << t)] = hi;
                    row[j] ^= hi;
                }
            }
        }
        let mut piv_cols = Vec::new();
        let mut r = 0usize;
        for c in 0..pad_len {
            if let Some(p) = (r..q).find(|&row_i| mat[row_i][c] != GF2_64::ZERO) {
                mat.swap(r, p);
                let inv = mat[r][c].inverse();
                for j in c..pad_len {
                    mat[r][j] *= inv;
                }
                for row_i in 0..q {
                    if row_i != r && mat[row_i][c] != GF2_64::ZERO {
                        let f = mat[row_i][c];
                        for j in c..pad_len {
                            let v = mat[r][j] * f;
                            mat[row_i][j] ^= v;
                        }
                    }
                }
                piv_cols.push(c);
                r += 1;
            }
        }
        assert_eq!(piv_cols.len(), q, "pad block has full fiber rank q={q}");
        let mut is_piv = vec![false; pad_len];
        for &c in &piv_cols {
            is_piv[c] = true;
        }
        let mut gf2_basis = vec![E::ZERO; E::BITS];
        let mut gf2_rank = 0usize;
        for free in (0..pad_len).filter(|&c| !is_piv[c]) {
            let mut k = vec![GF2_64::ZERO; pad_len];
            k[free] = GF2_64::ONE;
            for (row_i, &pc) in piv_cols.iter().enumerate() {
                k[pc] = mat[row_i][free];
            }
            for bit in 0..64u32 {
                let scale = GF2_64(1u64 << bit);
                let words: Vec<u64> = k.iter().map(|&w| (w * scale).0).collect();
                let mut v = crate::poly::mle_eval_bits(&words, &z[..6 + s]);
                while let Some(pos) = v.words().iter().enumerate().find_map(|(i, w)| {
                    (w.0 != 0).then(|| i * 64 + w.0.trailing_zeros() as usize)
                }) {
                    if gf2_basis[pos] == E::ZERO {
                        gf2_basis[pos] = v;
                        gf2_rank += 1;
                        if gf2_rank == E::BITS {
                            return E::BITS;
                        }
                        break;
                    }
                    v ^= gf2_basis[pos];
                }
            }
        }
        gf2_rank
    }

    fn check<E: ChallengeField>(label: &str, plan: UniformPlan, expected_attempt: usize) {
        let f0 = plan.f0();
        let rb = plan.row_bits();
        let s = plan.pad_bits;
        let bv = plan.params.bit_vars;
        let wv = plan.params.word_vars;
        let n_words = 1usize << wv;
        assert_eq!(bv, 6 + rb + f0, "{label}: bit_vars = 6 + row_bits + f0");

        // 1. Exact index bijection & code_point permutation matching UniformShippedBridge.{tableIndex,codeIndex,codePointList}.
        for c in 0..n_words {
            let lean_ti = ((c & ((1 << f0) - 1)) << rb) | (c >> f0);
            assert_eq!(plan.table_index(c), lean_ti, "{label}: table_index({c})");
            assert_eq!(plan.code_index(lean_ti), c, "{label}: code_index(table_index({c}))");
        }

        let mut rng = SplitMix64::new(0x51a8_1280 ^ bv as u64);
        let subs = plan.params.subspaces(wv + 1);
        let mut table: Vec<u64> = (0..n_words).map(|_| rng.next_u64()).collect();
        let mut rng_fill = SplitMix64::new(0xface_b00c ^ bv as u64);
        for i in 0..n_words {
            if plan.is_uniform(i) {
                table[i] = rng_fill.next_u64();
            }
        }
        let code_words: Vec<u64> = (0..n_words).map(|c| table[plan.table_index(c)]).collect();
        let (comm, state) = commit(&plan.params, &code_words);
        let bound = BoundStatement::new(&plan.params, &comm);
        let make_t = || {
            let mut t = BinTranscript::new(b"shipped-bridge-byte-check");
            t.absorb_words(b"params", &plan.params.descriptor_words());
            t.absorb_digest(b"root", &comm.root);
            t
        };

        // Pin the seeded retry sequence. The tight 18/c row has a square pad
        // matrix, and its first draw leaves the caller's transcript untouched.
        let mut chosen = None;
        for attempt in 1..=expected_attempt {
            let z: Vec<E> = (0..bv).map(|_| rand_at(&mut rng)).collect();
            let lean_code_pt: Vec<E> = [&z[..6], &z[6 + rb..], &z[6..6 + rb]].concat();
            assert_eq!(plan.code_point(&z), lean_code_pt, "{label}: code_point matches codePointList");
            let claim = (z.clone(), crate::poly::mle_eval_bits(&table, &z));
            let mut t_coins = make_t();
            let (proof2, coins) = plan
                .open_bound_with_coins(&bound, &state, core::slice::from_ref(&claim), None, &mut t_coins)
                .expect("open_bound_with_coins (general_position)");
            let lean_rk = lean_pad_row_rank(&plan, &subs, &z, &coins.queries);
            let mut t_open = make_t();
            match plan.open_hidden_batch_encoded(&bound, &state, &claim, None, FiberWire::Full, &mut t_open) {
                Ok(proof) => {
                    assert_eq!(lean_rk, E::BITS, "{label}: accepted attempt {attempt} must have full binary rank");
                    assert_eq!(attempt, expected_attempt, "{label}: seeded retry sequence changed");
                    assert_eq!(t_open.challenge_ext(), t_coins.challenge_ext(), "{label}: accepted transcript");
                    chosen = Some((attempt, z, lean_code_pt, claim, proof, proof2, coins));
                    break;
                }
                Err(UniformError::GeneralPosition) => {
                    assert!(attempt < expected_attempt, "{label}: unexpected rejection on attempt {attempt}");
                    assert_eq!(t_open.challenge_ext(), make_t().challenge_ext(), "{label}: refused transcript");
                    assert!(lean_rk < E::BITS, "{label}: rejected attempt {attempt} must have deficient binary rank (got {lean_rk})");
                }
                Err(e) => panic!("{label}: unexpected error {e:?}"),
            }
        }
        let (attempt, z, lean_code_pt, claim, proof, proof2, coins) =
            chosen.expect("shipped plan must open on the expected attempt");
        println!("{label}: opened on attempt {attempt}, Lean padRowMatrix rank = {}", E::BITS);

        let mut t_ver = make_t();
        plan.verify_bound_encoded(&bound, &comm, core::slice::from_ref(&claim), None, &proof, FiberWire::Full, &mut t_ver)
            .expect("shipped plan verifies under verify_bound_encoded");
        assert_eq!(proof.to_bytes(), proof2.to_bytes(), "{label}: open_hidden_batch_encoded wire bytes match open_bound_with_coins");

        // 2a. Exact `shippedLaneEval` byte match (`codeWord` evaluated at `codePointList[6..]`).
        let eq_hi = crate::poly::eq_table(&lean_code_pt[6..]);
        let mut lean_lanes = [E::ZERO; 64];
        for (c, &w) in code_words.iter().enumerate() {
            let mut bits = w;
            let ec = eq_hi[c];
            while bits != 0 {
                let u = bits.trailing_zeros() as usize;
                lean_lanes[u] ^= ec;
                bits &= bits - 1;
            }
        }
        assert_eq!(proof.lane_evals.len(), 1);
        assert_eq!(proof.lane_evals[0], lean_lanes, "{label}: lane_evals matches Lean shippedLaneEval");

        // 2b. Exact `shippedRounds` (`stage_rounds_transpose`) byte match against `proof.sumcheck[..f0]` & `proof.fold_terms[..f0]`.
        let mut coeffs: Vec<GF2_64> = code_words.iter().map(|&w| GF2_64(w)).collect();
        crate::poly::mobius_layers(&mut coeffs, 1);
        let phi = PhiLut::<E>::new(&powers_alpha(coins.ring_alpha));
        let monos = vec![(StreamingEq::new_monomial(&lean_code_pt[6..]), E::ONE)];
        let (weight, _) = first_round(&vec![GF2_64::ZERO; coeffs.len()], &monos, &phi, &subs.times_y_scales(1, wv - 1), None);
        let functionals = uniform::stage_rounds_transpose(weight, &coins.folds[..f0], &subs, coeffs.len(), |i| i);
        assert_eq!(functionals.len(), 4 * f0);
        for t in 0..f0 {
            let c0 = E::dot_gf64(&functionals[4 * t], &coeffs);
            let c2 = E::dot_gf64(&functionals[4 * t + 1], &coeffs);
            let e0 = E::dot_gf64(&functionals[4 * t + 2], &coeffs);
            let e1 = E::dot_gf64(&functionals[4 * t + 3], &coeffs);
            assert_eq!(proof.sumcheck[t], [c0, c2], "{label}: sumcheck[{t}] matches shippedRounds");
            assert_eq!(proof.fold_terms[t], [e0, e1], "{label}: fold_terms[{t}] matches shippedRounds");
        }

        // 2c. `general_position` passes on the exact code-order claim.
        let code_claim = (lean_code_pt.clone(), claim.1);
        assert!(plan.general_position(&[code_claim], None, &coins), "{label}: general_position holds");

        // 3. Negative teeth matching UniformShippedBridge.{tooth_hiNe, tooth_boolean_zero_low_point, tooth_topNe}.
        let mut z_hi = z.clone();
        z_hi[6 + s] = E::ONE;
        assert_eq!(lean_pad_row_rank(&plan, &subs, &z_hi, &coins.queries), 0);
        let bad_hi = (z_hi.clone(), crate::poly::mle_eval_bits(&table, &z_hi));
        assert_eq!(
            plan.open_hidden_batch_encoded(&bound, &state, &bad_hi, None, FiberWire::Full, &mut make_t()),
            Err(UniformError::GeneralPosition),
            "{label}: tooth 1 (hiNe violated) must reject"
        );

        let mut z_low = z.clone();
        for x in &mut z_low[..6 + s] {
            *x = E::ZERO;
        }
        assert!(lean_pad_row_rank(&plan, &subs, &z_low, &coins.queries) <= 1);
        let bad_low = (z_low.clone(), crate::poly::mle_eval_bits(&table, &z_low));
        assert_eq!(
            plan.open_hidden_batch_encoded(&bound, &state, &bad_low, None, FiberWire::Full, &mut make_t()),
            Err(UniformError::GeneralPosition),
            "{label}: tooth 2 (Boolean zero low point collapses padEval) must reject"
        );

        let top = 6 + rb + plan.uniform_rows.trailing_zeros() as usize;
        let mut z_top = z.clone();
        z_top[top] = E::ZERO;
        let bad_top = (z_top.clone(), crate::poly::mle_eval_bits(&table, &z_top));
        assert_eq!(
            plan.open_hidden_batch_encoded(&bound, &state, &bad_top, None, FiberWire::Full, &mut make_t()),
            Err(UniformError::GeneralPosition),
            "{label}: tooth 3 (topNe violated) must reject"
        );
    }

    check::<BinExt>("for_slab_128(19, Qrom128)", UniformPlan::for_slab_128(19, BinTarget::Qrom128).unwrap(), 1);
    check::<BinExt>("for_slab_128(18, Classical128)", UniformPlan::for_slab_128(18, BinTarget::Classical128).unwrap(), 2);
    for plan in machine_spend_plans() {
        // Include the word-claim weight used by the slab, on the bank's first 64 free words.
        let mut rng = SplitMix64::new(0x9001_5e3d ^ plan.f0() as u64);
        let (claims, words, coins) = random_opening_at::<BinExt192>(&plan, 1, true, plan.params.queries, &mut rng);
        assert!(plan.general_position(&claims, words.as_ref(), &coins));
        check::<BinExt192>(&format!("Pool5Spend Common128 Chain f0={}", plan.f0()), plan, 1);
    }
}

/// Measurement of `general_position` and `pad_row_rank` retry rates and runtimes across shipped plans
/// (`for_slab_128` 18/c, 19/c, 19/q, 20/q, plus shipped `Everyday80` and `Qrom128` hiding rows).
#[test]
#[ignore = "a measurement; run by name"]
fn measure_shipped_plan_coin_checks_and_retries() {
    use uniform::UniformPlan;
    use crate::pcs_plan::{Destination, hiding_plans};

    let trials = env_or("SHIPPED_TRIALS", 10);
    let mut plans: Vec<(String, UniformPlan)> = vec![
        ("for_slab_128(18, Classical128)".into(), UniformPlan::for_slab_128(18, BinTarget::Classical128).unwrap()),
        ("for_slab_128(19, Classical128)".into(), UniformPlan::for_slab_128(19, BinTarget::Classical128).unwrap()),
        ("for_slab_128(19, Qrom128)".into(), UniformPlan::for_slab_128(19, BinTarget::Qrom128).unwrap()),
        ("for_slab_128(20, Qrom128)".into(), UniformPlan::for_slab_128(20, BinTarget::Qrom128).unwrap()),
    ];
    for &(label, bv, target, dest, want_f0) in &[
        ("FlowAdmit Everyday80 Chain (bv=24, f0=6)", 24usize, BinTarget::Everyday80, Destination::Chain, 6usize),
        ("FlowAdmit Standard128 Qrom128 (bv=24, f0=6)", 24, BinTarget::Qrom128, Destination::Chain, 6),
        ("Pool5Spend Everyday80 Offchain (bv=22, f0=6)", 22, BinTarget::Everyday80, Destination::Offchain, 6),
        ("Pool5Spend Everyday80 Offchain (bv=23, f0=6)", 23, BinTarget::Everyday80, Destination::Offchain, 6),
        ("Pool5Spend Standard128 Qrom128 (bv=22, f0=6)", 22, BinTarget::Qrom128, Destination::Offchain, 6),
        ("Pool5Spend Standard128 Qrom128 (bv=23, f0=6)", 23, BinTarget::Qrom128, Destination::Offchain, 6),
    ] {
        if let Some(row) = hiding_plans(bv, target, dest).find(|r| r.folds.first().copied() == Some(want_f0)) {
            let params = BinPcsParams::new_with_schedule(
                row.bit_vars, row.log_inv_rate, row.folds.to_vec(), row.final_vars, row.target, row.pow_bits,
            ).unwrap();
            if let Ok(plan) = UniformPlan::from_params(params, uniform::MIN_UNIFORM_ROWS_128) {
                plans.push((label.into(), plan));
            }
        }
    }

    for (label, plan) in plans {
        let mut rng = SplitMix64::new(0x9001_5e3d ^ (plan.params.bit_vars as u64) ^ ((plan.params.queries as u64) << 16));
        let subs = plan.params.subspaces(plan.params.word_vars + 1);
        let mut gp_times = Vec::with_capacity(trials);
        let mut pr_times = Vec::with_capacity(trials);
        let mut gp_fails = 0usize;
        let mut pr_fails = 0usize;
        for _ in 0..trials {
            let (claims, words, coins) = random_opening(&plan, 1, true, plan.params.queries, &mut rng);
            let t0 = std::time::Instant::now();
            let ok = plan.general_position(&claims, words.as_ref(), &coins);
            gp_times.push(t0.elapsed().as_secs_f64() * 1e3);
            if !ok {
                gp_fails += 1;
            }
            // Measure `pad_row_rank` (exact same algorithm as `UniformPlan::pad_row_rank`).
            let t1 = std::time::Instant::now();
            let z_tab: Vec<BinExt> = (0..plan.params.bit_vars).map(|_| rand_ext(&mut rng)).collect();
            let s = plan.pad_bits;
            let len = 1usize << s;
            let mut mat = vec![vec![GF2_64::ZERO; len]; coins.queries.len()];
            for (i, &o) in coins.queries.iter().enumerate() {
                mat[i][0] = GF2_64::ONE;
                for t in 0..s {
                    let y = subs.point(plan.f0() + t, o >> t);
                    for j in 0..1usize << t {
                        let hi = mat[i][j] * y;
                        mat[i][j + (1 << t)] = hi;
                        mat[i][j] ^= hi;
                    }
                }
            }
            let mut pivs = Vec::new();
            let mut r = 0usize;
            for c in 0..len {
                if let Some(p) = (r..coins.queries.len()).find(|&ri| mat[ri][c] != GF2_64::ZERO) {
                    mat.swap(r, p);
                    let inv = mat[r][c].inverse();
                    for j in c..len {
                        mat[r][j] *= inv;
                    }
                    for ri in (r + 1)..coins.queries.len() {
                        if mat[ri][c] != GF2_64::ZERO {
                            let f = mat[ri][c];
                            for j in c..len {
                                let v = mat[r][j] * f;
                                mat[ri][j] ^= v;
                            }
                        }
                    }
                    pivs.push(c);
                    r += 1;
                }
            }
            let mut is_piv = vec![false; len];
            for &c in &pivs {
                is_piv[c] = true;
            }
            let eq_lo = crate::poly::eq_table(&z_tab[..6]);
            let eq_hi = crate::poly::eq_table(&z_tab[6..6 + s]);
            let mut basis = [BinExt::ZERO; 320];
            let mut rank = 0usize;
            let mut k = vec![GF2_64::ZERO; len];
            let mut lane_acc = [BinExt::ZERO; 64];
            'rank: for free in (0..len).filter(|&c| !is_piv[c]) {
                k.fill(GF2_64::ZERO);
                k[free] = GF2_64::ONE;
                for (row_i, &pc) in pivs.iter().enumerate().rev() {
                    let mut acc = mat[row_i][free];
                    for &lpc in &pivs[row_i + 1..] {
                        if mat[row_i][lpc] != GF2_64::ZERO && k[lpc] != GF2_64::ZERO {
                            acc ^= mat[row_i][lpc] * k[lpc];
                        }
                    }
                    k[pc] = acc;
                }
                for bit in 0..64u32 {
                    let scale = GF2_64(1u64 << bit);
                    lane_acc.fill(BinExt::ZERO);
                    for (y, &x) in k.iter().enumerate() {
                        if x != GF2_64::ZERO {
                            let mut w = (x * scale).0;
                            let ey = eq_hi[y];
                            while w != 0 {
                                lane_acc[w.trailing_zeros() as usize] ^= ey;
                                w &= w - 1;
                            }
                        }
                    }
                    let mut v = BinExt::ZERO;
                    for b in 0..64 {
                        if lane_acc[b] != BinExt::ZERO {
                            v ^= lane_acc[b] * eq_lo[b];
                        }
                    }
                    while let Some(pos) = v.words().iter().enumerate().find_map(|(i, w)| {
                        (w.0 != 0).then(|| i * 64 + w.0.trailing_zeros() as usize)
                    }) {
                        if basis[pos] == BinExt::ZERO {
                            basis[pos] = v;
                            rank += 1;
                            if rank == 320 {
                                break 'rank;
                            }
                            break;
                        }
                        v ^= basis[pos];
                    }
                }
            }
            pr_times.push(t1.elapsed().as_secs_f64() * 1e3);
            if rank != 320 {
                pr_fails += 1;
            }
        }
        gp_times.sort_by(|a, b| a.total_cmp(b));
        pr_times.sort_by(|a, b| a.total_cmp(b));
        println!(
            "MEASURE {label}: bv={} f0={} rb={} s={} q={} spare={} gp_fails={gp_fails}/{trials} gp_ms(min/med/max)={:.2}/{:.2}/{:.2} pad_rank_fails={pr_fails}/{trials} pad_rank_ms(min/med/max)={:.2}/{:.2}/{:.2}",
            plan.params.bit_vars, plan.f0(), plan.row_bits(), plan.pad_bits, plan.params.queries,
            (1usize << plan.pad_bits) - plan.params.queries,
            gp_times[0], gp_times[gp_times.len() / 2], gp_times[gp_times.len() - 1],
            pr_times[0], pr_times[pr_times.len() / 2], pr_times[pr_times.len() - 1],
        );
        assert_eq!(gp_fails, 0, "{label}: unexpected general_position failure");
        if (1usize << plan.pad_bits) - plan.params.queries > 5 {
            assert_eq!(pr_fails, 0, "{label}: unexpected pad_row_rank failure with excess columns");
        }
    }
}
