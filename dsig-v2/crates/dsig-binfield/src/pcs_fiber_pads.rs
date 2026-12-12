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
        GF2_64(idx as u64 | if domain == Domain::Coset { 1 << self.d0() } else { 0 })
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
/// coefficients, then the high one). The body is [`open_pre_and_post`]'s, on its own functions.
fn algebra(sh: &Shape, subs: &Subspaces, coins: &Coins, table: &[u64]) -> ([BinExt; 64], Vec<[BinExt; 4]>, Vec<BinExt>) {
    let mut coeffs: Vec<GF2_64> = table.iter().map(|&w| GF2_64(w)).collect();
    mobius_gf64(&mut coeffs);
    let z_hi = &coins.z[6..];
    let lanes = lane_evals_by(1 << sh.k, 1, |c| coeffs[c].0, &StreamingEq::new_monomial(z_hi))[0];
    let phi = PhiLut::new(&powers_alpha(coins.ring_alpha));
    let monos = vec![(StreamingEq::new_monomial(z_hi), BinExt::ONE)];
    let scales_at = |step: usize| subs.times_y_scales(step + 1, sh.k - step - 1);
    let mut scales = scales_at(0);
    let (mut w_table, mut msg) = first_round(&coeffs, &monos, &phi, &scales);
    let mut p_cur: Vec<BinExt> = Vec::new();
    let mut high = BinExt::ZERO;
    let mut rounds = Vec::with_capacity(sh.f0);
    for (step, &(alpha, beta)) in coins.folds.iter().enumerate() {
        let m = sh.k - step - 1;
        let (c, e) = msg;
        rounds.push([c[0], c[1], e[0], e[1]]);
        let top = if step == 0 { BinExt::from_gf64(coeffs[coeffs.len() - 1]) } else { p_cur[p_cur.len() - 1] };
        high ^= beta * top.mul_gf64(scales[m]);
        let next_scales = (step + 1 < sh.f0).then(|| scales_at(step + 1));
        let next = match &next_scales {
            Some(next_scales) => NextRound::Fold(next_scales),
            None => NextRound::Tail,
        };
        (p_cur, w_table, msg) = if step == 0 {
            fold_round(&coeffs[..], &w_table, alpha, Some((beta, &scales[..])), next)
        } else {
            fold_round(&p_cur[..], &w_table, alpha, Some((beta, &scales[..])), next)
        };
        if let Some(next_scales) = next_scales {
            scales = next_scales;
        }
    }
    p_cur.push(high);
    (lanes, rounds, p_cur)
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

/// Forward elimination of `rows` on their first `n` columns; the pivot column of each leading row.
fn eliminate(rows: &mut [Vec<GF2_64>], n: usize) -> Vec<usize> {
    let mut pivots = Vec::new();
    for c in 0..n {
        let r = pivots.len();
        if r == rows.len() {
            break;
        }
        let Some(p) = (r..rows.len()).find(|&i| rows[i][c] != GF2_64::ZERO) else { continue };
        rows.swap(r, p);
        let inv = rows[r][c].inverse();
        rows[r][c..].iter_mut().for_each(|v| *v = *v * inv);
        let (head, tail) = rows.split_at_mut(r + 1);
        let lead = &head[r];
        for row in tail.iter_mut() {
            let f = row[c];
            if f != GF2_64::ZERO {
                row[c..].iter_mut().zip(&lead[c..]).for_each(|(a, &b)| *a ^= f * b);
            }
        }
        pivots.push(c);
    }
    pivots
}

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
/// polynomial, and [`symbol_weights`] gives the opened fibers.
#[test]
fn the_model_is_the_opening() {
    let sh = Shape { k: 10, log_inv_rate: 2, f0: 4, s: 3 };
    let params = BinPcsParams::new_with_schedule(sh.k + 6, sh.log_inv_rate, vec![sh.f0], sh.k - sh.f0, BinTarget::Classical128, 0).unwrap();
    let mut rng = SplitMix64::new(0x51be);
    let table: Vec<u64> = (0..1 << sh.k).map(|_| rng.next_u64()).collect();
    let z: Vec<BinExt> = (0..sh.k + 6).map(|_| rand_ext(&mut rng)).collect();
    let claims = vec![(z.clone(), crate::poly::mle_eval_bits(&table, &z))];
    let (commitment, state) = commit(&params, &table);
    let proof = open(&params, &state, &claims, &mut BinTranscript::new(b"fiber-pads")).unwrap();
    verify(&params, &commitment, &claims, &proof, &mut BinTranscript::new(b"fiber-pads")).unwrap();

    // The verifier's coins and query positions, by its own transcript steps.
    let mut t = BinTranscript::new(b"fiber-pads");
    bind_pcs_statement(&params, &commitment, &claims, &mut t).unwrap();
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
    let symbols = view(&sh, &subs, &coins, &fiber_weights(&sh, &subs, Domain::Subspace, &queries), FIBERS, &table);
    assert_eq!(symbols, proof.openings[0].base_fibers);
    assert!(queries.iter().any(|&q| q < sh.message_columns()), "this proof opens inside the message subspace");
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
