//! The sum-check of an opening a cycle key verifies: of one table
//! ([`compile_into`]), or of several tables opened together
//! ([`compile_pool`], `dsig_binfield::pcs::forest`). Boundary: the
//! evaluation point and value of each table, supplied by the unified
//! argument of its child's prefix verifier.
use super::pieces::Rows;
use super::transcript::{Ports, origin};
use crate::gadgets::{FinalMleTree, extract_ring_frob_factors};
use crate::structured::{LinkRangeRule, RowBinExtRegion as Region};
use crate::unified::UnifiedStepSpec;
use crate::lean_piece::{FOREST_HEAD, OPENING_ROUNDS, Template, install_with};
use dsig_binfield::{
    BinExt as E, GF2_64,
    pcs::{RingFrobCoeffs, powers_alpha},
};
use dsig_slab::{Layout, SegId};

const SIGMA: usize = 576;
const POINT: usize = 650 * 8;
pub(super) const POINT_WORD: usize = POINT * 8;
pub(super) const VALUE_WORD: usize = (POINT + 29) * 8;
const SCRATCH: usize = POINT + 30;
// One opening of several tables, in the first table's data segment: the
// cells that receive the other tables' sigmas, every table's weight and
// the claim after the last round, then the cells
// `Dsig.Sheetpan.Forest.head` defines. They lie above the scalar rows.
const PORT_SIGMA: usize = 14 * 512;
const PORT_WEIGHT: usize = PORT_SIGMA + 16;
const PORT_END: usize = PORT_WEIGHT + 15;
const HEAD: usize = PORT_END + 1;
// Short tails fit between the high coefficient and the transcript state.
// Consume the original low coefficients directly at the absorb source.
const SHORT: FinalMleTree<9> = FinalMleTree {
    coeffs_base: 0,
    // Leave 1,024 contiguous slots for the full degree-512 FFT.
    fold_base: 2 * FinalMleTree::<9>::COEFF_LANES,
};

fn link(
    spec: &mut UnifiedStepSpec,
    a: SegId,
    aw: usize,
    sa: usize,
    b: SegId,
    bw: usize,
    sb: usize,
    n: usize,
) {
    spec.link_ranges.push(LinkRangeRule {
        src_seg: a,
        src_word_base: aw,
        src_stride_log: sa,
        dst_seg: b,
        dst_word_base: bw,
        dst_stride_log: sb,
        count: n,
        word_pairs: (0..5).map(|i| (i, i)).collect(),
    });
}

// The cell of a table's sigma in its data segment.
const SIGMA_OUT: usize = (SIGMA + 63) * 8 + 6;

// The 64 lanes at word `lanes` of `data`, transposed on `tape` into the 320
// packed words, which go to the 64 lanes from word `out` of `data`. Each
// butterfly swaps the high half of one word and low half of the other, as
// the rows of `Dsig.Sheetpan.Sigma.transposeRows` check.
fn transpose(layout: &Layout, tape: SegId, data: SegId, lanes: usize, out: usize, words: &mut [u64]) {
    let base = layout.word_range(tape).start;
    let source = layout.word_range(data).start;
    for i in 0..64 {
        let from = source + lanes + i * 8;
        words.copy_within(from..from + 5, base + i * 32);
    }
    for (s, sh) in [32u8, 16, 8, 4, 2, 1].into_iter().enumerate() {
        let a = s * 64;
        let mask = u64::MAX / ((1u64 << sh) + 1);
        for j in 0..5 {
            for i in 0..32 {
                let from = base + (a + i) * 32 + j;
                let to = base + (a + 64 + 2 * i) * 32 + j;
                let (l, r) = (words[from], words[from + 32 * 32]);
                let d = ((l >> sh) ^ r) & mask;
                words[from + 5] = d;
                words[to] = l ^ (d << sh);
                words[to + 32] = r ^ d;
            }
        }
    }
    for i in 0..64 {
        let from = base + (6 * 64 + i) * 32;
        let to = source + out + i * 64;
        words.copy_within(from..from + 5, to);
        words[to + 5..to + 8].fill(0);
    }
}

fn read(w: &[u64], i: usize) -> E {
    Region::read_slot(w, 0, i, 0)
}

// The dimensions the cycle keys open at: a 27- or 28-variable table whose
// opening ends in a nine-variable final polynomial. Returns the number of
// word variables, the rounds of the sum-check.
fn shape(layout: &Layout, seg: SegId, t: &Ports, dim: usize) -> Result<usize, String> {
    if !matches!((dim, t.folds.len()), (28, 13) | (27, 12)) {
        return Err("unsupported opening dimensions".into());
    }
    if !(22..=23).contains(&layout.segment(seg).vars)
        || layout.segment(t.seg).vars != 22
        || layout.segment(t.tape).vars != 20
        || seg == t.seg
        || seg == t.tape
        || t.final_word != 0
    {
        return Err("opening sumcheck layout".into());
    }
    Ok(dim - 6)
}

// The claim of one table: its 64 lane evaluations at word `lanes` of
// `data`, transposed on `tape` into the 320 binary coefficients, and sigma
// of them at alpha, left in the cell `SIGMA_OUT` of `data`. Alpha is read
// at word `alpha.1` of the segment `alpha.0`. Every slot of `data` from the
// lane of word `eta` on has a canonical tail. With `high`, the lane of the
// final polynomial's high coefficient, the final coefficients below it
// have canonical tails too. The rows are `Dsig.Sheetpan.Sigma.sigma`
// (`PanZk.Zkvm.CycleSigma.table_sigma`). The words and cells of `data` are named as in
// a whole data segment: `data` holds them `origin(data)` words lower.
#[allow(clippy::too_many_arguments)]
fn claim(
    layout: &Layout,
    tape: SegId,
    data: SegId,
    lanes: usize,
    eta: usize,
    alpha: (SegId, usize),
    high: Option<usize>,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let o = origin(layout, data)?;
    if high.is_some() && o != 0 {
        return Err("final coefficients outside a whole data segment".into());
    }
    transpose(layout, tape, data, lanes - o, SIGMA * 64 + 56 - o, words);
    let ps = [
        layout.segment(data).vars - 12,
        lanes - o,
        SIGMA - o / 64,
        (eta - o) / 64,
        alpha.1,
        usize::from(high.is_some()),
        high.unwrap_or(0),
    ];
    Rows::Sigma.install(&ps, layout, &[data, tape, alpha.0], words, spec)
}

// The scalar rows of one table in `data`: its claim point and value at
// the cells from `POINT` (its pins), and `Dsig.Sheetpan.Opening.rounds`
// from the cell `SCRATCH`: the fold of its lane evaluations at word
// `lanes` over the point's six low coordinates, checked against the value
// (`OpeningSound.lanes_value`). With `chain`, the template also runs the
// rounds of the opening whose stream is `chain.0`, recorded in `data`, from
// the claim in cell `chain.1` (`OpeningSound.rounds_claim`), and the ring
// coefficients at its alpha follow its cells: returns the cell of the
// claim after the last round and the cell of the first ring coefficient.
// The words and cells are named as in a whole data segment: `data` holds
// them `origin(data)` words lower, and a chain is in a whole one.
#[allow(clippy::too_many_arguments)]
fn arena(
    layout: &Layout,
    data: SegId,
    lanes: usize,
    point: &[E],
    value: E,
    chain: Option<(&Ports, usize)>,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<Option<(usize, usize)>, String> {
    static ROUNDS: std::sync::OnceLock<Result<Template, String>> = std::sync::OnceLock::new();
    let o = origin(layout, data)? / 8;
    if o != 0 && chain.is_some() {
        return Err("opening rounds outside a whole data segment".into());
    }
    let (first, result, base) = (POINT - o, VALUE_WORD / 8 - o, SCRATCH - o);
    let d = layout.word_range(data);
    // Keep the value port fixed across schedules. The two vacant slots
    // on the shorter path are neither pinned nor read by any equation.
    for slot in (first..first + point.len()).chain([result]) {
        spec.dynamic_positions
            .extend(d.start + 8 * slot..d.start + 8 * slot + 5);
    }
    for (i, &v) in point.iter().enumerate() {
        Region::write_slot(&mut words[d.clone()], 0, first + i, 0, v);
    }
    Region::write_slot(&mut words[d.clone()], 0, result, 0, value);
    let lane_vars = layout.segment(data).vars - 18;
    let (n, f, start) = chain.map_or((0, 0, 0), |(t, start)| (point.len() - 6, t.folds.len(), start));
    let mut params = vec![lane_vars, n, f, base, lanes / 8 - o, first, result, start];
    if let Some((t, _)) = chain {
        for i in 0..n {
            params.extend([t.round_word / 8 + 8 * i, t.round_word / 8 + 8 * i + 1, t.alpha_word / 8 + 8 * i]);
        }
        for i in 0..f.min(n) {
            params.extend([t.round_word / 8 + 8 * i + 2, t.round_word / 8 + 8 * i + 3, t.beta_word / 8 + i]);
        }
    }
    let params: Vec<u64> = params.into_iter().map(|x| x as u64).collect();
    install_with(&ROUNDS, OPENING_ROUNDS, &params, layout, &[data], words, spec)?;
    let Some((t, _)) = chain else {
        return Ok(None);
    };
    // `Dsig.Sheetpan.Opening.claimOut` and `ownCells`.
    let end = base + 62 + 2 * n;
    let own = base + 63 + 2 * n + 2 * f.min(n);
    let coeff = ring_coeffs(layout, data, t.start_word / 8, own, words, spec)?;
    Ok(Some((end, coeff)))
}

// The value of the final polynomial at the last nine coins of the stream
// `t`: the short tree over its low coefficients, in the data segment, by
// `Dsig.Sheetpan.FinalValue.value` (`FinalValueSound.value_sound`).
fn final_value(
    layout: &Layout,
    t: &Ports,
    word_vars: usize,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let folds = t.folds.len();
    if word_vars - folds != FinalMleTree::<9>::FINAL_VARS {
        return Err("opening final polynomial".into());
    }
    let ps = [10, SHORT.coeffs_base, SHORT.fold_base, t.alpha_word + 64 * folds];
    Rows::FinalValue.install(&ps, layout, &[t.seg], words, spec)
}

/// The sum-check of one opening of one table: the claim of its lanes, the
/// rounds, the final polynomial's value and the weight at the coins, whose
/// product is the last claim. `seg` holds the weight.
pub fn compile_into(
    layout: &Layout,
    seg: SegId,
    t: &Ports,
    point: &[E],
    value: E,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    // Fold counts are checked against registered parameters by the
    // transcript compiler. Six low coordinates select ring lanes.
    if words.len() != layout.words() {
        return Err("opening sumcheck layout".into());
    }
    let word_vars = shape(layout, seg, t, point.len())?;
    let high = 1 << (word_vars - t.folds.len() - 3);
    claim(
        layout,
        t.tape,
        t.seg,
        t.lane_evals_word,
        t.eta_word,
        (t.seg, t.start_word),
        Some(high),
        words,
        spec,
    )?;
    let chain = Some((t, SIGMA_OUT));
    let (end, coeff) = arena(layout, t.seg, t.lane_evals_word, point, value, chain, words, spec)?
        .ok_or("opening rounds")?;
    final_value(layout, t, word_vars, words, spec)?;
    packed_weight(
        layout,
        seg,
        (t.seg, coeff),
        (t.seg, (POINT + 6) * 8),
        (t.seg, t.alpha_word),
        Some(end),
        word_vars,
        words,
        spec,
    )
}

/// One table of an opening of several: its tape, data and weight segments
/// and the claim its child's prefix verifier left. The first table's data
/// segment is a whole one; another's may be the upper half
/// (`transcript::origin`).
pub struct Table<'a> {
    pub tape: SegId,
    pub data: SegId,
    pub weight: SegId,
    pub point: &'a [E],
    pub value: E,
}

/// The sum-check of one opening of `2^k` tables, whose stream `t` is
/// recorded in the first table's data segment
/// (`transcript::record_pool`). Every table makes its own claim (its
/// lanes, sigma at the one alpha) and has its own weight at the one set of
/// coins. In the first table's data, `Dsig.Sheetpan.Forest.head` combines
/// them: the claim `sum_i gamma^i sigma_i`, the `k` rounds over the table
/// index, the index weights `e_i` and the check that the claim after
/// every round is the final polynomial's value times
/// `sum_i e_i gamma^i W_i` (`Dsig.Sheetpan.ForestSound.head_claim`,
/// `head_weights`, `head_check`). The rounds of the combined table follow
/// the index rounds as the rounds of one table follow its sigma. Returns
/// the cell of `e_0` in the first table's data; `e_i` is `i` cells on.
pub fn compile_pool(
    layout: &Layout,
    t: &Ports,
    tables: &[Table<'_>],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<usize, String> {
    let n = tables.len();
    let lead = tables.first().ok_or("an opening needs a table")?;
    if words.len() != layout.words()
        || !n.is_power_of_two()
        || !(2..=16).contains(&n)
        || lead.data != t.seg
        || lead.tape != t.tape
        || tables.iter().any(|x| x.point.len() != lead.point.len())
    {
        return Err("opening sumcheck layout".into());
    }
    let k = n.ilog2() as usize;
    let word_vars = shape(layout, lead.weight, t, lead.point.len())?;
    let mut origins = Vec::with_capacity(n);
    for x in tables {
        if layout.segment(x.tape).vars != 20
            || layout.segment(x.weight).vars != layout.segment(lead.weight).vars
        {
            return Err("opening sumcheck layout".into());
        }
        origins.push(origin(layout, x.data)?);
    }
    let alpha = (t.seg, t.start_word);
    let high = 1 << (word_vars - t.folds.len() - 3);
    for (i, x) in tables.iter().enumerate() {
        let high = (i == 0).then_some(high);
        claim(layout, x.tape, x.data, t.lane_evals_word, t.eta_word, alpha, high, words, spec)?;
    }
    // The other tables' sigmas, and every table's weight at the coins,
    // which its weight segment computes below and links here.
    let d = layout.word_range(t.seg);
    let coins: Vec<_> = (0..word_vars)
        .map(|i| read(&words[d.clone()], t.alpha_word / 8 + 8 * i))
        .collect();
    let frob = RingFrobCoeffs::new(&powers_alpha(read(&words[d.clone()], alpha.1 / 8)));
    for (i, x) in tables.iter().enumerate() {
        if i != 0 {
            let sigma = 8 * SIGMA_OUT - origins[i];
            let from = layout.word_range(x.data).start + sigma;
            words.copy_within(from..from + 5, d.start + 8 * (PORT_SIGMA + i));
            link(spec, x.data, sigma, 3, t.seg, 8 * (PORT_SIGMA + i), 3, 1);
        }
        let weight = frob.eval(&coins, &x.point[6..], E::ONE);
        Region::write_slot(&mut words[d.clone()], 0, PORT_WEIGHT + i, 0, weight);
    }
    let mut params = vec![
        k,
        t.gamma_word / 8,
        SHORT.out_loc().0 * 8,
        PORT_END,
        HEAD,
    ];
    for j in 0..k {
        let round = (t.index_word + 24 * j) / 8;
        params.extend([round, round + 1, round + 2]);
    }
    for i in 0..n {
        let sigma = if i == 0 { SIGMA_OUT } else { PORT_SIGMA + i };
        params.extend([sigma, PORT_WEIGHT + i]);
    }
    let params: Vec<u64> = params.into_iter().map(|x| x as u64).collect();
    Template::decode(FOREST_HEAD)?
        .piece(&params)?
        .install(layout, &[t.seg], words, spec)?;
    // `Dsig.Sheetpan.Forest.claimOut` and `weightOut`.
    let claim_k = HEAD + n + 2 * k - 2;
    let weights = HEAD + 2 * n + 2 * k - 3;

    let chain = Some((t, claim_k));
    let (end, coeff) =
        arena(layout, t.seg, t.lane_evals_word, lead.point, lead.value, chain, words, spec)?
            .ok_or("opening rounds")?;
    if coeff + 320 > PORT_SIGMA {
        return Err("opening scalar rows reach the table ports".into());
    }
    words.copy_within(d.start + 8 * end..d.start + 8 * end + 5, d.start + 8 * PORT_END);
    link(spec, t.seg, 8 * end, 3, t.seg, 8 * PORT_END, 3, 1);
    for x in &tables[1..] {
        arena(layout, x.data, t.lane_evals_word, x.point, x.value, None, words, spec)?;
    }
    final_value(layout, t, word_vars, words, spec)?;
    for (i, x) in tables.iter().enumerate() {
        packed_weight(
            layout,
            x.weight,
            (t.seg, coeff),
            (x.data, (POINT + 6) * 8 - origins[i]),
            (t.seg, t.alpha_word),
            None,
            word_vars,
            words,
            spec,
        )?;
        let out = 8 * weight_out(word_vars);
        let from = layout.word_range(x.weight).start + out;
        let to = d.start + 8 * (PORT_WEIGHT + i);
        if words[from..from + 5] != words[to..to + 5] {
            return Err("a table's weight differs from its native evaluation".into());
        }
        link(spec, x.weight, out, 3, t.seg, 8 * (PORT_WEIGHT + i), 3, 1);
    }
    Ok(weights)
}

// The weight of a table at the coins of an opening: the 320 trace-dual
// summands over the table's claim point and the coins. They occupy 16
// lanes of 20 exponents. Within a lane each row uses a fixed local
// Frobenius power. Across lanes a checked recurrence advances every
// coordinate by 20 powers. Each coordinate contributes 20 product rows
// and one recurrence row.
//
// `coeff` is the segment and cell of the first ring coefficient, `point`
// the segment and word of the first of the claim point's word coordinates
// (cell `POINT + 6` of a whole data segment), one cell apart, and `coins`
// the segment and word of the first coin.
// With `close`, the cell in the coins' segment of the claim after the last
// round, the product of the weight and the final polynomial's value
// (`SHORT`, in the same segment) is that claim. Without it the weight is
// left in the cell `weight_out(dim)` of `seg`.
//
// The rows are `Dsig.Sheetpan.Weight.weight`, whose weight is
// `BinPcsVerify.frobEval` (`WeightSound.weight_sound`, `weight_frobEval`).
#[allow(clippy::too_many_arguments)]
fn packed_weight(
    layout: &Layout,
    seg: SegId,
    coeff: (SegId, usize),
    point: (SegId, usize),
    coins: (SegId, usize),
    close: Option<usize>,
    dim: usize,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    let schedule = match dim {
        21 => 0,
        22 => 1,
        _ => return Err("unregistered opening dimension".into()),
    };
    if coeff.0 != coins.0 {
        return Err("ring coefficients and coins in two segments".into());
    }
    let ps = [
        layout.segment(seg).vars - 18,
        coeff.1,
        point.1,
        coins.1,
        usize::from(close.is_some()),
        close.unwrap_or(0),
        SHORT.out_loc().0 * 64,
        schedule,
    ];
    Rows::Weight.install(&ps, layout, &[seg, coins.0, point.0], words, spec)
}

// The last eight slots of each lane of a weight segment are reserved for
// the coins, and after them the terminal claim and polynomial value or
// the weight itself.
const fn global(i: usize) -> usize {
    (i / 8) * 512 + 504 + i % 8
}

// The cell of a table's weight in its weight segment, when the opening's
// last claim is checked elsewhere.
const fn weight_out(dim: usize) -> usize {
    global(dim)
}

// The 320 ring coefficients at the alpha of cell `alpha` of `data`, by the
// rows of `Dsig.Sheetpan.RingCoeffs.coefficients`
// (`RingCoeffsSound.coefficients_sound`) in the cells from `own` on: returns
// the cell of the first. The trace-dual sums and the inverses of their
// denominators are the prover's; the rows determine the sums.
fn ring_coeffs(
    layout: &Layout,
    data: SegId,
    alpha: usize,
    own: usize,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<usize, String> {
    let w = &mut words[layout.word_range(data)];
    let a = read(w, alpha);
    let (sums, _) = extract_ring_frob_factors(&powers_alpha(a));
    let mut x = E::from_gf64(GF2_64(2));
    for (i, sum) in sums.into_iter().enumerate() {
        let d = (a ^ x) * (x.square() ^ E::ONE);
        let inverse = if d == E::ZERO { d } else { d.inverse() };
        Region::write_slot(w, 0, own + 2 + 4 * i, 0, inverse);
        Region::write_slot(w, 0, own + 4 + 4 * i, 0, sum);
        x = x.square();
    }
    let ps = [layout.segment(data).vars - 18, alpha, own];
    Rows::RingCoeffs.install(&ps, layout, &[data], words, spec)?;
    Ok(own + 283)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_slab::Bits;

    #[test]
    fn packed_weight_matches_native_frobenius_sum() {
        check_packed::<22>();
        check_packed::<21>();
    }

    fn check_packed<const DIM: usize>() {
        let layout = Layout::new(&[("d", 22), ("m", 22)]).unwrap();
        let data = layout.id("d").unwrap();
        let mle = layout.id("m").unwrap();
        let mut words = vec![0; layout.words()];
        let mut rng = dsig_field::rng::SplitMix64::new(0x53465232);
        let mut sample = || E([(); 5].map(|_| GF2_64(rng.next_u64())));
        let coeff = dsig_binfield::pcs::RingFrobCoeffs::new(&powers_alpha(sample()));
        let z: [E; DIM] = core::array::from_fn(|_| sample());
        let r: [E; DIM] = core::array::from_fn(|_| sample());
        let result = sample();
        let target = coeff.eval(&r, &z, E::ONE) * result;
        let source = &mut words[layout.word_range(data)];
        for (i, &v) in coeff.coeffs().iter().enumerate() {
            Region::write_slot(source, 0, i, 0, v);
        }
        for j in 0..DIM {
            Region::write_slot(source, 0, POINT + 6 + j, 0, z[j]);
            Region::write_slot(source, 0, 400 + 8 * j, 0, r[j]);
        }
        Region::write_slot(source, 0, SHORT.out_loc().0 * 8, 0, result);
        Region::write_slot(source, 0, 320, 0, target);
        let mut spec = super::super::opening::empty();
        packed_weight(
            &layout,
            mle,
            (data, 0),
            (data, (POINT + 6) * 8),
            (data, 400 * 8),
            Some(320),
            DIM,
            &mut words,
            &mut spec,
        )
        .unwrap();
        spec.validate(&layout).unwrap();
        let check = |words: &[u64]| {
            spec.check_witness(
                &Bits {
                    layout: &layout,
                    words,
                },
                &[],
            )
        };
        check(&words).unwrap();
        assert_eq!(spec.binext_regions[0].rows.len(), DIM * 21 + 2);
        // Last exponent block: transported coefficient, advanced coordinate,
        // last product and lane sum. Also re-pin a bad target consistently.
        let sum = 20 + DIM * 21;
        for slot in [19, 20, sum - 1, sum] {
            let i = layout.word_range(mle).start + 8 * (15 * 512 + slot);
            words[i] ^= 1;
            assert!(check(&words).is_err());
            words[i] ^= 1;
        }
        words[layout.word_range(data).start + 8 * 320] ^= 1;
        words[layout.word_range(mle).start + 8 * (2 * 512 + 504 + DIM % 8)] ^= 1;
        assert!(check(&words).unwrap_err().contains("binext_region"));
    }

    #[test]
    fn folded_tails_match_native_monomial_evaluation() {
        fn check<const V: usize>(tree: FinalMleTree<V>) {
            let mut reg = Region::new(SegId(0), V - 1, 3);
            tree.emit_rows(&mut reg);
            let mut words = vec![0; reg.num_lanes() * 64];
            let mut rng = dsig_field::rng::SplitMix64::new(0x53465232);
            let mut sample = || E([(); 5].map(|_| GF2_64(rng.next_u64())));
            let mut coeffs: Vec<_> = (0..1 << V).map(|_| sample()).collect();
            let r: [E; V] = core::array::from_fn(|_| sample());
            let got = tree.fill(&mut words, &coeffs, &r);
            for j in 0..V {
                for block in coeffs.chunks_exact_mut(2 << j) {
                    let (lo, hi) = block.split_at_mut(1 << j);
                    for (x, &a) in hi.iter_mut().zip(lo.iter()) {
                        *x ^= a;
                    }
                }
            }
            assert_eq!(got, dsig_binfield::poly::mle_eval(&coeffs, &r));
            reg.check_witness(&words).unwrap();
            for (lane, slot) in [
                (tree.coeffs_base + FinalMleTree::<V>::COEFF_LANES - 1, 7),
                (tree.fold_base, 0),
                tree.r_hi_loc(V - 1),
                tree.out_loc(),
            ] {
                let pos = lane * 64 + slot * 8;
                words[pos] ^= 1;
                assert!(reg.check_witness(&words).is_err());
                words[pos] ^= 1;
            }
        }
        check(SHORT);
    }

    // Alpha a power of X makes one of the 64 denominators zero.
    #[test]
    fn ring_weight_at_vanishing_denominator() {
        let layout = Layout::new(&[("d", 22)]).unwrap();
        let data = layout.id("d").unwrap();
        for a in [E::from_gf64(GF2_64(2)), E([1, 2, 3, 4, 5].map(GF2_64))] {
            let mut words = vec![0; layout.words()];
            Region::write_slot(&mut words, 0, 7, 0, a);
            let mut spec = super::super::opening::empty();
            let start = ring_coeffs(&layout, data, 7, 20, &mut words, &mut spec).unwrap();
            let coeff: [E; 320] = core::array::from_fn(|i| read(&words, start + i));
            assert_eq!(&coeff, RingFrobCoeffs::<E>::new(&powers_alpha(a)).coeffs());
            let check = |words: &[u64]| {
                spec.check_witness(
                    &Bits {
                        layout: &layout,
                        words,
                    },
                    &[],
                )
            };
            check(&words).unwrap();
            // The dual sum at the vanishing denominator, one elsewhere, a
            // product and the last coefficient.
            for at in [20 + 4, 20 + 4 + 4 * 63, 20 + 258, start + 319] {
                words[8 * at] ^= 1;
                assert!(check(&words).is_err(), "unbound cell {at}");
                words[8 * at] ^= 1;
            }
        }
    }
    // One opening of two tables. With consistent claims, round messages
    // and final polynomial, every row and link `compile_pool` registers
    // holds on the table it assigns: the head's claim after the index
    // round, the index weights, each table's weight against its native
    // evaluation and the final check. It no longer holds when a table's
    // sigma, weight or lanes, or the batching coin, changes.
    #[test]
    fn pooled_sumcheck_holds_on_a_consistent_opening_of_two_tables() {
        use dsig_slab::Bits;
        // The second table's data segment is the upper half of a whole one.
        let layout = Layout::new(&[
            ("t", 20),
            ("d", 22),
            ("m", 22),
            ("t1", 20),
            ("d1", 21),
            ("m1", 22),
        ])
        .unwrap();
        let id = |name: &str| layout.id(name).unwrap();
        let (data, other) = (id("d"), id("d1"));
        let mut rng = dsig_field::rng::SplitMix64::new(0x706f_6f6c);
        let mut sample = || E([(); 5].map(|_| GF2_64(rng.next_u64())));
        let t = Ports::at(id("t"), data, 13);
        // What the stream would have left: every table's lanes, and in the
        // first table's data the coins and the messages of 22 rounds.
        let mut base = vec![0u64; layout.words()];
        let mut lanes = vec![];
        let half = origin(&layout, other).unwrap();
        assert_eq!((origin(&layout, data).unwrap(), half), (0, 1 << 15));
        for (seg, o) in [(data, 0), (other, half)] {
            let row: Vec<E> = (0..64).map(|_| sample()).collect();
            let w = &mut base[layout.word_range(seg)];
            for (i, &v) in row.iter().enumerate() {
                Region::write_slot(w, 0, (t.lane_evals_word - o) / 8 + i, 0, v);
            }
            lanes.push(row);
        }
        let mut cells = vec![
            t.start_word / 8,
            t.gamma_word / 8,
            t.index_word / 8,
            t.index_word / 8 + 1,
            t.index_word / 8 + 2,
        ];
        for i in 0..22 {
            let round = t.round_word / 8 + 8 * i;
            cells.extend([round, round + 1, round + 4]);
            if i < 13 {
                cells.extend([round + 2, round + 3, t.beta_word / 8 + i]);
            }
        }
        for at in cells {
            let v = sample();
            Region::write_slot(&mut base[layout.word_range(data)], 0, at, 0, v);
        }
        let points: [Vec<E>; 2] = core::array::from_fn(|_| (0..28).map(|_| sample()).collect());
        let values: [E; 2] = core::array::from_fn(|i| {
            let mut v = lanes[i].clone();
            for j in 0..6 {
                v = v
                    .chunks_exact(2)
                    .map(|p| p[0] ^ points[i][j] * (p[0] ^ p[1]))
                    .collect();
            }
            v[0]
        });
        // Compile with the final polynomial the constant `constant`.
        let run = |constant: E| {
            let mut words = base.clone();
            Region::write_slot(&mut words[layout.word_range(data)], 0, 0, 0, constant);
            let mut spec = super::super::opening::empty();
            let tables = [
                Table {
                    tape: id("t"),
                    data,
                    weight: id("m"),
                    point: &points[0],
                    value: values[0],
                },
                Table {
                    tape: id("t1"),
                    data: other,
                    weight: id("m1"),
                    point: &points[1],
                    value: values[1],
                },
            ];
            let weights = compile_pool(&layout, &t, &tables, &mut words, &mut spec).unwrap();
            spec.dynamic_positions.clear();
            spec.validate(&layout).unwrap();
            (spec, words, weights)
        };
        let d = layout.word_range(data).start;
        let cell = |words: &[u64], i: usize| read(&words[d..], i);
        // The claims and weights do not depend on the final polynomial:
        // read them from a first compile and choose the constant that the
        // final check asks for.
        let (_, words, e) = run(E::ZERO);
        let gamma = cell(&words, t.gamma_word / 8);
        let r = cell(&words, t.index_word / 8 + 2);
        assert_eq!([cell(&words, e), cell(&words, e + 1)], [E::ONE ^ r, r]);
        let [c0, c2] = [0, 1].map(|j| cell(&words, t.index_word / 8 + j));
        let claim = cell(&words, SIGMA_OUT) ^ gamma * cell(&words, PORT_SIGMA + 1);
        assert_eq!(
            cell(&words, HEAD + 2),
            c0 ^ r * ((claim ^ c2) ^ r * c2),
            "the claim after the index round"
        );
        let weight = cell(&words, e) * cell(&words, PORT_WEIGHT)
            ^ cell(&words, e + 1) * gamma * cell(&words, PORT_WEIGHT + 1);
        let constant = cell(&words, PORT_END) * weight.inverse();
        let (spec, mut words, _) = run(constant);
        let check = |words: &[u64]| {
            spec.check_witness(
                &Bits {
                    layout: &layout,
                    words,
                },
                &[],
            )
        };
        check(&words).unwrap();
        // `Opening.rounds` in the first table's data: its lane fold is the
        // value, and its last claim is the claim after the index round
        // carried through the 22 rounds as `pcs::fold_challenge` (13 fold
        // rounds) and `pcs::sumcheck_challenge` update it.
        assert_eq!(cell(&words, SCRATCH + 62), values[0]);
        let mut claim = cell(&words, HEAD + 2);
        for i in 0..22 {
            let m = t.round_word / 8 + 8 * i;
            let r = cell(&words, t.alpha_word / 8 + 8 * i);
            let [c0, c2] = [m, m + 1].map(|c| cell(&words, c));
            claim = c0 ^ r * ((claim ^ c2) ^ r * c2);
            if i < 13 {
                let [e0, e1] = [m + 2, m + 3].map(|c| cell(&words, c));
                claim ^= cell(&words, t.beta_word / 8 + i) * (e0 ^ r * e1);
            }
        }
        assert_eq!(cell(&words, SCRATCH + 62 + 2 * 22), claim);
        assert_eq!(cell(&words, PORT_END), claim);
        let round = d + t.round_word;
        for at in [
            d + 8 * (PORT_SIGMA + 1),
            d + 8 * (PORT_WEIGHT + 1),
            d + t.gamma_word,
            layout.word_range(other).start + t.lane_evals_word - half,
            layout.word_range(id("m1")).start + 8 * weight_out(22),
            // A lane of the first table, a point coordinate, round 0's c2
            // and fold terms, a later round's c0 and coin, and a beta.
            d + t.lane_evals_word + 8 * 37,
            d + 8 * (POINT + 3),
            round + 8,
            round + 16,
            round + 24,
            round + 64 * 20,
            d + t.alpha_word + 64 * 20,
            d + t.beta_word + 8 * 12,
        ] {
            words[at] ^= 1;
            assert!(check(&words).is_err(), "unbound word {at}");
            words[at] ^= 1;
        }
        // Another final polynomial does not meet the final check.
        let (spec, words, _) = run(constant ^ E::ONE);
        assert!(
            spec.check_witness(
                &Bits {
                    layout: &layout,
                    words: &words,
                },
                &[],
            )
            .is_err()
        );
    }
}
