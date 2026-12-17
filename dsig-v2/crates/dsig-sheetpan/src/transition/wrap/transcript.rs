//! The transcript of an opening a cycle key verifies. An opening of one
//! child's table continues the recorder of that child's prefix verifier,
//! whose 25-word aligned state is linked into the opening circuit
//! ([`record`]). One opening of several children's tables
//! (`dsig_binfield::pcs::forest`) starts a duplex of its own that absorbs
//! every child's state ([`anchor`], [`record_pool`]).

use crate::structured::{LinkRangeRule, StructWordLin as Lin, StructWordRegion};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinExt, BinPcsParams, BinPcsProof, pcs::forest::ForestProof};
use dsig_slab::{Layout, SegId, SlabOpening};

pub const INSTANCES: usize = 2048;
const PREFIX: usize = 34048;
const ROOT: usize = PREFIX + 32;
const INNER: usize = ROOT + 8;
const ETA: usize = 34304;
const START: usize = ETA + 8;
const LANES: usize = START + 8;
// One opening of several tables: the coin that batches the tables, then
// each round over the table index as its two terms and its coin. Four
// rounds fit below `ROUNDS`.
const GAMMA: usize = LANES + 64 * 8;
const INDEX: usize = GAMMA + 8;
const INDEX_ROUNDS: usize = (ROUNDS - INDEX) / 24;
const ROUNDS: usize = 34944;
const ALPHA: usize = ROUNDS + 32;
const BETA: usize = ROUNDS + 23 * 64;
const FINAL: usize = 0;

#[derive(Clone, Copy)]
pub struct Segs {
    /// 25 or 26 variables, shared with the prefix verifier's recorded tape.
    pub keccak: SegId,
    /// 20 variables: the transposition of the table's lane evaluations
    /// (`sumcheck::claim`), 32 words per lane.
    pub tape: SegId,
    /// 22 variables, absorb and squeeze ports; 21 for a table whose
    /// stream another slot records ([`origin`]).
    pub data: SegId,
}

/// The first word of a 22-variable data segment that the data segment
/// `data` holds. A table opened with others under a stream that another
/// slot records keeps only its state, root, lanes and claim, which all lie
/// in the upper half of a data segment: its 21-variable segment is that
/// half, and every word this module and `sumcheck` name lies `origin`
/// words lower in it.
pub(super) fn origin(layout: &Layout, data: SegId) -> Result<usize, String> {
    match layout.segments().get(data.0).map(|s| s.vars) {
        Some(22) => Ok(0),
        Some(21) => Ok(1 << 15),
        _ => Err("PCS transcript layout".into()),
    }
}

pub struct Ports {
    pub tape: SegId,
    pub seg: SegId,
    pub final_word: usize,
    pub lane_evals_word: usize,
    pub eta_word: usize,
    pub start_word: usize,
    /// Stride 64. Each round has c0 and c2 at offsets 0 and 8.
    /// Fold rounds also use offsets 16 and 24 for e0 and e1.
    pub round_word: usize,
    pub alpha_word: usize,
    pub beta_word: usize,
    pub query_word: usize,
    /// In one opening of several tables, the coin that batches them.
    pub gamma_word: usize,
    /// Stride 24: each round over the table index has c0, c2 and its
    /// coin at offsets 0, 8 and 16.
    pub index_word: usize,
    pub state_word: usize,
    pub root_word: usize,
    /// Each additional inner root advances by eight words.
    pub inner_root_word: usize,
    pub folds: Vec<(BinExt, BinExt)>,
    pub raw_queries: Vec<u64>,
    pub pins: Vec<u64>,
    pub calls: usize,
}

struct Tape<'a> {
    rec: &'a mut TranscriptRecorder,
    seg: SegId,
    data: &'a mut [u64],
    dst: &'a mut Vec<SqueezeDstSpan>,
}

impl Tape<'_> {
    fn write(&mut self, at: usize, v: BinExt) {
        self.data[at..at + 5].copy_from_slice(&v.0.map(|x| x.0));
    }
    fn exts(&mut self, at: usize, values: &[BinExt]) {
        for (i, &v) in values.iter().enumerate() {
            self.write(at + 8 * i, v);
        }
        self.rec.absorb_witness_exts(self.seg, at, values);
    }
    fn dst(&mut self, base_word: usize, elem_words: usize) {
        self.dst.push(SqueezeDstSpan {
            sqz_word_offset: self.rec.squeezed_words(),
            sqz_word_stride: 0,
            seg: self.seg,
            base_word,
            stride_words: 0,
            count: 1,
            elem_words,
        });
    }
    fn ext(&mut self, at: usize) -> BinExt {
        self.dst(at, 5);
        let x = self.rec.challenge_ext().0;
        self.write(at, x);
        x
    }
    fn word(&mut self, at: usize) -> u64 {
        self.dst(at, 1);
        let x = self.rec.draw_word().0;
        self.data[at] = x;
        x
    }
}

fn root(bytes: &[u8; 48]) -> [u64; 6] {
    core::array::from_fn(|i| u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap()))
}

// Whether `params` is one of the compact schedules, whose transcript is
// bounded by the rows below the opening hashes.
fn compact(params: &BinPcsParams) -> Result<bool, String> {
    match (params.word_vars, params.total_folds(), params.final_vars) {
        (23, 11, 12) | (23, 14, 9) => Ok(false),
        (21, 12, 9) if params.fold_schedule == [6, 3, 3] => Ok(true),
        (22, 13, 9) if params.fold_schedule == [6, 4, 3] => Ok(true),
        _ => Err("unsupported verifier schedule".into()),
    }
}

// Stand at the end of a child's prefix verifier, where its opening
// starts: align, and write the state there and the commitment root into
// the slot's data segment, whose pins they are. Returns the state, the
// number of permutation calls before it and the data segment's origin.
fn begin(
    layout: &Layout,
    segs: Segs,
    recorder: &mut TranscriptRecorder,
    commitment: &[u8; 48],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    params: &BinPcsParams,
) -> Result<([u64; 25], usize, usize), String> {
    let (state, prior) = recorder.checkpoint();
    // The compact tree uses fewer rows, so its prefix may run past
    // INSTANCES. Bound the complete tape below instead.
    if prior == 0 || (!compact(params)? && prior > INSTANCES) {
        return Err("invalid verifier prefix length".into());
    }
    let Segs { keccak, tape, data } = segs;
    if words.len() != layout.words()
        || spec.squeeze.is_some()
        || data == tape
        || keccak == data
        || keccak == tape
        || layout
            .segments()
            .get(keccak.0)
            .is_none_or(|s| !(25..=26).contains(&s.vars))
        || layout.segments().get(tape.0).is_none_or(|s| s.vars != 20)
    {
        return Err("PCS transcript layout".into());
    }
    let origin = origin(layout, data)?;
    let dw = layout.word_range(data).start - origin;
    words[dw + PREFIX..dw + PREFIX + 25].copy_from_slice(&state);
    words[dw + ROOT..dw + ROOT + 6].copy_from_slice(&root(commitment));
    spec.dynamic_positions
        .extend((dw + PREFIX..dw + PREFIX + 25).chain(dw + ROOT..dw + ROOT + 6));
    Ok((state, prior, origin))
}

// The stream of an opening from its first fold round to its last draw:
// the rounds with their fold terms and coins, each inner root after its
// stage, the final coefficients, the remaining rounds, the nonce, the
// work draw and the query draws. `query` is the word of the first query
// draw, after the nonce and the work draw. Returns the fold coins and the
// query draws.
fn rounds(
    t: &mut Tape<'_>,
    p: &BinPcsProof,
    params: &BinPcsParams,
    query: usize,
) -> (Vec<(BinExt, BinExt)>, Vec<u64>) {
    let n_folds = params.total_folds();
    let data = t.seg;
    let mut folds = Vec::with_capacity(n_folds);
    for (stage, &count) in params.fold_schedule.iter().enumerate() {
        for _ in 0..count {
            let i = folds.len();
            let at = ROUNDS + 64 * i;
            t.exts(at, &p.sumcheck[i]);
            t.exts(at + 16, &p.fold_terms[i]);
            folds.push((t.ext(at + 32), t.ext(BETA + 8 * i)));
        }
        if let Some(inner) = p.inner_roots.get(stage) {
            t.rec
                .absorb_witness_words(data, INNER + 8 * stage, &root(inner));
        }
    }
    t.exts(FINAL, &p.final_coeffs);
    for (i, msg) in p.sumcheck.iter().enumerate().skip(n_folds) {
        let at = ROUNDS + 64 * i;
        t.exts(at, msg);
        t.ext(at + 32);
    }
    let (nonce, pow) = (query - 2, query - 1);
    t.data[nonce] = p.pow_nonce;
    t.rec.absorb_witness_words(data, nonce, &[p.pow_nonce]);
    t.word(pow);
    let raw_queries = (0..params.queries).map(|i| t.word(query + i)).collect();
    (folds, raw_queries)
}

// Whether `p` has the shape of the rounds of an opening under `params`.
fn shaped(p: &BinPcsProof, params: &BinPcsParams) -> bool {
    p.sumcheck.len() == params.word_vars
        && p.fold_terms.len() == params.total_folds()
        && p.inner_roots.len() + 1 == params.fold_schedule.len()
        && p.final_coeffs.len() == (1 << params.final_vars) + 1
}

/// Record the stream of one opening on `rec`, which stands at the end of
/// the prefix verifier of the same child. Returns the ports and the
/// number of permutation calls before the stream. The data segment is
/// filled and its pins are appended to `spec.dynamic_positions`. Several
/// openings may be recorded on one tape, each after a
/// `TranscriptRecorder::restart`, before the one [`seal`].
#[allow(clippy::too_many_arguments)]
pub(in crate::transition) fn record(
    layout: &Layout,
    segs: Segs,
    recorder: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    op: &SlabOpening,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    params: &BinPcsParams,
) -> Result<(Ports, usize), String> {
    let p = &op.pcs;
    if op.batch.is_some() || p.lane_evals.len() != 1 || !shaped(p, params) {
        return Err("PCS transcript shape".into());
    }
    let query = INNER + 8 * p.inner_roots.len() + 2;
    if query + params.queries > ETA {
        return Err("PCS transcript layout".into());
    }
    let (state, prior, origin) =
        begin(layout, segs, recorder, &op.commitment.root, words, spec, params)?;
    if origin != 0 {
        return Err("a stream is recorded in a whole data segment".into());
    }
    let Segs { tape, data, .. } = segs;
    let dw = layout.word_range(data);
    let mut t = Tape {
        rec: recorder,
        seg: data,
        data: &mut words[dw.clone()],
        dst,
    };
    let mut pins = state.to_vec();
    pins.extend(root(&op.commitment.root));
    for (i, bytes) in p.inner_roots.iter().enumerate() {
        let at = INNER + 8 * i;
        let digest = root(bytes);
        t.data[at..at + 6].copy_from_slice(&digest);
        spec.dynamic_positions
            .extend(dw.start + at..dw.start + at + 6);
        pins.extend(digest);
    }
    t.exts(LANES, &p.lane_evals[0]);
    t.ext(ETA);
    t.ext(START);
    let (folds, raw_queries) = rounds(&mut t, p, params, query);
    // The stream ends with its last draw. What the enclosing key appends
    // to the tape is not part of it.
    let calls = t.rec.calls() - prior;
    if calls > INSTANCES {
        return Err("PCS transcript call overflow".into());
    }
    spec.word_regions.push(work(data, query - 1, params));
    Ok((
        Ports {
            tape,
            seg: data,
            final_word: FINAL,
            lane_evals_word: LANES,
            eta_word: ETA,
            start_word: START,
            round_word: ROUNDS,
            alpha_word: ALPHA,
            beta_word: BETA,
            query_word: query,
            gamma_word: GAMMA,
            index_word: INDEX,
            state_word: PREFIX,
            root_word: ROOT,
            inner_root_word: INNER,
            folds,
            raw_queries,
            pins,
            calls,
        },
        prior,
    ))
}

#[cfg(test)]
impl Ports {
    /// The ports of a stream with `folds` fold rounds at the offsets
    /// `record` and `record_pool` use, without a recorded stream: for the
    /// tests of the modules that read them.
    pub(super) fn at(tape: SegId, seg: SegId, folds: usize) -> Self {
        Self {
            tape,
            seg,
            final_word: FINAL,
            lane_evals_word: LANES,
            eta_word: ETA,
            start_word: START,
            round_word: ROUNDS,
            alpha_word: ALPHA,
            beta_word: BETA,
            query_word: INNER + 18,
            gamma_word: GAMMA,
            index_word: INDEX,
            state_word: PREFIX,
            root_word: ROOT,
            inner_root_word: INNER,
            folds: vec![(BinExt::ZERO, BinExt::ZERO); folds],
            raw_queries: vec![],
            pins: vec![],
            calls: 1,
        }
    }
}

/// A child slot at the end of its prefix verifier, where an opening of
/// its table starts ([`anchor`]). Its data segment holds the state there
/// and the table's root at the words [`Ports::state_word`] and
/// [`Ports::root_word`] name, and its lane evaluations go to
/// [`Ports::lane_evals_word`], each `origin` words lower.
pub(in crate::transition) struct Anchor {
    pub tape: SegId,
    pub seg: SegId,
    /// The data segment's [`origin`].
    pub origin: usize,
    /// Permutation calls before this point. The state is the output of
    /// the last of them.
    pub prior: usize,
    pub state: [u64; 25],
}

/// Stand at the end of the prefix verifier of one child whose table is
/// opened together with other children's: align, and write the state there
/// and the table's root `commitment` into the slot's data segment. The
/// enclosing key links both ([`seal`] the state).
pub(in crate::transition) fn anchor(
    layout: &Layout,
    segs: Segs,
    recorder: &mut TranscriptRecorder,
    commitment: &[u8; 48],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    params: &BinPcsParams,
) -> Result<Anchor, String> {
    let (state, prior, origin) = begin(layout, segs, recorder, commitment, words, spec, params)?;
    Ok(Anchor {
        tape: segs.tape,
        seg: segs.data,
        origin,
        prior,
        state,
    })
}

/// Record the stream of one opening of the tables of every anchored child,
/// `proof`, on `recorder`, which stands at the last anchor. The stream is
/// a duplex of its own under `context`: every child's state in order, the
/// table count, each table's lane evaluations, eta, alpha and the coin
/// that batches the tables, the rounds over the table index, then the
/// rounds of an opening of one table. This is the transcript of
/// `dsig_binfield::pcs::forest::verify` with its statement bound by the
/// states. The stream's ports are in the first child's data segment, a
/// whole one; each table's lane evaluations are in its own. Returns the
/// ports and the number of permutation calls before the stream.
#[allow(clippy::too_many_arguments)]
pub(in crate::transition) fn record_pool(
    layout: &Layout,
    anchors: &[Anchor],
    context: &[u8],
    recorder: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    proof: &ForestProof,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    params: &BinPcsParams,
) -> Result<(Ports, usize), String> {
    let n = anchors.len();
    let p = &proof.rest;
    let query = INNER + 8 * p.inner_roots.len() + 2;
    let lead = anchors.first().ok_or("an opening needs a table")?;
    if !n.is_power_of_two()
        || n < 2
        || n.ilog2() as usize > INDEX_ROUNDS
        || lead.origin != 0
        || proof.lane_evals.len() != n
        || proof.lane_evals.iter().any(|lanes| lanes.len() != 1)
        || proof.index_rounds.len() != n.ilog2() as usize
        || !p.lane_evals.is_empty()
        || !shaped(p, params)
        || query + params.queries > ETA
        || words.len() != layout.words()
    {
        return Err("PCS transcript shape".into());
    }
    let prior = recorder.calls();
    recorder.restart(context);
    for a in anchors {
        recorder.absorb_witness_words(a.seg, PREFIX - a.origin, &a.state);
    }
    recorder.absorb_const_count(n);
    recorder.align();
    for (a, lanes) in anchors.iter().zip(&proof.lane_evals) {
        let at = layout.word_range(a.seg).start + LANES - a.origin;
        for (i, v) in lanes[0].iter().enumerate() {
            words[at + 8 * i..at + 8 * i + 5].copy_from_slice(&v.0.map(|x| x.0));
        }
        recorder.absorb_witness_exts(a.seg, LANES - a.origin, &lanes[0]);
    }
    let data = lead.seg;
    let dw = layout.word_range(data);
    let mut t = Tape {
        rec: recorder,
        seg: data,
        data: &mut words[dw.clone()],
        dst,
    };
    let mut pins = lead.state.to_vec();
    pins.extend_from_slice(&t.data[ROOT..ROOT + 6]);
    for (i, bytes) in p.inner_roots.iter().enumerate() {
        let at = INNER + 8 * i;
        t.data[at..at + 6].copy_from_slice(&root(bytes));
    }
    t.ext(ETA);
    t.ext(START);
    t.ext(GAMMA);
    for (j, msg) in proof.index_rounds.iter().enumerate() {
        t.exts(INDEX + 24 * j, msg);
        t.ext(INDEX + 24 * j + 16);
    }
    let (folds, raw_queries) = rounds(&mut t, p, params, query);
    let calls = t.rec.calls() - prior;
    if calls > INSTANCES {
        return Err("PCS transcript call overflow".into());
    }
    spec.word_regions.push(work(data, query - 1, params));
    Ok((
        Ports {
            tape: lead.tape,
            seg: data,
            final_word: FINAL,
            lane_evals_word: LANES,
            eta_word: ETA,
            start_word: START,
            round_word: ROUNDS,
            alpha_word: ALPHA,
            beta_word: BETA,
            query_word: query,
            gamma_word: GAMMA,
            index_word: INDEX,
            state_word: PREFIX,
            root_word: ROOT,
            inner_root_word: INNER,
            folds,
            raw_queries,
            pins,
            calls,
        },
        prior,
    ))
}

// The work draw at word `pow` of `data` has its low `pow_bits` bits zero.
fn work(data: SegId, pow: usize, params: &BinPcsParams) -> StructWordRegion {
    let mut ctrl = StructWordRegion::new(data, 11, 5);
    ctrl.push_and(
        pow / 32,
        1,
        Lin::same((pow % 32) as u32),
        Lin::from_const((1u64 << params.pow_bits) - 1),
        Lin::zero(),
    );
    ctrl
}

/// Close the tape after the last recorded opening and whatever the
/// enclosing key appended: one transcript argument over the Keccak
/// segment covers every absorb, squeeze and capacity handoff, including
/// each prefix-to-opening permutation. `anchors` names, for every child
/// slot, its data segment and the number of calls before its prefix
/// verifier's last state, which is linked there. Returns the total number
/// of calls.
#[allow(clippy::too_many_arguments)]
pub(in crate::transition) fn seal(
    layout: &Layout,
    keccak: SegId,
    recorder: TranscriptRecorder,
    dst: &[SqueezeDstSpan],
    anchors: &[(SegId, usize)],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    params: &BinPcsParams,
) -> Result<usize, String> {
    let rec = recorder.finish();
    let total = rec.call_inputs.len();
    if total > layout.word_range(keccak).len() / 64 {
        return Err("PCS transcript call overflow".into());
    }
    if compact(params)? || params.total_folds() == 14 {
        let limit = super::rows(layout, keccak, params)?.base;
        if total > limit {
            return Err("projected transcript exceeds reserved rows".into());
        }
    } else {
        crate::gadgets::wrap_fiber::auth::check_space(total, params.queries)
            .map_err(|_| "insufficient Keccak rows for opening authentication")?;
    }
    let auth_start = crate::transition::prefix::tape::compile_recorded(
        layout, keccak, rec, dst, words, spec,
    )?
    .calls;
    let out = layout.word_range(keccak).len() / 2;
    for &(seg, prior) in anchors {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: keccak,
            src_word_base: out + 32 * (prior - 1),
            src_stride_log: 0,
            dst_seg: seg,
            dst_word_base: PREFIX - origin(layout, seg)?,
            dst_stride_log: 0,
            count: 1,
            word_pairs: (0..25).map(|i| (i, i)).collect(),
        });
    }
    Ok(auth_start)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::{BinTarget, BinTranscript};
    use dsig_field::keccak::State;

    fn replay(
        prefix: State,
        p: &BinPcsProof,
        boundaries: &[usize],
    ) -> (Vec<(BinExt, BinExt)>, BinTranscript) {
        let mut native = BinTranscript::from_aligned_state(prefix);
        native.absorb_ext(b"binpcs/lanes", &p.lane_evals[0]);
        native.challenge_ext();
        native.challenge_ext();
        let folds = replay_rounds(&mut native, p, boundaries);
        (folds, native)
    }

    // The native transcript of an opening from its first fold round to its
    // nonce.
    fn replay_rounds(
        native: &mut BinTranscript,
        p: &BinPcsProof,
        boundaries: &[usize],
    ) -> Vec<(BinExt, BinExt)> {
        let mut folds = vec![];
        for (i, msg) in p.sumcheck.iter().enumerate() {
            if i == p.fold_terms.len() {
                native.absorb_ext(b"binpcs/final", &p.final_coeffs);
            }
            native.absorb_ext(b"binpcs/sumcheck", msg);
            if i < p.fold_terms.len() {
                native.absorb_ext(b"binpcs/fold_terms", &p.fold_terms[i]);
                folds.push((native.challenge_ext(), native.challenge_ext()));
                if let Some(stage) = boundaries.iter().position(|&end| end == i + 1) {
                    native.absorb_digest(b"binpcs/inner_root", &p.inner_roots[stage]);
                }
            } else {
                native.challenge_ext();
            }
        }
        native.absorb_word(b"binpcs/pow", p.pow_nonce);
        folds
    }

    type Origin = (TranscriptRecorder, Vec<SqueezeDstSpan>);

    // A recorded prefix of `n` permutation calls, ending at its aligned state.
    fn record(n: usize) -> (State, Origin) {
        let mut rec = TranscriptRecorder::from_aligned_state([0; 25]);
        rec.absorb_const_words(&vec![17; n * 16]);
        let (state, count) = rec.checkpoint();
        assert_eq!(count, n);
        (state, (rec, vec![]))
    }

    // One opening's stream recorded after the prefix `origin`, then sealed.
    fn compile_pcs(
        layout: &Layout,
        segs: Segs,
        (mut rec, mut dst): Origin,
        op: &SlabOpening,
        words: &mut [u64],
        spec: &mut UnifiedStepSpec,
        params: &BinPcsParams,
    ) -> Result<(Ports, usize), String> {
        let opened = super::record(layout, segs, &mut rec, &mut dst, op, words, spec, params)?;
        let anchors = [(opened.0.seg, opened.1)];
        let start = seal(layout, segs.keccak, rec, &dst, &anchors, words, spec, params)?;
        Ok((opened.0, start))
    }

    #[test]
    fn compact_transcript_matches_native_at_tree_boundary() {
        let params =
            BinPcsParams::new_with_schedule(27, 4, vec![6, 3, 3], 9, BinTarget::Classical128, 22)
                .unwrap();
        let layout = Layout::new(&[("k", 25), ("t", 20), ("d", 22)]).unwrap();
        let segs = Segs {
            keccak: layout.id("k").unwrap(),
            tape: layout.id("t").unwrap(),
            data: layout.id("d").unwrap(),
        };
        let mut op = super::super::successor::dummy(&params);
        op.pcs.sumcheck.truncate(21);
        op.pcs.inner_roots = vec![[6; 48], [9; 48]];
        op.pcs.sumcheck[20][1] = BinExt::ONE;
        let mut words = vec![0; layout.words()];
        let run = |origin, words: &mut [u64]| {
            let mut spec = super::super::opening::empty();
            let result = compile_pcs(&layout, segs, origin, &op, words, &mut spec, &params)?;
            spec.validate(&layout).map_err(|e| format!("{e:?}"))?;
            Ok::<_, String>(result)
        };
        // The PCS suffix takes the same number of calls after any prefix.
        let (suffix, _) = run(record(1).1, &mut words).unwrap();
        let limit = super::super::COMPACT_TREE_BASE;
        let max_prefix = limit - suffix.calls;
        assert!(max_prefix > INSTANCES);
        let (state, origin) = record(max_prefix);
        let (ports, total) = run(origin, &mut words).unwrap();
        assert_eq!(total, limit);
        let (folds, mut native) = replay(state, &op.pcs, &[6, 9]);
        assert_eq!(ports.folds, folds);
        assert_eq!(ports.pins.len(), 43);
        assert_eq!(
            words[layout.word_range(segs.data).start + ports.query_word - 1],
            native.draw_word()
        );
        assert_eq!(
            ports.raw_queries,
            (0..87).map(|_| native.draw_word()).collect::<Vec<_>>()
        );
        let (_, too_long) = record(max_prefix + 1);
        assert_eq!(
            run(too_long, &mut words).err().as_deref(),
            Some("projected transcript exceeds reserved rows")
        );
        op.pcs.inner_roots.pop();
        let mut spec = super::super::opening::empty();
        assert!(compile_pcs(&layout, segs, record(1).1, &op, &mut words, &mut spec, &params).is_err());
    }
    // One opening of two tables: the recorded stream draws what
    // `dsig_binfield::pcs::forest::verify` draws on a transcript that
    // starts from both children's states, and the sealed tape validates.
    #[test]
    fn pooled_transcript_matches_native_forest_order() {
        let params = super::super::compact_params(28).unwrap();
        let layout =
            Layout::new(&[("k", 26), ("t", 20), ("d", 22), ("t1", 20), ("d1", 21)]).unwrap();
        let id = |name| layout.id(name).unwrap();
        let slots = [("t", "d"), ("t1", "d1")].map(|(tape, data)| Segs {
            keccak: id("k"),
            tape: id(tape),
            data: id(data),
        });
        let sample = |i: u64| BinExt(core::array::from_fn(|j| dsig_binfield::GF2_64(3 * i + j as u64 + 1)));
        let mut rest = super::super::successor::dummy(&params).pcs;
        rest.lane_evals.clear();
        rest.inner_roots = vec![[6; 48], [9; 48]];
        for (i, msg) in rest.sumcheck.iter_mut().enumerate() {
            *msg = [sample(i as u64), sample(100 + i as u64)];
        }
        for (i, terms) in rest.fold_terms.iter_mut().enumerate() {
            *terms = [sample(200 + i as u64), sample(300 + i as u64)];
        }
        rest.final_coeffs[512] = sample(400);
        rest.pow_nonce = 77;
        let proof = ForestProof {
            lane_evals: (0..2)
                .map(|t| vec![core::array::from_fn(|u| sample(1000 * (t + 1) + u as u64))])
                .collect(),
            index_rounds: vec![[sample(500), sample(501)]],
            stage0: vec![],
            rest,
        };
        let mut words = vec![0; layout.words()];
        let mut spec = super::super::opening::empty();
        let mut dst = vec![];
        let mut rec = TranscriptRecorder::new(b"first child");
        rec.absorb_const_words(&[1; 40]);
        let mut anchors = vec![];
        anchors.push(anchor(&layout, slots[0], &mut rec, &[1; 48], &mut words, &mut spec, &params).unwrap());
        rec.restart(b"second child");
        rec.absorb_const_words(&[2; 23]);
        anchors.push(anchor(&layout, slots[1], &mut rec, &[2; 48], &mut words, &mut spec, &params).unwrap());
        assert!(anchors[0].state != anchors[1].state && anchors[0].prior < anchors[1].prior);
        let context = b"one opening of two tables";
        let (ports, prior) = record_pool(
            &layout, &anchors, context, &mut rec, &mut dst, &proof, &mut words, &mut spec, &params,
        )
        .unwrap();
        assert_eq!(prior, anchors[1].prior);

        let mut native = BinTranscript::new(context);
        for a in &anchors {
            native.absorb_words(b"node", &a.state);
        }
        native.absorb_count(b"binpcs/forest", 2);
        native.align();
        for lanes in &proof.lane_evals {
            native.absorb_ext(b"binpcs/lanes", &lanes[0]);
        }
        let d = layout.word_range(ports.seg).start;
        let cell = |word: usize| {
            BinExt(core::array::from_fn(|j| dsig_binfield::GF2_64(words[d + word + j])))
        };
        // eta, alpha, the batching coin, then the round over the table index.
        for word in [ports.eta_word, ports.start_word, ports.gamma_word] {
            assert_eq!(cell(word), native.challenge_ext());
        }
        native.absorb_ext(b"binpcs/sumcheck", &proof.index_rounds[0]);
        assert_eq!(cell(ports.index_word + 16), native.challenge_ext());
        let folds = replay_rounds(&mut native, &proof.rest, &[6, 10]);
        assert_eq!(ports.folds, folds);
        assert_eq!(words[d + ports.query_word - 1], native.draw_word());
        assert_eq!(
            ports.raw_queries,
            (0..params.queries).map(|_| native.draw_word()).collect::<Vec<_>>()
        );
        // Each table's lanes are in its own data segment: the second
        // table's is the upper half of a whole one.
        let d1 = layout.word_range(id("d1")).start + ports.lane_evals_word - anchors[1].origin;
        assert_eq!((anchors[0].origin, anchors[1].origin), (0, 1 << 15));
        assert_eq!(words[d1 + 8 * 63], proof.lane_evals[1][0][63].0[0].0);

        let anchors: Vec<_> = anchors.iter().map(|a| (a.seg, a.prior)).collect();
        seal(&layout, id("k"), rec, &dst, &anchors, &mut words, &mut spec, &params).unwrap();
        spec.validate(&layout).unwrap();
        let tape = spec.transcript.as_ref().unwrap();
        assert_eq!(tape.restarts, [anchors[0].1, anchors[1].1]);

        // Another table count is another stream.
        let mut one = TranscriptRecorder::new(b"first child");
        let lone = anchor(
            &layout, slots[0], &mut one, &[1; 48], &mut words, &mut super::super::opening::empty(), &params,
        )
        .unwrap();
        assert!(
            record_pool(
                &layout, &[lone], context, &mut one, &mut vec![], &proof, &mut words,
                &mut super::super::opening::empty(), &params,
            )
            .is_err()
        );
    }
}
