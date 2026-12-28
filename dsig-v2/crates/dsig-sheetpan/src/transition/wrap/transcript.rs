//! The transcript of an opening a cycle key verifies. An opening of one
//! child's table continues the recorder of that child's prefix verifier,
//! whose 25-word aligned state is linked into the opening circuit
//! ([`record`]). One opening of several children's tables
//! (`dsig_binfield::pcs::forest`) starts a duplex of its own that absorbs
//! every child's state ([`anchor`], [`record_pool`]).
//!
//! Which words of a data segment a stream is replayed into, and in which
//! order they are absorbed and drawn, is `Dsig.Sheetpan.OpeningSchedC`, the
//! Lean program compiled into this crate (`build.rs`): `run` for an opening
//! of one table, `pool` for one opening of several. [`record`] and
//! [`record_pool`] run them and supply their one operation, `os_step`.
//! `PanZk.Zkvm.CycleOpeningSched.calls_run`: the words `run` absorbs and
//! draws, in order, are those of `BinPcsVerify.coinsBound`'s event list
//! (`TransparentOpening.coinsO`).

use crate::lean_piece::{TAPE_STATE, TAPE_WORK, Template, install_with};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinExt, BinPcsParams, BinPcsProof, pcs::forest::ForestProof};
use dsig_slab::{Layout, SegId, SlabOpening};
use std::ops::Range;

pub const INSTANCES: usize = 2048;
// The words of a data segment where `begin` writes the state a child's
// prefix verifier ended in and its table's root. Every other word of a
// stream is named by the compiled schedule.
const PREFIX: usize = 34048;
const ROOT: usize = PREFIX + 32;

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
    /// Stride 64: the coin of each round, a fold round's first.
    pub alpha_word: usize,
    /// Stride 8: the second coin of each fold round.
    pub beta_word: usize,
    /// Stride 1. The work draw is the word before it.
    pub query_word: usize,
    /// In one opening of several tables, the coin that batches them. An
    /// opening of one table has none, and `usize::MAX` here.
    pub gamma_word: usize,
    /// Stride 24: each round over the table index has c0, c2 and its
    /// coin at offsets 0, 8 and 16. An opening of one table has none, and
    /// `usize::MAX` here.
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

unsafe extern "C" {
    /// `Dsig.Sheetpan.OpeningSchedC.run`: the replay of an opening of one
    /// table, as calls of `os_step` on `cx`.
    fn os_run(cx: u64, t: u64, k0: u64, k1: u64, k2: u64, fv: u64, q: u64) -> u64;
    /// `Dsig.Sheetpan.OpeningSchedC.pool`: the replay of one opening of
    /// `2^kx` tables.
    #[allow(clippy::too_many_arguments)]
    fn os_pool(cx: u64, t: u64, kx: u64, halves: u64, k0: u64, k1: u64, k2: u64, fv: u64, q: u64) -> u64;
}

/// The tags `Dsig.Sheetpan.OpeningSchedC` gives its steps (the tables at
/// its `run` and `pool`).
mod tag {
    pub const LANES: usize = 0;
    pub const ETA: usize = 1;
    pub const START: usize = 2;
    pub const TERMS: usize = 3;
    pub const FOLD_TERMS: usize = 4;
    pub const ALPHA: usize = 5;
    pub const BETA: usize = 6;
    pub const INNER_ROOT: usize = 7;
    pub const FINAL: usize = 8;
    pub const POINT: usize = 9;
    pub const NONCE: usize = 10;
    pub const WORK: usize = 11;
    pub const QUERY: usize = 12;
    pub const STATE: usize = 13;
    pub const GAMMA: usize = 14;
    pub const INDEX: usize = 15;
    pub const INDEX_COIN: usize = 16;
    pub const COUNT: usize = 18;
}

/// The tape a compiled schedule is replayed on, the opened tables' data
/// segments in their order, and what the opening's prover sent, by the tag
/// of the steps that take it.
struct Live<'a> {
    rec: &'a mut TranscriptRecorder,
    dst: &'a mut Vec<SqueezeDstSpan>,
    words: &'a mut [u64],
    context: &'a [u8],
    segs: Vec<(SegId, Range<usize>)>,
    exts: [Vec<BinExt>; tag::COUNT],
    raw: [Vec<u64>; tag::COUNT],
    taken: [usize; tag::COUNT],
}

impl<'a> Live<'a> {
    /// A tape with the rounds of `p` to send: everything of an opening
    /// from its first fold round on.
    fn new(
        rec: &'a mut TranscriptRecorder,
        dst: &'a mut Vec<SqueezeDstSpan>,
        words: &'a mut [u64],
        context: &'a [u8],
        segs: Vec<(SegId, Range<usize>)>,
        p: &BinPcsProof,
    ) -> Self {
        let mut exts: [Vec<BinExt>; tag::COUNT] = std::array::from_fn(|_| vec![]);
        let mut raw: [Vec<u64>; tag::COUNT] = std::array::from_fn(|_| vec![]);
        exts[tag::TERMS] = p.sumcheck.iter().flatten().copied().collect();
        exts[tag::FOLD_TERMS] = p.fold_terms.iter().flatten().copied().collect();
        exts[tag::FINAL] = p.final_coeffs.clone();
        raw[tag::INNER_ROOT] = p.inner_roots.iter().flat_map(root).collect();
        raw[tag::NONCE] = vec![p.pow_nonce];
        Self { rec, dst, words, context, segs, exts, raw, taken: [0; tag::COUNT] }
    }
}

/// What `os_step` works on while a compiled schedule runs: the word of
/// every step by its tag, with the number of its segment, and the tape.
/// Without a tape the steps only name their words ([`Ports::at`]).
struct Replay<'a> {
    live: Option<Live<'a>>,
    at: [Vec<(usize, usize)>; tag::COUNT],
    failed: bool,
}

impl<'a> Replay<'a> {
    fn new(live: Option<Live<'a>>) -> Self {
        Self { live, at: std::array::from_fn(|_| vec![]), failed: false }
    }

    /// One step of the schedule (the kinds at
    /// `Dsig.Sheetpan.OpeningSchedC`): 0 and 1 absorb the next `n`
    /// extension values or words of the field `tag` from word `w` of
    /// segment `seg`, 2 absorbs the count `n`, 3 starts a new duplex, 4
    /// aligns, 5 and 6 draw an extension value or a word into `w`.
    fn step(&mut self, kind: u64, tag: u64, seg: u64, w: u64, n: u64) {
        self.failed |= self.run(kind, tag, seg, w, n).is_none();
    }

    fn run(&mut self, kind: u64, tag: u64, seg: u64, w: u64, n: u64) -> Option<()> {
        let [tag, seg, w, n] = [tag, seg, w, n].map(|x| usize::try_from(x).ok());
        let (tag, seg, w, n) = (tag?, seg?, w?, n?);
        if self.failed || kind > 6 || tag >= tag::COUNT {
            return None;
        }
        if matches!(kind, 0 | 1 | 5 | 6) {
            self.at[tag].push((seg, w));
        }
        let Some(live) = self.live.as_mut() else {
            return Some(());
        };
        match kind {
            2 => live.rec.absorb_const_count(n),
            3 => live.rec.restart(live.context),
            4 => live.rec.align(),
            _ => {
                let (id, range) = live.segs.get(seg)?.clone();
                let data = &mut live.words[range];
                let span = [n.checked_mul(8)?, n, 0, 0, 0, 8, 1][kind as usize];
                if w.checked_add(span)? > data.len() {
                    return None;
                }
                let from = live.taken[tag];
                let drawn = |elem_words| SqueezeDstSpan {
                    sqz_word_offset: live.rec.squeezed_words(),
                    sqz_word_stride: 0,
                    seg: id,
                    base_word: w,
                    stride_words: 0,
                    count: 1,
                    elem_words,
                };
                match kind {
                    0 => {
                        let values = live.exts[tag].get(from..from + n)?;
                        live.taken[tag] += n;
                        for (j, v) in values.iter().enumerate() {
                            data[w + 8 * j..w + 8 * j + 5].copy_from_slice(&v.0.map(|x| x.0));
                        }
                        live.rec.absorb_witness_exts(id, w, values);
                    }
                    1 => {
                        let values = live.raw[tag].get(from..from + n)?;
                        live.taken[tag] += n;
                        data[w..w + n].copy_from_slice(values);
                        live.rec.absorb_witness_words(id, w, values);
                    }
                    5 => {
                        live.dst.push(drawn(5));
                        let x = live.rec.challenge_ext().0;
                        data[w..w + 5].copy_from_slice(&x.0.map(|x| x.0));
                    }
                    _ => {
                        live.dst.push(drawn(1));
                        data[w] = live.rec.draw_word().0;
                    }
                }
            }
        }
        Some(())
    }

    /// The first word of the steps of `tag`, which are in the stream's
    /// segment `stride` words apart; `None` if there is no such step.
    fn strided(&self, tag: usize, stride: usize) -> Result<Option<usize>, String> {
        let steps = &self.at[tag];
        let Some(&(_, first)) = steps.first() else {
            return Ok(None);
        };
        if steps.iter().enumerate().any(|(i, &step)| step != (0, first + stride * i)) {
            return Err("PCS transcript layout".into());
        }
        Ok(Some(first))
    }

    /// The ports of the replayed stream, with nothing read from the tape
    /// yet. The schedule chooses the words; what [`Ports`] tells its
    /// readers of their strides is checked here.
    fn ports(&self, tape: SegId, seg: SegId) -> Result<Ports, String> {
        if self.failed {
            return Err("PCS transcript layout".into());
        }
        let need = |tag, stride| self.strided(tag, stride)?.ok_or_else(|| "PCS transcript layout".to_string());
        let round_word = need(tag::TERMS, 64)?;
        let alpha_word = need(tag::ALPHA, 64)?;
        let query_word = need(tag::QUERY, 1)?;
        let index_word = self.strided(tag::INDEX, 24)?;
        let later = alpha_word + 64 * self.at[tag::ALPHA].len();
        if need(tag::FOLD_TERMS, 64)? != round_word + 16
            || self.strided(tag::POINT, 64)?.is_some_and(|w| w != later)
            || need(tag::WORK, 0)? + 1 != query_word
            || self.strided(tag::INDEX_COIN, 24)? != index_word.map(|w| w + 16)
        {
            return Err("PCS transcript layout".into());
        }
        Ok(Ports {
            tape,
            seg,
            final_word: need(tag::FINAL, 0)?,
            lane_evals_word: match self.at[tag::LANES].first() {
                Some(&(0, w)) => w,
                _ => return Err("PCS transcript layout".into()),
            },
            eta_word: need(tag::ETA, 0)?,
            start_word: need(tag::START, 0)?,
            round_word,
            alpha_word,
            beta_word: need(tag::BETA, 8)?,
            query_word,
            gamma_word: self.strided(tag::GAMMA, 0)?.unwrap_or(usize::MAX),
            index_word: index_word.unwrap_or(usize::MAX),
            state_word: PREFIX,
            root_word: ROOT,
            inner_root_word: need(tag::INNER_ROOT, 8)?,
            folds: vec![],
            raw_queries: vec![],
            pins: vec![],
            calls: 0,
        })
    }

    /// The ports of the replayed stream with the coins it drew. Every
    /// value the prover sent must have been taken.
    fn finish(self, tape: SegId) -> Result<Ports, String> {
        let live = self.live.as_ref().ok_or("PCS transcript layout")?;
        let (seg, range) = live.segs.first().ok_or("PCS transcript layout")?.clone();
        let mut ports = self.ports(tape, seg)?;
        let sent = |tag: usize| live.exts[tag].len() + live.raw[tag].len();
        if (0..tag::COUNT).any(|tag| live.taken[tag] != sent(tag)) {
            return Err("PCS transcript shape".into());
        }
        let data = &live.words[range];
        let ext = |&(_, w): &(usize, usize)| BinExt(core::array::from_fn(|j| dsig_binfield::GF2_64(data[w + j])));
        ports.folds = self.at[tag::ALPHA].iter().map(&ext).zip(self.at[tag::BETA].iter().map(&ext)).collect();
        ports.raw_queries = self.at[tag::QUERY].iter().map(|&(_, w)| data[w]).collect();
        Ok(ports)
    }
}

/// The schedules' one operation (`Dsig.Sheetpan.OpeningSchedC.Ops.step`).
///
/// # Safety
/// `cx` is the address of the [`Replay`] that its owner passes to `os_run`
/// or `os_pool` for the duration of that call, and nothing else borrows it
/// meanwhile.
#[unsafe(no_mangle)]
unsafe extern "C" fn os_step(cx: u64, t: u64, kind: u64, tag: u64, seg: u64, w: u64, n: u64) -> u64 {
    let replay = unsafe { &mut *(cx as usize as *mut Replay<'_>) };
    replay.step(kind, tag, seg, w, n);
    t.wrapping_add(1)
}

fn root(bytes: &[u8; 48]) -> [u64; 6] {
    core::array::from_fn(|i| u64::from_le_bytes(bytes[i * 8..i * 8 + 8].try_into().unwrap()))
}

// The schedules a cycle key opens under (`compact_params`). Their
// transcripts are bounded by the rows below the opening hashes.
fn registered(params: &BinPcsParams) -> Result<(), String> {
    match (params.word_vars, params.total_folds(), params.final_vars) {
        (21, 12, 9) if params.fold_schedule == [6, 3, 3] => Ok(()),
        (22, 13, 9) if params.fold_schedule == [6, 4, 3] => Ok(()),
        _ => Err("unsupported verifier schedule".into()),
    }
}

// What the compiled schedules take of `params`: the rounds of its three
// fold stages, the rounds after them and the queries.
fn sizes(params: &BinPcsParams) -> Result<[u64; 5], String> {
    match params.fold_schedule[..] {
        [k0, k1, k2] => Ok([k0, k1, k2, params.final_vars, params.queries].map(|x| x as u64)),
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
    // The prefix may run past INSTANCES: `seal` bounds the complete tape.
    registered(params)?;
    if prior == 0 {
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
    let (state, prior, origin) =
        begin(layout, segs, recorder, &op.commitment.root, words, spec, params)?;
    if origin != 0 {
        return Err("a stream is recorded in a whole data segment".into());
    }
    let Segs { tape, data, .. } = segs;
    let dw = layout.word_range(data);
    let [k0, k1, k2, fv, q] = sizes(params)?;
    let mut live = Live::new(recorder, dst, words, &[], vec![(data, dw.clone())], p);
    live.exts[tag::LANES] = p.lane_evals[0].to_vec();
    let mut replay = Replay::new(Some(live));
    // SAFETY: `replay` outlives the call, and only `os_step` reaches it meanwhile.
    unsafe { os_run(&raw mut replay as usize as u64, 0, k0, k1, k2, fv, q) };
    let mut ports = replay.finish(tape)?;
    ports.pins = state.to_vec();
    ports.pins.extend(root(&op.commitment.root));
    for (i, bytes) in p.inner_roots.iter().enumerate() {
        let at = dw.start + ports.inner_root_word + 8 * i;
        spec.dynamic_positions.extend(at..at + 6);
        ports.pins.extend(root(bytes));
    }
    // The stream ends with its last draw. What the enclosing key appends
    // to the tape is not part of it.
    ports.calls = recorder.calls() - prior;
    if ports.calls > INSTANCES {
        return Err("PCS transcript call overflow".into());
    }
    work(layout, data, ports.query_word - 1, params, words, spec)?;
    Ok((ports, prior))
}

#[cfg(test)]
impl Ports {
    /// The ports of a stream with `folds` fold rounds at the words the
    /// compiled schedules use, without a recorded stream: for the tests
    /// of the modules that read them.
    pub(super) fn at(tape: SegId, seg: SegId, folds: usize) -> Self {
        let mut replay = Replay::new(None);
        // The words do not depend on how the fold rounds are divided into
        // stages, on the rounds after them or on the number of queries.
        // SAFETY: `replay` outlives the call, and only `os_step` reaches it meanwhile.
        unsafe { os_pool(&raw mut replay as usize as u64, 0, 1, 0, folds as u64, 0, 0, 0, 1) };
        let mut ports = replay.ports(tape, seg).unwrap();
        ports.folds = vec![(BinExt::ZERO, BinExt::ZERO); folds];
        ports.calls = 1;
        ports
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
    let lead = anchors.first().ok_or("an opening needs a table")?;
    if n > 64
        || lead.origin != 0
        || proof.lane_evals.len() != n
        || proof.lane_evals.iter().any(|lanes| lanes.len() != 1)
        || !p.lane_evals.is_empty()
        || !shaped(p, params)
        || words.len() != layout.words()
    {
        return Err("PCS transcript shape".into());
    }
    let prior = recorder.calls();
    let dw = layout.word_range(lead.seg);
    let [k0, k1, k2, fv, q] = sizes(params)?;
    let halves = (0..n).fold(0u64, |m, i| m | u64::from(anchors[i].origin != 0) << i);
    let segs = anchors.iter().map(|a| (a.seg, layout.word_range(a.seg))).collect();
    let mut live = Live::new(recorder, dst, words, context, segs, p);
    live.raw[tag::STATE] = anchors.iter().flat_map(|a| a.state).collect();
    live.exts[tag::LANES] = proof.lane_evals.iter().flat_map(|lanes| lanes[0]).collect();
    live.exts[tag::INDEX] = proof.index_rounds.iter().flatten().copied().collect();
    let mut replay = Replay::new(Some(live));
    let kx = proof.index_rounds.len() as u64;
    // SAFETY: `replay` outlives the call, and only `os_step` reaches it meanwhile.
    unsafe { os_pool(&raw mut replay as usize as u64, 0, kx, halves, k0, k1, k2, fv, q) };
    // Every table's state is absorbed from where `begin` wrote it, and
    // its lanes are `origin` words below the first table's.
    let each = |tag: usize, word: usize| {
        let placed = (0..n).map(|i| word.checked_sub(anchors[i].origin).map(|w| (i, w)));
        replay.at[tag].iter().copied().map(Some).eq(placed)
    };
    let placed = each(tag::STATE, PREFIX) && replay.at[tag::LANES].first().is_some_and(|&(_, w)| each(tag::LANES, w));
    let mut ports = replay.finish(lead.tape)?;
    if !placed {
        return Err("PCS transcript shape".into());
    }
    ports.pins = lead.state.to_vec();
    ports.pins.extend_from_slice(&words[dw.start + ROOT..dw.start + ROOT + 6]);
    ports.calls = recorder.calls() - prior;
    if ports.calls > INSTANCES {
        return Err("PCS transcript call overflow".into());
    }
    work(layout, lead.seg, ports.query_word - 1, params, words, spec)?;
    Ok((ports, prior))
}

// The work draw at word `pow` of `data` has its low `pow_bits` bits zero (`Dsig.Sheetpan.Tape.work`).
fn work(
    layout: &Layout,
    data: SegId,
    pow: usize,
    params: &BinPcsParams,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(), String> {
    static WORK: std::sync::OnceLock<Result<Template, String>> = std::sync::OnceLock::new();
    install_with(&WORK, TAPE_WORK, &[pow as u64, (1u64 << params.pow_bits) - 1], layout, &[data], words, spec)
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
    registered(params)?;
    if total > super::rows(layout, keccak, params)?.base {
        return Err("projected transcript exceeds reserved rows".into());
    }
    let auth_start = crate::transition::prefix::tape::compile_recorded(
        layout, keccak, rec, dst, words, spec,
    )?
    .calls;
    let out = layout.word_range(keccak).len() / 2;
    for &(seg, prior) in anchors {
        // `Dsig.Sheetpan.Tape.state`, with `state_sound` and `CycleTape.tape_end`.
        static STATE: std::sync::OnceLock<Result<Template, String>> = std::sync::OnceLock::new();
        let at = PREFIX - origin(layout, seg)?;
        install_with(&STATE, TAPE_STATE, &[out, prior, at].map(|x| x as u64), layout, &[keccak, seg], words, spec)?;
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
