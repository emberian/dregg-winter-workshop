//! SDW1, SFR2 and SFQ1 PCS transcripts. Each continues the recorder of
//! the prefix verifier, whose 25-word aligned state is linked into the
//! opening circuit.

use crate::structured::{LinkRangeRule, StructWordLin as Lin, StructWordRegion};
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::{BinExt, BinPcsParams};
use dsig_slab::{Layout, SegId, SlabOpening};

pub const INSTANCES: usize = 2048;
const PREFIX: usize = 34048;
const ROOT: usize = PREFIX + 32;
const INNER: usize = ROOT + 8;
const ETA: usize = 34304;
const START: usize = ETA + 8;
const LANES: usize = START + 8;
const ROUNDS: usize = 34944;
const ALPHA: usize = ROUNDS + 32;
const BETA: usize = ROUNDS + 23 * 64;
const FINAL: usize = 0;

#[derive(Clone, Copy)]
pub struct Segs {
    /// 25 or 26 variables, shared with the prefix verifier's recorded tape.
    pub keccak: SegId,
    /// 21 or 22 variables, padded blocks with 32 words per lane.
    pub tape: SegId,
    /// 22 variables, absorb and squeeze ports.
    pub data: SegId,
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

/// A folded join continues recording on the exact same transcript.
pub(in crate::transition::join) enum Origin {
    Joined(TranscriptRecorder, Vec<SqueezeDstSpan>),
}

pub(in crate::transition::join) fn compile_tape(
    layout: &Layout,
    segs: Segs,
    origin: Origin,
    op: &SlabOpening,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
) -> Result<(Ports, usize), String> {
    let params = super::params().map_err(|e| format!("{e:?}"))?;
    compile_pcs(layout, segs, origin, op, words, spec, &params)
}

// All callers register a single-claim PCS. The schedule, tree count,
// work and number of draws never come from the witness.
pub(in crate::transition::join) fn compile_pcs(
    layout: &Layout,
    segs: Segs,
    origin: Origin,
    op: &SlabOpening,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    params: &BinPcsParams,
) -> Result<(Ports, usize), String> {
    compile_with_tail(layout, segs, origin, op, words, spec, params, None)
}

pub(in crate::transition::join) type Trailer<'a> =
    dyn FnMut(&mut TranscriptRecorder, &mut Vec<SqueezeDstSpan>) -> Result<(), String> + 'a;
#[allow(clippy::too_many_arguments)]
pub(in crate::transition::join) fn compile_with_tail(
    layout: &Layout,
    segs: Segs,
    origin: Origin,
    op: &SlabOpening,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    params: &BinPcsParams,
    tail: Option<&mut Trailer<'_>>,
) -> Result<(Ports, usize), String> {
    let Origin::Joined(mut rec, mut dst) = origin;
    let opened = record(layout, segs, &mut rec, &mut dst, op, words, spec, params)?;
    if let Some(append) = tail {
        append(&mut rec, &mut dst)?;
    }
    let mut opened = opened;
    let auth_start = seal(
        layout,
        segs.keccak,
        rec,
        &dst,
        &mut [&mut opened],
        words,
        spec,
        params,
    )?;
    Ok((opened.0, auth_start))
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

/// Record the stream of one opening on `rec`, which stands at the end of
/// the prefix verifier of the same child. Returns the ports and the
/// number of permutation calls before the stream. The data segment is
/// filled and its pins are appended to `spec.dynamic_positions`. Several
/// openings may be recorded on one tape, each after a
/// `TranscriptRecorder::restart`, before the one [`seal`].
#[allow(clippy::too_many_arguments)]
pub(in crate::transition::join) fn record(
    layout: &Layout,
    segs: Segs,
    recorder: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    op: &SlabOpening,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    params: &BinPcsParams,
) -> Result<(Ports, usize), String> {
    let (state, prior) = recorder.checkpoint();
    let n_folds = params.total_folds();
    let compact = compact(params)?;
    // The compact tree uses fewer rows, so its prefix may run past
    // INSTANCES. Bound the complete tape below instead.
    if prior == 0 || (!compact && prior > INSTANCES) {
        return Err("invalid verifier prefix length".into());
    }
    let p = &op.pcs;
    if op.batch.is_some()
        || p.lane_evals.len() != 1
        || p.sumcheck.len() != params.word_vars
        || p.fold_terms.len() != n_folds
        || p.inner_roots.len() + 1 != params.fold_schedule.len()
        || p.final_coeffs.len() != (1 << params.final_vars) + 1
    {
        return Err("PCS transcript shape".into());
    }
    let nonce = INNER + 8 * p.inner_roots.len();
    let pow = nonce + 1;
    let query = pow + 1;
    let Segs { keccak, tape, data } = segs;
    if words.len() != layout.words()
        || spec.squeeze.is_some()
        || data == tape
        || keccak == data
        || keccak == tape
        || query + params.queries > ETA
        || layout
            .segments()
            .get(keccak.0)
            .is_none_or(|s| !(25..=26).contains(&s.vars))
        || layout
            .segments()
            .get(tape.0)
            .is_none_or(|s| !(21..=22).contains(&s.vars))
        || layout.segments().get(data.0).is_none_or(|s| s.vars != 22)
    {
        return Err("PCS transcript layout".into());
    }
    let dw = layout.word_range(data);
    let mut t = Tape {
        rec: recorder,
        seg: data,
        data: &mut words[dw.clone()],
        dst,
    };
    t.data[PREFIX..PREFIX + 25].copy_from_slice(&state);
    spec.dynamic_positions
        .extend(dw.start + PREFIX..dw.start + PREFIX + 25);
    let mut pins = state.to_vec();
    for (i, bytes) in std::iter::once(&op.commitment.root)
        .chain(&p.inner_roots)
        .enumerate()
    {
        let at = ROOT + 8 * i;
        let digest = root(bytes);
        t.data[at..at + 6].copy_from_slice(&digest);
        spec.dynamic_positions
            .extend(dw.start + at..dw.start + at + 6);
        pins.extend(digest);
    }
    t.exts(LANES, &p.lane_evals[0]);
    t.ext(ETA);
    t.ext(START);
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
    t.data[nonce] = p.pow_nonce;
    t.rec.absorb_witness_words(data, nonce, &[p.pow_nonce]);
    t.word(pow);
    let raw_queries = (0..params.queries).map(|i| t.word(query + i)).collect();
    let mut ctrl = StructWordRegion::new(data, 11, 5);
    ctrl.push_and(
        pow / 32,
        1,
        Lin::same((pow % 32) as u32),
        Lin::from_const((1u64 << params.pow_bits) - 1),
        Lin::zero(),
    );
    spec.word_regions.push(ctrl);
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
            state_word: PREFIX,
            root_word: ROOT,
            inner_root_word: INNER,
            folds,
            raw_queries,
            pins,
            calls: 0,
        },
        prior,
    ))
}

/// Close the tape after the last recorded opening and whatever the
/// enclosing key appended: one transcript argument over the Keccak
/// segment covers every absorb, squeeze and capacity handoff, including
/// each prefix-to-opening permutation. Sets every opening's `calls` to
/// the length of its own stream and returns the total number of calls.
#[allow(clippy::too_many_arguments)]
pub(in crate::transition::join) fn seal(
    layout: &Layout,
    keccak: SegId,
    recorder: TranscriptRecorder,
    dst: &[SqueezeDstSpan],
    opened: &mut [&mut (Ports, usize)],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    params: &BinPcsParams,
) -> Result<usize, String> {
    let rec = recorder.finish();
    let total = rec.call_inputs.len();
    for stream in opened.iter_mut() {
        let (ports, prior) = &mut **stream;
        // A stream ends where the next duplex starts, or with the tape.
        let end = rec
            .restarts
            .iter()
            .copied()
            .find(|&next| next > *prior)
            .unwrap_or(total);
        ports.calls = end - *prior;
        if ports.calls > INSTANCES || ports.calls > layout.word_range(keccak).len() / 64 {
            return Err("PCS transcript call overflow".into());
        }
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
    let auth_start = crate::transition::join::prefix::tape::compile_recorded(
        layout, keccak, rec, dst, words, spec,
    )?
    .calls;
    let out = layout.word_range(keccak).len() / 2;
    for stream in opened.iter() {
        let (ports, prior) = &**stream;
        spec.link_ranges.push(LinkRangeRule {
            src_seg: keccak,
            src_word_base: out + 32 * (*prior - 1),
            src_stride_log: 0,
            dst_seg: ports.seg,
            dst_word_base: PREFIX,
            dst_stride_log: 0,
            count: 1,
            word_pairs: (0..25).map(|i| (i, i)).collect(),
        });
    }
    Ok(auth_start)
}

#[cfg(test)]
mod tests {
    use super::super::super::prefix::FoldProfile;
    use super::*;
    use dsig_binfield::{BinCommitment, BinPcsProof, BinTarget, BinTranscript};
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
        (folds, native)
    }

    // A recorded prefix of `n` permutation calls, ending at its aligned state.
    fn record(n: usize) -> (State, Origin) {
        let mut rec = TranscriptRecorder::from_aligned_state([0; 25]);
        rec.absorb_const_words(&vec![17; n * 16]);
        let (state, count) = rec.checkpoint();
        assert_eq!(count, n);
        (state, Origin::Joined(rec, vec![]))
    }

    #[test]
    fn folded_draws_match_native_across_profiles() {
        let layout = Layout::new(&[("k", 25), ("t", 22), ("d", 22)]).unwrap();
        let segs = Segs {
            keccak: layout.id("k").unwrap(),
            tape: layout.id("t").unwrap(),
            data: layout.id("d").unwrap(),
        };
        for (profile, boundaries, draws) in [
            (FoldProfile::Standard, &[6, 9, 12][..], 117),
            (FoldProfile::Compact, &[6, 9, 12][..], 87),
            (FoldProfile::ThreeStage, &[6, 10][..], 87),
        ] {
            let params = profile.params(29).unwrap();
            // Exercise the recorder independently of grinding or path authentication.
            let mut op = SlabOpening {
                commitment: BinCommitment { root: [1; 48] },
                batch: None,
                pcs: BinPcsProof {
                    lane_evals: vec![[BinExt::ONE; 64]],
                    sumcheck: vec![[BinExt::ONE, BinExt::ZERO]; 23],
                    fold_terms: vec![[BinExt::ZERO, BinExt::ONE]; 14],
                    inner_roots: boundaries.iter().map(|&i| [i as u8; 48]).collect(),
                    final_coeffs: vec![BinExt::ONE; 513],
                    openings: vec![],
                    pow_nonce: 42,
                    canopies: vec![],
                },
            };
            let (state, origin) = record(1);
            let (folds, mut native) = replay(state, &op.pcs, boundaries);
            let mut words = vec![0; layout.words()];
            let mut spec = super::super::opening::empty();
            let (ports, _) =
                compile_pcs(&layout, segs, origin, &op, &mut words, &mut spec, &params).unwrap();
            spec.validate(&layout).unwrap();
            assert_eq!(ports.folds, folds);
            assert_eq!(ports.pins.len(), 25 + 6 * (1 + boundaries.len()));
            assert_eq!(
                words[layout.word_range(segs.data).start + ports.query_word - 1],
                native.draw_word()
            );
            assert_eq!(
                ports.raw_queries,
                (0..draws).map(|_| native.draw_word()).collect::<Vec<_>>()
            );
            op.pcs.inner_roots.pop();
            let mut spec = super::super::opening::empty();
            assert!(
                compile_pcs(&layout, segs, record(1).1, &op, &mut words, &mut spec, &params)
                    .is_err()
            );
        }
    }

    #[test]
    fn compact_transcript_matches_native_at_tree_boundary() {
        let params =
            BinPcsParams::new_with_schedule(27, 4, vec![6, 3, 3], 9, BinTarget::Classical128, 22)
                .unwrap();
        let layout = Layout::new(&[("k", 25), ("t", 21), ("d", 22)]).unwrap();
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
    }
}
