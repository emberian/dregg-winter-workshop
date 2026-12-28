//! Transcript and chained sumchecks of a child's one-table unified argument.
//! The caller links the five prior claims, binds the initial and final
//! evaluations and supplies the outer, lookup and FFT terminal equations.
//!
//! The child is a Slab proof whose statement header holds its pinned words
//! and whose prior claims its Keccak and lookup arguments made on the same
//! transcript, so its unified argument absorbs neither again
//! (`UnifiedStepCo::bound`) and this recorder absorbs neither: the pins of
//! the child's unified segment are tied to the absorbed header words by
//! `Dsig.Sheetpan.Header.template`, and the prior-claim cells to the Keccak
//! and lookup cells by `standard_claims::prepare_link`.
//!
//! Which slots the child's transcript is replayed into, and in which order
//! they are absorbed and drawn, is `Dsig.Sheetpan.UnifiedSchedC.run`, the
//! Lean program compiled into this crate (`build.rs`): [`record_dynamic`]
//! runs it and supplies its one operation, `us_step`.
//! `Dsig.Sheetpan.UnifiedSched.kinds_run`: its order is the compiled
//! verifier's (`Dsig.Verifier.UnifiedC.dynK`).
use crate::fft_gkr::{Radix4FftGkrProof, Radix4FftLayerProof};
use crate::gadgets::{fill_sumcheck_deg2, fill_sumcheck_deg3, fill_sumcheck_deg4_monomial};
use crate::lean_piece::{deg2_chain, deg3_chain, deg4_chain, zero_claim};
use crate::structured::RowBinExtRegion as Region;
use crate::transcript_tape::{SqueezeDstSpan, TranscriptRecorder};
use crate::unified::{UnifiedStepProof, UnifiedStepSpec};
use dsig_binfield::BinExt as E;
use dsig_slab::{Claim, Layout, SegId};

pub const SEGMENT_VARS: usize = 22;
pub const PIN_WORD: usize = 128 * 8;

/// Segment-relative raw pin address for the child statement. The child's
/// prior claims are read from the cells that hold them (`standard_claims::Prior`).
pub fn compact_pin_word(i: usize) -> usize {
    PIN_WORD + (i / 5) * 8 + i % 5
}

/// Table variables of a child: 27, or 28 in a registration whose keys verify two children.
const COMPACT_DIMS: std::ops::RangeInclusive<usize> = 27..=28;
/// FFT layers of a child and the variables its first layer starts from.
const LAYERS: usize = 5;
const D_FINAL: usize = 13;
const OUTER: usize = 256;
/// The outer chain ends below this lane.
const OUTER_END: usize = 288;
const FFT: usize = 320;
const SCRATCH: usize = 384;
pub(super) const INNER: usize = 448;

/// Segment-relative BinExt slot numbers, with eight u64 words per slot.
#[derive(Default)]
pub struct Slots {
    pub alpha_outer: usize,
    pub outer_final: usize,
    pub fft_cw_val: usize,
    pub fft_coeffs_val: usize,
    pub alpha_in: usize,
    pub gamma_w: usize,
    pub gamma_be: usize,
    pub beta_t: usize,
    pub beta_f: usize,
    pub tr_zeta: usize,
    pub tr_eta: usize,
    pub sq_zeta: usize,
    pub inner_init: usize,
    pub inner_final: usize,
    pub table_val: usize,
    pub tau_outer: Vec<usize>,
    pub r_outer: Vec<usize>,
    pub fft_r0: Vec<usize>,
    /// The block coordinate of a child whose FFT covers several codewords.
    pub fft_batch: Vec<usize>,
    pub fft_initial: Vec<usize>,
    pub fft_final: Vec<usize>,
    pub tail_bit: Vec<usize>,
    pub tail_slot: Vec<usize>,
    pub tail_lane: Vec<usize>,
    pub tau_b: Vec<usize>,
    pub tau_r: Vec<usize>,
    pub tau_l: Vec<usize>,
    pub tau_p: Vec<usize>,
    pub rho: Vec<usize>,
    pub fft_rho: Vec<Vec<usize>>,
    pub fft_finals: Vec<[usize; 4]>,
    pub fft_betas: Vec<[usize; 2]>,
    pub word_finals: Vec<[usize; 3]>,
    pub be_finals: Vec<[usize; 3]>,
}
pub struct Ports {
    pub slots: Slots,
    pub point: Vec<E>,
    pub value: E,
    pub point_word: usize,
    pub value_word: usize,
}

// The width is fixed by the registered child, whose table has `dim`
// variables. No witness field can select another branch.
fn shape(child_spec: &UnifiedStepSpec, dim: usize) -> Result<(), String> {
    if child_spec.bshout.is_some() || !COMPACT_DIMS.contains(&dim) {
        return Err("unsupported unified child width".into());
    }
    Ok(())
}

/// Zero messages of the shape a child with a `dim`-variable table sends.
pub fn dummy(child_spec: &UnifiedStepSpec, dim: usize) -> Result<UnifiedStepProof, String> {
    shape(child_spec, dim)?;
    let z = E::ZERO;
    Ok(UnifiedStepProof {
        outer: vec![vec![z; 3]; child_spec.max_outer_vars()],
        word_finals: vec![[z; 3]; child_spec.word_regions.len()],
        be_finals: vec![[z; 3]; child_spec.binext_regions.len()],
        bshout: None,
        ring_frob: None,
        fft_gkr: Some(Radix4FftGkrProof {
            cw_val: z,
            layers: (0..LAYERS)
                .map(|i| Radix4FftLayerProof {
                    rounds: vec![[z; 4]; D_FINAL - 2 * (i + 1)],
                    finals: [z; 4],
                })
                .collect(),
        }),
        inner: vec![[z; 2]; dim],
        table_val: z,
    })
}

unsafe extern "C" {
    /// `Dsig.Sheetpan.UnifiedSchedC.run`: the replay of a child's unified
    /// argument, as calls of `us_step` on `cx`.
    #[allow(clippy::too_many_arguments)]
    fn us_run(cx: u64, t: u64, m: u64, kw: u64, kbe: u64, d: u64, bb: u64, nl: u64, ts: u64, tln: u64, tr: u64, tl: u64, tp: u64, bv: u64) -> u64;
}

/// The tags `Dsig.Sheetpan.UnifiedSchedC.run` gives its steps (the table
/// in its docstring).
mod tag {
    pub const TAU_OUTER: usize = 0;
    pub const ALPHA_OUTER: usize = 1;
    pub const R_OUTER: usize = 3;
    pub const WORD_FINAL: usize = 4;
    pub const BE_FINAL: usize = 5;
    pub const FFT_R0: usize = 6;
    pub const FFT_BATCH: usize = 7;
    pub const FFT_CW: usize = 8;
    pub const FFT_MSG: usize = 9;
    pub const FFT_RHO: usize = 10;
    pub const FFT_FINALS: usize = 11;
    pub const FFT_BETA: usize = 12;
    pub const FFT_COEFFS: usize = 13;
    pub const ALPHA_IN: usize = 14;
    pub const GAMMA_W: usize = 15;
    pub const GAMMA_BE: usize = 16;
    pub const TAIL_BIT: usize = 17;
    pub const TAIL_SLOT: usize = 18;
    pub const TAIL_LANE: usize = 19;
    pub const TAU_B: usize = 20;
    pub const TAU_R: usize = 21;
    pub const TAU_L: usize = 22;
    pub const TAU_P: usize = 23;
    pub const BETA_T: usize = 24;
    pub const BETA_F: usize = 25;
    pub const TR_ZETA: usize = 26;
    pub const TR_ETA: usize = 27;
    pub const SQ_ZETA: usize = 28;
    pub const RHO: usize = 30;
    pub const TABLE_VAL: usize = 31;
    pub const COUNT: usize = 32;
}

/// What `us_step` works on while the compiled schedule runs: the child's
/// transcript, the unified segment's words, the values its prover sent in
/// the order its verifier receives them, and the first slot of every step
/// by its tag.
struct Replay<'a> {
    seg: SegId,
    rec: &'a mut TranscriptRecorder,
    dst: &'a mut Vec<SqueezeDstSpan>,
    words: &'a mut [u64],
    sent: std::vec::IntoIter<E>,
    slots: [Vec<usize>; tag::COUNT],
    /// One past the last slot a step named.
    end: usize,
    failed: bool,
}

impl Replay<'_> {
    fn put(&mut self, slot: usize, v: E) {
        Region::write_slot(self.words, 0, slot, 0, v)
    }
    fn value(&self, slot: usize) -> E {
        Region::read_slot(self.words, 0, slot, 0)
    }
    fn values(&self, slots: &[usize]) -> Vec<E> {
        slots.iter().map(|&s| self.value(s)).collect()
    }
    /// One step of the schedule: kind 0 absorbs the next `n` sent values
    /// from the slots at `slot`, kind 1 draws a challenge into `slot`,
    /// kind 2 keeps `slot` for a value outside the transcript.
    fn step(&mut self, kind: u64, tag: u64, slot: u64, n: u64) {
        let (Ok(tag), Ok(slot), Ok(n)) = (usize::try_from(tag), usize::try_from(slot), usize::try_from(n)) else {
            self.failed = true;
            return;
        };
        let end = slot.saturating_add(n);
        if self.failed || tag >= tag::COUNT || kind > 2 || end > self.words.len() / 8 {
            self.failed = true;
            return;
        }
        self.end = self.end.max(end);
        self.slots[tag].push(slot);
        match kind {
            0 => {
                let msg: Vec<E> = self.sent.by_ref().take(n).collect();
                if msg.len() != n {
                    self.failed = true;
                    return;
                }
                for (j, &v) in msg.iter().enumerate() {
                    self.put(slot + j, v);
                }
                self.rec.absorb_witness_exts(self.seg, slot * 8, &msg);
            }
            1 => {
                self.dst.push(SqueezeDstSpan {
                    sqz_word_offset: self.rec.squeezed_words(),
                    sqz_word_stride: 0,
                    seg: self.seg,
                    base_word: slot * 8,
                    stride_words: 0,
                    count: 1,
                    elem_words: 5,
                });
                let value = self.rec.challenge_ext().0;
                self.put(slot, value);
            }
            _ => {}
        }
    }
    fn one(&self, tag: usize) -> Result<usize, String> {
        match self.slots[tag][..] {
            [slot] => Ok(slot),
            _ => Err("unified schedule".into()),
        }
    }
    fn run<const N: usize>(&self, tag: usize) -> Vec<[usize; N]> {
        self.slots[tag].iter().map(|&s| std::array::from_fn(|i| s + i)).collect()
    }
}

/// The schedule's one operation (`Dsig.Sheetpan.UnifiedSchedC.Ops.step`).
///
/// # Safety
/// `cx` is the address of the [`Replay`] that [`record_dynamic`] passes to
/// `us_run` for the duration of that call, and nothing else borrows it
/// meanwhile.
#[unsafe(no_mangle)]
unsafe extern "C" fn us_step(cx: u64, t: u64, kind: u64, tag: u64, slot: u64, n: u64) -> u64 {
    let replay = unsafe { &mut *(cx as usize as *mut Replay<'_>) };
    replay.step(kind, tag, slot, n);
    t.wrapping_add(1)
}

fn segment<'a>(layout: &Layout, seg: SegId, words: &'a mut [u64]) -> Result<&'a mut [u64], String> {
    if words.len() != layout.words()
        || layout
            .segments()
            .get(seg.0)
            .is_none_or(|s| s.vars != SEGMENT_VARS)
    {
        return Err("bad unified arena".into());
    }
    Ok(&mut words[layout.word_range(seg)])
}

/// Supply the initial target from the outer arithmetic. This only fills
/// witness cells. The target and terminal product must be linked independently.
pub fn fill_inner(
    layout: &Layout,
    main: SegId,
    proof: &UnifiedStepProof,
    target: E,
    words: &mut [u64],
) -> Result<E, String> {
    // The recorder checks this count against the key. This shared
    // witness helper never emits or selects verifier constraints.
    if !COMPACT_DIMS.contains(&proof.inner.len()) {
        return Err("wrong inner rounds".into());
    }
    let w = segment(layout, main, words)?;
    let rho: Vec<E> = (0..proof.inner.len())
        .map(|i| Region::read_slot(w, 3, INNER + i, 3))
        .collect();
    Ok(fill_sumcheck_deg2(w, INNER, target, &proof.inner, &rho))
}

/// Use the counter-selected digest for both the spec and verifier key:
/// the seven words at `chosen` of the counter segment. Actual
/// verification must bind the counter's public Step digest.
#[allow(clippy::too_many_arguments)]
pub fn record_dynamic(
    layout: &Layout,
    main: SegId,
    child_spec: &UnifiedStepSpec,
    pins: &[u64],
    prior: &[Claim],
    proof: &UnifiedStepProof,
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    digest: &[u8; 50],
    chosen: usize,
) -> Result<Ports, String> {
    let w = segment(layout, main, words)?;
    // Every prior claim is lifted to the child's table.
    let dim = prior.first().map_or(0, |x| x.0.len());
    shape(child_spec, dim)?;
    let fft = proof.fft_gkr.as_ref().ok_or("missing unified FFT")?;
    let f = child_spec.fft_gkr.as_ref().ok_or("missing child FFT spec")?;
    let n = child_spec.max_outer_vars();
    let valid = |r: &[Vec<E>], n, d| r.len() == n && r.iter().all(|v| v.len() == d);
    if proof.bshout.is_some()
        || child_spec.ring_frob.is_some()
        || proof.ring_frob.is_some()
        || pins.len() != child_spec.dynamic_positions.len()
        || pins.len() > (OUTER * 8 - PIN_WORD / 8) * 5
        || prior.len() != 5
        || prior.iter().any(|x| x.0.len() != dim)
        || child_spec.word_regions.is_empty()
        || child_spec.binext_regions.is_empty()
        || proof.word_finals.len() != child_spec.word_regions.len()
        || proof.be_finals.len() != child_spec.binext_regions.len()
        || proof.word_finals.len() + proof.be_finals.len() > 128
        || n == 0
        || n >= OUTER_END - OUTER
        || !valid(&proof.outer, n, 3)
        || f.num_layers() != LAYERS
        || f.d_final() != D_FINAL
        || fft.layers.len() != LAYERS
        || fft
            .layers
            .iter()
            .enumerate()
            .any(|(i, l)| l.rounds.len() != D_FINAL - 2 * (i + 1))
        || proof.inner.len() != dim
        || child_spec.transcript.is_none()
        || child_spec.squeeze.is_none()
    {
        return Err("unsupported unified shape".into());
    }

    // Eight slots per lane; all extension values carry their canonical
    // three-word tails, including scratch used by the final checks.
    let mut reg = Region::new(main, SEGMENT_VARS - 12, 3);
    let counter = super::dynamic_header::counter(layout)?;
    let mut selected = [0u64; 7];
    for (word, chunk) in selected.iter_mut().zip(digest.chunks(8)) {
        let mut buf = [0; 8];
        buf[..chunk.len()].copy_from_slice(chunk);
        *word = u64::from_le_bytes(buf);
    }
    for _ in 0..2 {
        rec.absorb_witness_words(counter, chosen, &selected);
    }
    // Up to 9,600 public words. They enter this tape as raw words, never
    // as scalars. Skip each slot's canonical three-word zero tail.
    for (i, chunk) in pins.chunks(5).enumerate() {
        let at = compact_pin_word(i * 5);
        w[at..at + chunk.len()].copy_from_slice(chunk);
        let start = layout.word_range(main).start + at;
        spec.dynamic_positions.extend(start..start + chunk.len());
    }
    rec.absorb_const_count(prior.len());
    let fft_rounds = |i: usize| D_FINAL - 2 * (i + 1);
    let (tr, tl, tp) = child_spec.link_dims();
    let widest = |f: fn(&Region) -> usize| child_spec.binext_regions.iter().map(f).max().unwrap();
    // The values in the order the child's verifier receives them.
    let mut sent: Vec<E> = proof.outer.iter().flatten().copied().collect();
    sent.extend(proof.word_finals.iter().chain(&proof.be_finals).flatten());
    sent.push(fft.cw_val);
    for layer in &fft.layers {
        sent.extend(layer.rounds.iter().flatten());
        sent.extend(layer.finals);
    }
    sent.extend(proof.inner.iter().flatten());
    sent.push(proof.table_val);
    let mut wr = Replay {
        seg: main,
        rec,
        dst,
        words: w,
        sent: sent.into_iter(),
        slots: std::array::from_fn(|_| vec![]),
        end: 0,
        failed: false,
    };
    let args = [
        n,
        child_spec.word_regions.len(),
        child_spec.binext_regions.len(),
        D_FINAL,
        f.batch_vars,
        LAYERS,
        widest(|r| r.slot_vars),
        widest(|r| r.lane_vars),
        tr,
        tl,
        tp,
        dim,
    ]
    .map(|x| x as u64);
    let [m, kw, kbe, d, bb, nl, ts, tln, a_tr, a_tl, a_tp, bv] = args;
    // SAFETY: `wr` outlives the call, and only `us_step` reaches it meanwhile.
    unsafe { us_run(&raw mut wr as usize as u64, 0, m, kw, kbe, d, bb, nl, ts, tln, a_tr, a_tl, a_tp, bv) };
    if wr.failed || wr.sent.next().is_some() || wr.end > 6000 {
        return Err("unified schedule".into());
    }
    let take = |wr: &mut Replay<'_>, tag: usize| std::mem::take(&mut wr.slots[tag]);
    let mut s = Slots::default();
    s.tau_outer = take(&mut wr, tag::TAU_OUTER);
    s.alpha_outer = wr.one(tag::ALPHA_OUTER)?;
    s.r_outer = take(&mut wr, tag::R_OUTER);
    s.outer_final = (OUTER + n) * 8;
    zero_claim(&mut reg, OUTER)?;
    deg3_chain(&mut reg, OUTER, n)?;
    let r = wr.values(&s.r_outer);
    fill_sumcheck_deg3(wr.words, OUTER, E::ZERO, &proof.outer, &r);
    s.word_finals = wr.run(tag::WORD_FINAL);
    s.be_finals = wr.run(tag::BE_FINAL);

    s.fft_r0 = take(&mut wr, tag::FFT_R0);
    s.fft_batch = take(&mut wr, tag::FFT_BATCH);
    s.fft_cw_val = wr.one(tag::FFT_CW)?;
    s.fft_finals = wr.run(tag::FFT_FINALS);
    let rhos = take(&mut wr, tag::FFT_RHO);
    let betas = take(&mut wr, tag::FFT_BETA);
    let firsts = take(&mut wr, tag::FFT_MSG);
    if s.fft_finals.len() != LAYERS
        || betas.len() != 2 * LAYERS
        || rhos.len() != (0..LAYERS).map(fft_rounds).sum::<usize>()
        || firsts.len() != rhos.len()
    {
        return Err("unified schedule".into());
    }
    let mut v = fft.cw_val;
    let mut start = FFT;
    let mut done = 0;
    for (i, layer) in fft.layers.iter().enumerate() {
        let count = layer.rounds.len();
        let scratch = SCRATCH + start - FFT;
        // The chain is installed where the schedule replays the layer.
        if firsts[done] != start * 8 + 1 {
            return Err("unified schedule".into());
        }
        s.fft_initial.push(start * 8);
        s.fft_final.push((start + count) * 8);
        let slots = rhos[done..done + count].to_vec();
        done += count;
        let r = wr.values(&slots);
        s.fft_rho.push(slots);
        deg4_chain(&mut reg, start, count, scratch)?;
        fill_sumcheck_deg4_monomial(wr.words, start, scratch, v, &layer.rounds, &r);
        let betas = [betas[2 * i], betas[2 * i + 1]];
        let [x, y] = betas.map(|i| wr.value(i));
        s.fft_betas.push(betas);
        let [a, b, c, d] = layer.finals;
        let lo = a ^ x * (a ^ b);
        let hi = c ^ x * (c ^ d);
        v = lo ^ y * (lo ^ hi);
        start += count + 1;
    }
    s.fft_coeffs_val = wr.one(tag::FFT_COEFFS)?;
    wr.put(s.fft_coeffs_val, v);

    s.alpha_in = wr.one(tag::ALPHA_IN)?;
    s.gamma_w = wr.one(tag::GAMMA_W)?;
    s.gamma_be = wr.one(tag::GAMMA_BE)?;
    s.tail_bit = take(&mut wr, tag::TAIL_BIT);
    s.tail_slot = take(&mut wr, tag::TAIL_SLOT);
    s.tail_lane = take(&mut wr, tag::TAIL_LANE);
    s.tau_b = take(&mut wr, tag::TAU_B);
    s.tau_r = take(&mut wr, tag::TAU_R);
    s.tau_l = take(&mut wr, tag::TAU_L);
    s.tau_p = take(&mut wr, tag::TAU_P);
    s.beta_t = wr.one(tag::BETA_T)?;
    s.beta_f = wr.one(tag::BETA_F)?;
    s.tr_zeta = wr.one(tag::TR_ZETA)?;
    s.tr_eta = wr.one(tag::TR_ETA)?;
    s.sq_zeta = wr.one(tag::SQ_ZETA)?;

    s.inner_init = 8 * INNER;
    s.inner_final = 8 * (INNER + dim);
    s.rho = take(&mut wr, tag::RHO);
    if s.rho.len() != dim || s.rho[0] != 8 * INNER + 3 {
        return Err("unified schedule".into());
    }
    let point = wr.values(&s.rho);
    s.table_val = wr.one(tag::TABLE_VAL)?;
    deg2_chain(&mut reg, INNER, dim)?;
    // The caller replaces this zero by the independently assembled target.
    // Challenges, messages and verification equations do not depend on it.
    fill_sumcheck_deg2(wr.words, INNER, E::ZERO, &proof.inner, &point);
    spec.binext_regions.push(reg);
    Ok(Ports {
        point,
        value: proof.table_val,
        point_word: s.rho[0] * 8,
        value_word: s.table_val * 8,
        slots: s,
    })
}

#[test]
fn compact_unified_transcript_matches_native() {
    use crate::fft_gkr::{CodewordOrder, Radix4FftGkrSpec};
    use crate::structured::{StructWordRegion, verify_quad_inner};
    use crate::transcript_tape::{SqueezeCheckSpec, TranscriptCheckSpec};
    use crate::transition::wrap::opening::empty;
    use crate::unified::UnifiedStepCo;
    use dsig_binfield::BinTranscript;

    // Use the native prefix verifier as an independent transcript scheduler.
    // Zero outer and FFT polynomials permit a nonzero inner target without
    // requiring a full child prover. This checks recording, not admission.
    let child_layout = Layout::new(&[("data", 26), ("tuples", 22)]).unwrap();
    let data = child_layout.id("data").unwrap();
    let tuples = child_layout.id("tuples").unwrap();
    let mut child = empty();
    child
        .word_regions
        .push(StructWordRegion::new(tuples, 11, 5));
    child.binext_regions.push(Region::new(tuples, 10, 3));
    child.fft_gkr = Some(Radix4FftGkrSpec {
        d0: 27,
        total_folds: 14,
        final_vars: 10,
        log_inv_rate: 3,
        cw_seg: tuples,
        order: CodewordOrder::Tuple,
        coeffs_seg: data,
        coeffs_sub: 0,
        batch_vars: 0,
    });
    child.transcript = Some(TranscriptCheckSpec {
        keccak_seg: data,
        t_calls: 0,
        pad_runs: vec![],
        const_runs: vec![],
        const_words_table: None,
        witness_spans: vec![],
        restarts: vec![],
    });
    child.squeeze = Some(SqueezeCheckSpec {
        keccak_seg: data,
        call_runs: vec![],
        dst_spans: vec![],
    });

    let layout = Layout::new(&[("main", SEGMENT_VARS), ("counter", 12)]).unwrap();
    let main = layout.id("main").unwrap();
    let mut rng = BinTranscript::new(b"sfq1/compact-priors");
    let prior: Vec<_> = (0..5)
        .map(|_| (rng.challenge_exts(27), rng.challenge_ext()))
        .collect();
    let mut proof = dummy(&child, 27).unwrap();
    for msg in &mut proof.inner {
        *msg = [rng.challenge_ext(), rng.challenge_ext()];
    }
    proof.table_val = rng.challenge_ext();
    const DOMAIN: &[u8] = b"sfq1/compact-unified";
    for n in [1337, 9600, 9601] {
        let pins: Vec<_> = (0..n).map(|_| rng.draw_word()).collect();
        child.dynamic_positions = (0..n).collect();
        let mut rec = TranscriptRecorder::new(DOMAIN);
        let mut spec = empty();
        let mut words = vec![0; layout.words()];
        let mut dst = vec![];
        // The recorder has no constant knowledge of which digest is selected.
        let vk_digest = child.spec_digest();
        let result = record_dynamic(
            &layout, main, &child, &pins, &prior, &proof, &mut rec, &mut dst, &mut words, &mut spec,
            &vk_digest, 20,
        );
        if n > 9600 {
            assert!(result.is_err());
            continue;
        }
        let ports = result.unwrap();
        assert_eq!(ports.slots.fft_rho.len(), 5);
        for (i, &v) in pins.iter().enumerate() {
            assert_eq!(spec.dynamic_positions[i], compact_pin_word(i));
            assert_eq!(words[compact_pin_word(i)], v);
        }
        let co = UnifiedStepCo {
            spec: &child,
            vk_digest,
            dynamic_values: &pins,
            prior_claims: &prior,
            bound: true,
        };
        let mut native = BinTranscript::new(DOMAIN);
        let (target, _) = co
            .verify_prefix(&child_layout, &proof, &mut native)
            .unwrap();
        let (point, terminal) =
            verify_quad_inner(target, &proof.inner, 27, b"inner", &mut native).unwrap();
        native.absorb_ext(b"value", &[proof.table_val]);
        native.align();
        assert_eq!(*native.state(), rec.checkpoint().0);
        let counter = layout.id("counter").unwrap();
        let digests: Vec<_> = rec.finish().witness_spans.into_iter().filter(|w| w.seg == counter).collect();
        assert_eq!(digests.len(), 2);
        assert!(digests.iter().all(|sp| sp.base_word == 20 && sp.words_per_lane() == 7));
        assert_eq!(point, ports.point);
        assert_eq!(
            terminal,
            fill_inner(&layout, main, &proof, target, &mut words).unwrap()
        );
        let table = |words: &[u64]| {
            spec.check_witness(
                &dsig_slab::Bits {
                    layout: &layout,
                    words,
                },
                &pins,
            )
        };
        table(&words).unwrap();
        for i in [
            compact_pin_word(4),
            compact_pin_word(5),
            compact_pin_word(n - 1),
            PIN_WORD + 7,
            ports.point_word,
        ] {
            words[i] ^= 1;
            assert!(table(&words).is_err());
            words[i] ^= 1;
        }
    }
}
