//! Fixed-width repetition over an SFQ1 anchor. A base adapter and one
//! recursive step share a message schedule but have distinct equations.
use super::super::{
    cycle_key as ck, line_gate as gate, line_poly, pin_gate,
    uniform::Shape,
    work::{Digest, Program, Start},
};
use super::*;
use crate::structured::{RowBinExtTerm as Term, StructWordLin as W, StructWordRegion};
use crate::transcript_tape::SqueezeDstSpan;
use crate::unified::Powers;
use dsig_binfield::{BinExt as E, GF2_64};

const WIDTH: usize = 224;
const SELECT: usize = WIDTH - 3;
const B: usize = WIDTH - 2;
const S: usize = WIDTH - 1;
const TAPS: usize = SELECT - 37;
// See docs/notes/cycle-degree.md. Independent power coordinates
// bound the widest term by 1 + 7 + 28 + 43 = 79 over a 27-variable
// table, and by 80 over a 28-variable one, whose weight has one more
// table coordinate.
const DEGREE: usize = 80;

/// The table every key of a registration is proved over.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Size {
    /// 27 variables and 8,192 Keccak rows.
    Compact,
    /// 28 variables and 16,384 Keccak rows: about 9,000 more rows for a
    /// program's own hashes, at about twice the proving work.
    Wide,
}

impl Size {
    fn vars(self) -> usize {
        match self {
            Self::Compact => 27,
            Self::Wide => 28,
        }
    }
}
type Quotient<'a> = dyn Fn(&[E], &[E], &mut [E]) -> Result<(), String> + 'a;
/// The kind word, the Step key digest, five size words and the carried
/// line claim.
pub(super) const EXTRA: usize = 1 + 7 + 5 + 5 * WIDTH;
const WIRE: &[u8; 4] = b"SCYC";
pub type Count = [u64; 5];
pub(super) const SEGMENTS: [(&str, usize); 3] = [
    ("counter", ck::VARS),
    ("line", gate::VARS),
    ("pin", pin_gate::VARS),
];
/// The registered program and where its first state comes from.
#[derive(Clone, Copy)]
pub(super) struct Work<'a> {
    pub program: &'a Program,
    pub start: &'a Start,
    pub tip_pin: usize,
}
#[derive(Clone, Copy)]
pub(super) enum Phase<'a> {
    Plain,
    Base([u8; 50], Work<'a>),
    Step(Job<'a>),
}
#[derive(Clone, Copy)]
pub(super) struct Job<'a> {
    pub base: [u8; 50],
    pub step: [u8; 50],
    /// The child's kind word: `cycle_key::LEAF` or `cycle_key::STEP`.
    pub kind: u64,
    pub old: Count,
    maps: Option<&'a Maps>,
    quotient: Option<&'a Quotient<'a>>,
    pub program: &'a Program,
    /// Absent while registering. The key does not depend on it.
    pub witness: Option<&'a [u64]>,
}
impl Phase<'_> {
    pub(super) fn program(&self) -> Option<&Program> {
        match self {
            Phase::Plain => None,
            Phase::Base(_, work) => Some(work.program),
            Phase::Step(job) => Some(job.program),
        }
    }
}
struct Maps {
    base: Key,
    step: Key,
    shape: Shape,
    q: Query,
    taps: [usize; 3],
    base_id: [u8; 50],
    step_id: [u8; 50],
}
fn digest_words(id: &[u8; 50]) -> [u64; 7] {
    let mut out = [0; 7];
    for (i, w) in id.chunks(8).enumerate() {
        let mut b = [0; 8];
        b[..w.len()].copy_from_slice(w);
        out[i] = u64::from_le_bytes(b);
    }
    out
}
fn encode(out: &mut Vec<u64>, xs: &[E]) {
    for x in xs {
        out.extend(x.0.map(|y| y.0));
    }
}
fn decode(words: &[u64]) -> Vec<E> {
    words
        .chunks_exact(5)
        .map(|c| E(core::array::from_fn(|j| GF2_64(c[j]))))
        .collect()
}
impl Maps {
    fn check(key: &Key) -> Result<(), String> {
        let spec = &key.spec;
        let (r, l, p) = spec.link_dims();
        if !matches!(key.layout.bit_vars(), 27 | 28)
            || spec.max_outer_vars() > 31
            || r + l + p > 43
            || spec.word_regions.len() + spec.binext_regions.len() > 128
            || spec.transcript.as_ref().is_none_or(|t| t.lift_width() > 16)
            || spec.squeeze.as_ref().is_none_or(|t| t.lift_width() > 16)
            || spec.bshout.is_some()
            || spec.ring_frob.is_some()
            || spec
                .fft_gkr
                .as_ref()
                .is_none_or(|f| f.final_vars != 10 || f.d_final() != 13)
        {
            return Err("outside compact line degree budget".into());
        }
        Ok(())
    }
    fn power(&self, x: &[E]) -> Powers {
        let [a, z, q] = self.taps;
        let ladder = |i: usize, base: usize| {
            core::array::from_fn(|k| if k == 0 { x[i] } else { x[base + k - 1] })
        };
        Powers {
            alpha: core::array::from_fn(|k| if k == 0 { x[a] } else { x[TAPS + k - 1] }),
            zeta: ladder(z, TAPS + 7),
            squeeze: ladder(q, TAPS + 22),
        }
    }
    fn at(&self, x: &[E]) -> Result<E, String> {
        if x.len() != S {
            return Err("cycle point length".into());
        }
        let value = |k: &Key, id: [u8; 50]| -> Result<E, String> {
            let [a, w] = self.q.evaluate_at(
                &k.layout,
                &k.spec,
                id,
                &[],
                &x[..self.q.len()],
                None,
                Some(self.power(x)),
            )?;
            Ok(w ^ x[B] * a)
        };
        let a = value(&self.base, self.base_id)?;
        Ok(a ^ x[SELECT] * (a ^ value(&self.step, self.step_id)?))
    }
}

pub(super) fn base_bind(
    a: &mut successor::Assembly,
    public: &mut Vec<u64>,
    step: &[u8; 50],
) -> Result<(), String> {
    let layout = &a.key.layout;
    let spec = &mut a.key.spec;
    let counter = layout.id("counter").unwrap();
    let line = layout.id("line").unwrap();
    let at = layout.word_range(counter).start;
    a.words[at..at + 7].copy_from_slice(&digest_words(step));
    // A leaf publishes kind zero and size zero.
    spec.dynamic_positions.push(at + ck::ONE_WORD);
    spec.dynamic_positions.extend(at..at + 7);
    let new_word = ck::NEW_WORD;
    let count_words = 5;
    spec.dynamic_positions
        .extend(at + new_word..at + new_word + count_words);
    let mut first = StructWordRegion::new(counter, 0, ck::VARS - 6);
    first.push_xor(0, 1, W::same(ck::ONE_WORD as u32));
    for i in 0..count_words {
        first.push_xor(0, 1, W::same((new_word + i) as u32));
    }
    spec.word_regions.push(first);
    let mut zero = StructWordRegion::new(line, gate::VARS - 6, 0);
    zero.push_xor(0, WIDTH * 8, W::same(0));
    spec.word_regions.push(zero);
    let start = layout.word_range(line).start;
    for i in 0..WIDTH {
        spec.dynamic_positions
            .extend(start + i * 8..start + i * 8 + 5);
    }
    public.push(ck::LEAF);
    public.extend(digest_words(step));
    public.resize(public.len() + count_words + 5 * WIDTH, 0);
    spec.validate(layout).map_err(reason)
}
pub(super) struct Fold<'a> {
    old: Vec<E>,
    fresh: Vec<E>,
    quotient: Vec<E>,
    t: E,
    line: SegId,
    oracle: Option<&'a Quotient<'a>>,
    pub responses: [E; 2],
    static_correction: E,
}
fn draw(
    rec: &mut TranscriptRecorder,
    dst: &mut Vec<SqueezeDstSpan>,
    line: SegId,
    offset: usize,
) -> E {
    dst.push(SqueezeDstSpan {
        sqz_word_offset: rec.squeezed_words(),
        sqz_word_stride: 0,
        seg: line,
        base_word: offset,
        stride_words: 0,
        count: 1,
        elem_words: 5,
    });
    rec.challenge_ext().0
}
impl Fold<'_> {
    pub(super) fn record(
        &mut self,
        rec: &mut TranscriptRecorder,
        dst: &mut Vec<SqueezeDstSpan>,
    ) -> Result<(), String> {
        rec.absorb_const_header(b"dsig-sheetpan/cycle/line/v1");
        rec.absorb_witness_exts(self.line, gate::OLD_WORD, &self.old);
        rec.absorb_witness_exts(self.line, gate::FRESH_WORD, &self.fresh[..B]);
        rec.absorb_witness_exts(
            self.line,
            gate::CORRECTION_WORD,
            &[self.static_correction, self.responses[1]],
        );
        let b = draw(rec, dst, self.line, gate::fresh_b_word(WIDTH));
        self.fresh[B] = b;
        self.fresh[S] = self.responses[1] ^ b * self.static_correction;
        if let Some(fill) = self.oracle {
            fill(&self.old, &self.fresh, &mut self.quotient)?;
        }
        rec.absorb_witness_exts(self.line, gate::FRESH_WORD, &self.fresh);
        rec.absorb_witness_exts(self.line, gate::QUOTIENT_WORD, &self.quotient);
        self.t = draw(rec, dst, self.line, gate::T_WORD);
        Ok(())
    }

    pub(super) fn finish(
        self,
        a: &mut successor::Assembly,
        public: &mut Vec<u64>,
    ) -> Result<(), String> {
        let key = &mut a.key;
        let out = gate::build(
            &key.layout,
            self.line,
            &self.old,
            &self.fresh,
            &self.quotient,
            self.t,
            self.static_correction,
            self.responses[1],
            &mut a.words,
            &mut key.spec,
        )?;
        let base = public.len() - EXTRA;
        let spec = &mut key.spec;
        if spec.dynamic_positions.len() != public.len() {
            return Err("child cycle port count".into());
        }
        spec.dynamic_positions.truncate(base + 8);
        public.truncate(base + 8);
        let counter = key
            .layout
            .word_range(key.layout.id("counter").unwrap())
            .start;
        // The Step's own kind is the gate's constant one. The child's kind
        // stays linked to the gate and is no longer published.
        spec.dynamic_positions[base] = counter + ck::ONE_WORD;
        public[base] = ck::STEP;
        for i in 0..5 {
            spec.dynamic_positions.push(counter + ck::NEW_WORD + i);
            public.push(a.words[counter + ck::NEW_WORD + i]);
        }
        let start = key.layout.word_range(self.line).start + gate::OUT_WORD;
        for i in 0..WIDTH {
            spec.dynamic_positions
                .extend(start + i * 8..start + i * 8 + 5);
        }
        encode(public, &out);
        spec.validate(&key.layout).map_err(reason)
    }
}

fn copy(spec: &mut UnifiedStepSpec, a: SegId, b: SegId, pairs: &[(usize, usize)]) {
    for group in pairs.chunks(240) {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: a,
            src_word_base: 0,
            src_stride_log: 0,
            dst_seg: b,
            dst_word_base: 0,
            dst_stride_log: 0,
            count: 1,
            word_pairs: group.to_vec(),
        });
    }
}
pub(super) fn indices(q: &Query, s: &uni::Slots) -> [usize; 3] {
    [s.alpha_in, s.tr_zeta, s.sq_zeta].map(|slot| q.slots.iter().position(|&i| i == slot).unwrap())
}
#[allow(clippy::too_many_arguments)]
pub(super) fn prepare<'a>(
    layout: &Layout,
    main: SegId,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    job: Job<'a>,
    pins: &[u64],
    q: &Query,
    s: &uni::Slots,
    child: &Key,
    registration: bool,
) -> Result<Fold<'a>, String> {
    let count_words = 5;
    if pins.len() < EXTRA || q.len() > TAPS {
        return Err(format!("cycle geometry {} {}", pins.len(), q.len()));
    }
    let base = pins.len() - EXTRA;
    let line = layout.id("line").unwrap();
    let counter = layout.id("counter").unwrap();
    let old = decode(&pins[base + 8 + count_words..]);
    let mut fresh = vec![E::ZERO; WIDTH];
    let inputs = &words[layout.word_range(main)];
    for (j, &slot) in q.slots.iter().enumerate() {
        fresh[j] = read(inputs, slot);
    }
    let taps = indices(q, s);
    let mut reg = RowBinExtRegion::new(line, gate::VARS - 9, 0);
    reg.tail_lane_end = 0;
    let f = gate::FRESH_WORD / 8;
    for (tap, start, bits) in [
        (taps[0], TAPS, 7),
        (taps[1], TAPS + 7, 15),
        (taps[2], TAPS + 22, 15),
    ] {
        let mut v = fresh[tap];
        for i in 0..bits {
            v = v.square();
            fresh[start + i] = v;
            reg.push_lin(
                f + start + i,
                1,
                L::same(0).with_term(Term::fixed(0, (i + 1) as u16, (f + tap) as u32)),
            );
        }
    }
    if q.len() < TAPS {
        reg.push_lin(f + q.len(), TAPS - q.len(), L::same(0));
    }
    spec.binext_regions.push(reg);
    let step = job.kind == ck::STEP;
    fresh[SELECT] = E::from_bit(step);
    let mut flag = StructWordRegion::new(line, gate::VARS - 9, 3);
    for w in 1..5 {
        flag.push_xor(f + SELECT, 1, W::same(w));
    }
    spec.word_regions.push(flag);
    copy(
        spec,
        counter,
        line,
        &[(ck::KIND_WORD, (f + SELECT) * 8)],
    );
    let mut pairs = vec![(uni::compact_pin_word(base), ck::KIND_WORD)];
    for i in 0..7 {
        pairs.push((uni::compact_pin_word(base + 1 + i), ck::STEP_WORD + i));
    }
    for i in 0..count_words {
        pairs.push((uni::compact_pin_word(base + 8 + i), ck::OLD_WORD + i));
    }
    copy(spec, main, counter, &pairs);
    pairs.clear();
    for j in 0..WIDTH {
        for limb in 0..5 {
            pairs.push((
                uni::compact_pin_word(base + 8 + count_words + j * 5 + limb),
                gate::OLD_WORD + 8 * j + limb,
            ));
        }
    }
    for (j, slot) in q.slots.iter().enumerate() {
        for limb in 0..5 {
            pairs.push((8 * slot + limb, gate::FRESH_WORD + 8 * j + limb));
        }
    }
    copy(spec, main, line, &pairs);
    let [a, w] = if registration {
        [E::ZERO; 2]
    } else {
        let m = job.maps.ok_or("missing cycle maps")?;
        if m.taps != taps || &m.q != q {
            return Err("fresh query slots changed".into());
        }
        q.evaluate_at(
            &child.layout,
            &child.spec,
            if step { job.step } else { job.base },
            &[],
            &fresh[..q.len()],
            None,
            Some(m.power(&fresh)),
        )?
    };
    let pin = layout.id("pin").unwrap();
    let correction = pin_gate::finish(layout, main, pin, s, pins.len(), a, words, spec)?;
    for (src, from, to) in [
        (pin, pin_gate::STATIC_WORD, gate::CORRECTION_WORD),
        (
            layout.id("claims").unwrap(),
            claims::WEIGHT_WORD,
            gate::WEIGHT_WORD,
        ),
    ] {
        copy(
            spec,
            src,
            line,
            &(0..5).map(|i| (from + i, to + i)).collect::<Vec<_>>(),
        );
    }
    Ok(Fold {
        old,
        fresh,
        quotient: vec![E::ZERO; DEGREE - 1],
        t: E::ZERO,
        line,
        oracle: job.quotient,
        responses: [correction, w],
        static_correction: a,
    })
}


/// One registered [`Program`] repeated from a leaf.
///
/// A leaf is either the registered constant state with no child
/// ([`Cycle::register`]) or the continuation of an SFQ1 anchor
/// ([`Graph::register_cycle`]). A receipt of size `n` states: the anchor
/// graph, if any, has the given outputs, and `n` applications of the
/// program lead from the registered start to `state`, publishing words
/// whose rolling digest is `digest`. Receipts have the same length at every
/// size. The receiver runs one Slab verification of the latest proof and
/// one evaluation of the registered line polynomial. The five-word size
/// cannot wrap, so every accepted receipt has a leaf below it. Receipts
/// are transparent.
pub struct Cycle<'g, 'a> {
    anchor: Option<Anchor<'g, 'a>>,
    maps: Maps,
    program: Program,
    start: Start,
}

struct Anchor<'g, 'a> {
    first: ProjectedVerifier<'g, 'a>,
    bridge: Query,
    id: [u8; 50],
    tip_pin: usize,
}

/// The statement of an accepted receipt, as the receiver's own verification
/// read it. `outputs` are the anchor graph's states, the last being its
/// tip, and are empty without an anchor. `public` holds the words of the
/// latest step only. Earlier ones are bound through `digest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Accepted {
    pub outputs: Vec<State>,
    pub state: Vec<u64>,
    pub public: Vec<u64>,
    pub digest: Digest,
}

impl<'a> Graph<'a> {
    /// Register the Base and Step keys of `program` over this graph.
    pub fn register_cycle(
        &self,
        program: Program,
        start: Start,
    ) -> Result<Cycle<'_, 'a>, StepError> {
        let first = self.register_projected()?;
        let tip_pin = if start == Start::Tip {
            self.tip_pin(&first)?
        } else {
            0
        };
        Cycle::anchored(first, program, start, tip_pin).map_err(StepError::Verifier)
    }

    // first_values packs the folded statement, then copies its raw pins.
    // Locate a direct copy of the tip using the receiver's own serializer,
    // before reading any receipt. Seal and Pair have different pin
    // layouts. Ignore all packed statement bytes.
    fn tip_pin(&self, first: &ProjectedVerifier<'_, 'a>) -> Result<usize, StepError> {
        let mut blank = vec![[0; 4]; self.nodes.len()];
        let (statement, _, _) = self.prepare(&blank)?;
        let pins = first.child.values(&blank)?;
        let header = packed_header(&first.child.key, &first.digest, &pins)
            .1
            .len();
        let mut probe = |tip: State| -> Result<Vec<u64>, StepError> {
            *blank.last_mut().ok_or(StepError::Codec)? = tip;
            first.child.values(&blank)
        };
        let left: State = [1, 2, 4, 8];
        let right = left.map(|word| !word);
        let lo = probe(left)?;
        let hi = probe(right)?;
        if lo.len() != pins.len() || hi.len() != pins.len() {
            return Err(StepError::Codec);
        }
        pins.windows(left.len())
            .enumerate()
            .skip(statement.len().div_ceil(8))
            .find_map(|(i, zero)| {
                let range = i..i + left.len();
                (zero == [0; 4] && lo[range.clone()] == left && hi[range] == right)
                    .then_some(header + i)
            })
            .ok_or(StepError::BadStatement("missing graph tip pins"))
    }
}
fn normalized(c: &mut Compiled, shape: &Shape) -> Result<(), String> {
    let k = &mut c.assembly.key;
    shape.apply(&k.layout, &mut k.spec)
}

const LEAF: &[u8] = b"dsig-sheetpan/cycle/leaf/v1";

/// The key of a leaf without an anchor, assigned for the first state
/// `initial` and the Step digest `step`. It verifies no child. Its
/// equations fix the state to `initial`, the published words and digest
/// to zero, the kind and size to zero and the carry to the neutral claim.
/// It has the layout, coprocessors, transcript and squeeze arguments and
/// codeword relation of the Step key that verifies it, so the two share
/// one message schedule. Its transcript is one header and one draw.
fn leaf(
    program: &Program,
    initial: &[u64],
    step: &[u8; 50],
    vars: usize,
) -> Result<(successor::Assembly, Vec<u64>), String> {
    let layout = cycle_layout(program, vars)?;
    let mut words = vec![0; layout.words()];
    let mut spec = opening::empty();
    let line = layout.id("line").unwrap();
    let mut rec = TranscriptRecorder::new(LEAF);
    rec.absorb_const_header(LEAF);
    let mut dst = vec![];
    let t = draw(&mut rec, &mut dst, line, gate::T_WORD);
    let at = layout.word_range(line).start + gate::T_WORD;
    words[at..at + 5].copy_from_slice(&t.0.map(|x| x.0));
    tape::compile_into(&layout, layout.id("tree").unwrap(), rec, &dst, &mut words, &mut spec)?;
    // A parent replays its child's unified argument, which draws tail
    // challenges for the child's extension regions. A leaf has no
    // extension equation, so it registers one region without rows, at the
    // geometry of the Step's line fold and with no tail lane.
    let mut rowless = RowBinExtRegion::new(line, gate::VARS - 9, 0);
    rowless.tail_lane_end = 0;
    spec.binext_regions.push(rowless);
    let mut public = vec![];
    super::super::work::base(
        &layout,
        layout.id("main").unwrap(),
        program,
        &Start::Constant(initial.to_vec()),
        0,
        &[],
        &mut words,
        &mut spec,
        &mut public,
    )?;
    let mut a = successor::childless(layout, words, spec)?;
    base_bind(&mut a, &mut public, step)?;
    Ok((a, public))
}

impl Cycle<'static, 'static> {
    /// Register a cycle whose first state is `initial`, with no anchor,
    /// over the compact table.
    pub fn register(program: Program, initial: Vec<u64>) -> Result<Self, StepError> {
        Self::register_sized(program, initial, Size::Compact)
    }

    /// [`Self::register`] over a table of the given size. The size is
    /// part of the registration: keys of different sizes have different
    /// digests and accept none of each other's receipts.
    pub fn register_sized(
        program: Program,
        initial: Vec<u64>,
        size: Size,
    ) -> Result<Self, StepError> {
        let (a, _) =
            leaf(&program, &initial, &[0; 50], size.vars()).map_err(StepError::Verifier)?;
        Self::settle(None, a.key, program, Start::Constant(initial)).map_err(StepError::Verifier)
    }
}

impl<'g, 'a> Cycle<'g, 'a> {
    fn anchored(
        first: ProjectedVerifier<'g, 'a>,
        program: Program,
        start: Start,
        tip_pin: usize,
    ) -> Result<Self, String> {
        let id = first.key.spec.spec_digest();
        let blank = vec![0; first.key.spec.dynamic_positions.len()];
        let work = Work {
            program: &program,
            start: &start,
            tip_pin,
        };
        let seed = compile_mode(
            &first.key,
            id,
            &blank,
            &Input::dummy(&first.key)?,
            true,
            Phase::Base([0; 50], work),
        )?;
        let anchor = Anchor {
            first,
            bridge: seed.query,
            id,
            tip_pin,
        };
        Self::settle(Some(anchor), seed.assembly.key, program, start)
    }

    // Find the common message schedule of the leaf key and the Step key
    // that verifies either kind of child.
    fn settle(
        anchor: Option<Anchor<'g, 'a>>,
        mut base: Key,
        program: Program,
        start: Start,
    ) -> Result<Self, String> {
        let raw = base.spec.clone();
        let blank = vec![0; base.spec.dynamic_positions.len()];
        let mut shape = None;
        let job = |base: [u8; 50], step: [u8; 50], kind: u64, old: Count| Job {
            base,
            step,
            kind,
            old,
            maps: None,
            quotient: None,
            program: &program,
            witness: None,
        };
        for _ in 0..10 {
            let base_id = base.spec.spec_digest();
            let mut next = compile_mode(
                &base,
                base_id,
                &blank,
                &Input::dummy(&base)?,
                true,
                Phase::Step(job(base_id, [0; 50], ck::LEAF, [0; 5])),
            )?;
            let union = Shape::union(&raw, &next.assembly.key.spec)?;
            if shape.as_ref() == Some(&union) {
                normalized(&mut next, &union)?;
                let step = next.assembly.key;
                let step_id = step.spec.spec_digest();
                let mut check = compile_mode(
                    &step,
                    step_id,
                    &blank,
                    &Input::dummy(&step)?,
                    true,
                    Phase::Step(job(base_id, step_id, ck::STEP, [1, 0, 0, 0, 0])),
                )?;
                normalized(&mut check, &union)?;
                if !step.same_registration(&check.assembly.key)
                    || next.query != check.query
                    || next.taps != check.taps
                {
                    return Err("recursive step did not reproduce its registration".into());
                }
                Maps::check(&step)?;
                Maps::check(&base)?;
                let maps = Maps {
                    base,
                    step,
                    shape: union,
                    q: next.query,
                    taps: next.taps,
                    base_id,
                    step_id,
                };
                if maps.at(&[E::ZERO; S])? != E::ZERO {
                    return Err("cycle base has no neutral carry".into());
                }
                return Ok(Self {
                    anchor,
                    maps,
                    program,
                    start,
                });
            }
            base.spec = raw.clone();
            union.apply(&base.layout, &mut base.spec)?;
            shape = Some(union);
        }
        Err("no stable compact schedule".into())
    }

    pub fn program(&self) -> &Program {
        &self.program
    }

    /// Digests of the registered Base and Step keys. Two registrations
    /// with equal digests enforce the same equations.
    pub fn key_digests(&self) -> [[u8; 50]; 2] {
        [self.maps.base_id, self.maps.step_id]
    }

    /// Table variables, public words, local query fields, transcript
    /// calls and structured regions of the Step key.
    pub fn dimensions(&self) -> (usize, usize, usize, usize, usize) {
        let k = &self.maps.step;
        (
            k.layout.bit_vars(),
            k.spec.dynamic_positions.len(),
            self.maps.q.len(),
            k.spec.transcript.as_ref().unwrap().t_calls,
            k.spec.word_regions.len() + k.spec.binext_regions.len(),
        )
    }

    pub fn link_dimensions(&self) -> (usize, usize, usize) {
        self.maps.step.spec.link_dims()
    }

    /// Keccak rows between the Step transcript and the rows this program
    /// already reserves. Each further hash port or digest block takes one.
    pub fn free_hash_instances(&self) -> usize {
        let c = self.program.capacity();
        let k = &self.maps.step;
        let calls = k.spec.transcript.as_ref().unwrap().t_calls;
        let base = k
            .layout
            .id("tree")
            .and_then(|tree| wrap::rows(&k.layout, tree, &k.pcs).ok())
            .map_or(0, |rows| rows.base);
        base.saturating_sub(c.digest_blocks + c.hashes + calls)
    }

    /// Bits of the table not occupied by any segment.
    pub fn free_table_bits(&self) -> usize {
        let layout = &self.maps.step.layout;
        (1usize << layout.bit_vars())
            - layout
                .segments()
                .iter()
                .map(|s| 1usize << s.vars)
                .sum::<usize>()
    }

    fn public(
        &self,
        outputs: &[State],
        coords: &[E],
        count: Count,
        carry: &[E],
        work: &[u64],
    ) -> Result<Vec<u64>, StepError> {
        let mut public = match &self.anchor {
            Some(anchor) => anchor.values(outputs, coords)?,
            None if outputs.is_empty() && coords.is_empty() => vec![],
            None => return Err(StepError::Codec),
        };
        public.extend(work);
        public.push(kind(count));
        public.extend(digest_words(&self.maps.step_id));
        public.extend(count);
        encode(&mut public, carry);
        Ok(public)
    }
}
impl Anchor<'_, '_> {
    /// Anchor coordinates a receipt carries: the SFQ1 query and the Base's
    /// own residual query.
    fn coords(&self) -> usize {
        self.first.query.len() + self.bridge.len()
    }

    fn first_values(&self, outputs: &[State], coords: &[E]) -> Result<Vec<u64>, StepError> {
        let pins = self.first.child.values(outputs)?;
        let k = &self.first.child.key;
        let answer = self
            .first
            .query
            .evaluate(&k.layout, &k.spec, self.first.digest, &pins, coords)
            .map_err(StepError::Verifier)?;
        let (_, mut public) = packed_header(k, &self.first.digest, &pins);
        public.extend(pins);
        append_query(&mut public, coords, answer);
        Ok(public)
    }

    /// The statement prefix of every receipt over this anchor.
    fn values(&self, outputs: &[State], coords: &[E]) -> Result<Vec<u64>, StepError> {
        if coords.len() != self.coords() {
            return Err(StepError::Codec);
        }
        let (a, b) = coords.split_at(self.first.query.len());
        let mut public = self.first_values(outputs, a)?;
        let k = &self.first.key;
        let answer = self
            .bridge
            .evaluate(&k.layout, &k.spec, self.id, &public, b)
            .map_err(StepError::Verifier)?;
        append_query(&mut public, b, answer);
        Ok(public)
    }
}
/// How the last node of a receipt is opened.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Ending {
    /// BinPcs, transparent: the receipt can be advanced.
    Open,
    /// The Ring71 lattice wrap: compression, ends the history.
    Lattice,
    /// The hiding mode on the uniform opening: ends the history.
    Sealed,
}
struct Frame<'a> {
    outputs: Vec<State>,
    anchor: Vec<E>,
    carry: Vec<E>,
    work: Vec<u64>,
    proof: &'a [u8],
}
// Without a Join key a receipt of size zero is a leaf and every other
// receipt is a Step.
fn kind(count: Count) -> u64 {
    if count == [0; 5] { ck::LEAF } else { ck::STEP }
}
fn increment(old: Count) -> Result<Count, StepError> {
    let mut out = old;
    let mut carry = 1u64;
    for word in &mut out {
        let (sum, overflow) = word.overflowing_add(carry);
        *word = sum;
        carry = overflow as u64;
    }
    if carry != 0 {
        return Err(StepError::BadStatement("cycle counter exhausted"));
    }
    Ok(out)
}
impl Cycle<'_, '_> {
    fn read<'a>(&self, count: Count, bytes: &'a [u8]) -> Result<Frame<'a>, StepError> {
        let mut r = Reader::new(bytes);
        r.tag(WIRE).ok_or(StepError::Codec)?;
        for expected in count {
            if r.word() != Some(expected) {
                return Err(StepError::BadStatement("wrong cycle count"));
            }
        }
        let nodes = self
            .anchor
            .as_ref()
            .map_or(0, |a| a.first.child.graph.nodes.len());
        let mut outputs = vec![[0; 4]; nodes];
        for word in outputs.iter_mut().flatten() {
            *word = r.word().ok_or(StepError::Codec)?;
        }
        let mut work = vec![0; self.program.statement_words()];
        for word in &mut work {
            *word = r.word().ok_or(StepError::Codec)?;
        }
        let anchor = r
            .exts(self.anchor.as_ref().map_or(0, Anchor::coords))
            .ok_or(StepError::Codec)?;
        let carry = r.exts(WIDTH).ok_or(StepError::Codec)?;
        Ok(Frame {
            outputs,
            anchor,
            carry,
            work,
            proof: r.rest(),
        })
    }

    /// Decide a receipt for the receiver's own size `count`, and return
    /// the statement it proves. Compare `outputs` (over an anchor),
    /// `state` and `digest` with the expected values. [`Program::digest`]
    /// recomputes a requested history.
    pub fn verify(&self, count: Count, bytes: &[u8]) -> Result<Accepted, StepError> {
        self.decide(count, bytes, Ending::Open)
    }

    fn decide(&self, count: Count, bytes: &[u8], ending: Ending) -> Result<Accepted, StepError> {
        let frame = self.read(count, bytes)?;
        let pins = self.public(
            &frame.outputs,
            &frame.anchor,
            count,
            &frame.carry,
            &frame.work,
        )?;
        let key = if count == [0; 5] {
            &self.maps.base
        } else {
            &self.maps.step
        };
        match ending {
            Ending::Open => key.verify_values(&pins, frame.proof),
            Ending::Lattice => terminal::verify(key, &pins, frame.proof),
            Ending::Sealed => terminal::verify_sealed(key, &pins, frame.proof),
        }
        .map_err(StepError::Verifier)?;
        if self
            .maps
            .at(&frame.carry[..S])
            .map_err(StepError::Verifier)?
            != frame.carry[S]
        {
            return Err(StepError::Verifier("cycle terminal scalar".into()));
        }
        let (s, m) = (self.program.state_words(), self.program.public_words());
        Ok(Accepted {
            outputs: frame.outputs,
            state: frame.work[..s].to_vec(),
            public: frame.work[s..s + m].to_vec(),
            digest: frame.work[s + m..].try_into().unwrap(),
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn issue(
        &self,
        outputs: &[State],
        count: Count,
        anchor: &[E],
        mut a: successor::Assembly,
        public: Vec<u64>,
        seed: [u8; 32],
        ending: Ending,
    ) -> Result<Vec<u8>, StepError> {
        let k = &mut a.key;
        self.maps
            .shape
            .apply(&k.layout, &mut k.spec)
            .map_err(StepError::Prover)?;
        let key = if count == [0; 5] {
            &self.maps.base
        } else {
            &self.maps.step
        };
        if !key.same_registration(&a.key) {
            return Err(StepError::BadStatement("cycle registration drift"));
        }
        let carry = decode(&public[public.len() - WIDTH * 5..]);
        let end = public.len() - EXTRA;
        let work = public[end - self.program.statement_words()..end].to_vec();
        if self.public(outputs, anchor, count, &carry, &work)? != public {
            return Err(StepError::BadStatement("cycle statement drift"));
        }
        // Four words of the line segment that no row reads. With them the
        // commitment, and so every draw of this node's transcript, is not
        // a function of the statement and witness alone. The carry a
        // parent derives from those draws is then no check on a guessed
        // history (PanZk.Zkvm.CycleSeal.carry_eq_sim).
        let layout = &a.key.layout;
        let at = layout.word_range(layout.id("line").unwrap()).start + gate::OLD_WORD + 8 * WIDTH;
        let mut salt = XofRng::bound(seed, b"dsig-sheetpan/cycle/salt", &[], &[]);
        for word in &mut a.words[at..at + 4] {
            *word = salt.next_u64();
        }
        let proof = match ending {
            Ending::Open => key.prove_values(&public, a.words, seed),
            Ending::Lattice => terminal::prove(key, &public, a.words, seed),
            Ending::Sealed => terminal::prove_sealed(key, &public, a.words, seed),
        }
        .map_err(StepError::Prover)?;
        let mut w = Writer::new();
        w.tag(WIRE);
        for value in count {
            w.word(value);
        }
        for &x in outputs.iter().flatten() {
            w.word(x);
        }
        for x in work {
            w.word(x);
        }
        w.exts(anchor);
        w.exts(&carry);
        w.part(&proof);
        Ok(w.finish())
    }

    /// Consume an unverified SFQ1 with tip `tip` as the witness of the
    /// leaf of an anchored cycle.
    pub fn begin(&self, tip: State, bytes: &[u8], seed: [u8; 32]) -> Result<Vec<u8>, StepError> {
        let first = self
            .anchor
            .as_ref()
            .ok_or(StepError::BadStatement("cycle has no anchor"))?;
        let mut r = Reader::new(bytes);
        r.tag(TAG).ok_or(StepError::Codec)?;
        let outputs = read_outputs(&mut r, first.first.child.graph.nodes.len(), tip)?;
        let mut anchor = r.exts(first.first.query.len()).ok_or(StepError::Codec)?;
        let pins = first.first_values(&outputs, &anchor)?;
        let input = Input::read(&mut r, true)?;
        let work = Work {
            program: &self.program,
            start: &self.start,
            tip_pin: first.tip_pin,
        };
        let c = compile_mode(
            &first.first.key,
            first.id,
            &pins,
            &input,
            false,
            Phase::Base(self.maps.step_id, work),
        )
        .map_err(StepError::Prover)?;
        anchor.extend_from_slice(&c.coords);
        self.issue(&outputs, [0; 5], &anchor, c.assembly, c.public, seed, Ending::Open)
    }

    /// Prove the leaf of a cycle registered with [`Cycle::register`].
    pub fn leaf(&self, seed: [u8; 32]) -> Result<Vec<u8>, StepError> {
        let Start::Constant(initial) = &self.start else {
            return Err(StepError::BadStatement("cycle starts at an anchor"));
        };
        if self.anchor.is_some() {
            return Err(StepError::BadStatement("cycle starts at an anchor"));
        }
        let vars = self.maps.step.layout.bit_vars();
        let (a, public) =
            leaf(&self.program, initial, &self.maps.step_id, vars).map_err(StepError::Prover)?;
        self.issue(&[], [0; 5], &[], a, public, seed, Ending::Open)
    }

    /// The line restriction's quotient by T(T+1), as an honest issuer
    /// computes it for [`Self::advance_with_quotient`].
    pub fn quotient(&self, old: &[E], fresh: &[E], out: &mut [E]) -> Result<(), String> {
        let q = line_poly::prove(old, fresh, DEGREE, |x| self.maps.at(x))?;
        out.copy_from_slice(&q);
        Ok(())
    }

    /// Prove one application of the program from only the predecessor
    /// receipt at `count`. `witness` assigns every program word and starts
    /// at the predecessor's state. The predecessor is not decided here.
    /// Its claim is merged into the new terminal equation.
    pub fn advance(
        &self,
        count: Count,
        bytes: &[u8],
        witness: &[u64],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        let frame = self.read(count, bytes)?;
        self.program
            .check(&frame.work[..self.program.state_words()], witness)?;
        self.advance_frame(
            frame,
            count,
            witness,
            seed,
            |old, fresh, out| self.quotient(old, fresh, out),
            Ending::Open,
        )
    }

    /// Prove a candidate assignment without evaluating the program first,
    /// and delegate the line restriction. The inputs end in (b, s), and
    /// `out` holds ascending coefficients of the quotient by T(T+1),
    /// supplied before the merge draw. Neither the witness nor the
    /// quotient is trusted. A wrong one gives a receipt that `verify`
    /// rejects.
    pub fn advance_with_quotient(
        &self,
        count: Count,
        bytes: &[u8],
        witness: &[u64],
        seed: [u8; 32],
        fill: impl Fn(&[E], &[E], &mut [E]) -> Result<(), String>,
    ) -> Result<Vec<u8>, StepError> {
        let frame = self.read(count, bytes)?;
        self.advance_frame(frame, count, witness, seed, fill, Ending::Open)
    }

    fn advance_frame(
        &self,
        frame: Frame<'_>,
        count: Count,
        witness: &[u64],
        seed: [u8; 32],
        fill: impl Fn(&[E], &[E], &mut [E]) -> Result<(), String>,
        ending: Ending,
    ) -> Result<Vec<u8>, StepError> {
        if witness.len() != self.program.witness_words() {
            return Err(StepError::BadStatement("cycle witness length"));
        }
        let next = increment(count)?;
        let pins = self.public(
            &frame.outputs,
            &frame.anchor,
            count,
            &frame.carry,
            &frame.work,
        )?;
        let input = Input::read(&mut Reader::new(frame.proof), true)?;
        let m = &self.maps;
        let (child, id) = if count == [0; 5] {
            (&m.base, m.base_id)
        } else {
            (&m.step, m.step_id)
        };
        let job = Job {
            base: m.base_id,
            step: m.step_id,
            kind: kind(count),
            old: count,
            maps: Some(m),
            quotient: Some(&fill),
            program: &self.program,
            witness: Some(witness),
        };
        let c = compile_mode(child, id, &pins, &input, false, Phase::Step(job))
            .map_err(StepError::Prover)?;
        self.issue(&frame.outputs, next, &frame.anchor, c.assembly, c.public, seed, ending)
    }
}

#[path = "terminal.rs"]
mod terminal;
