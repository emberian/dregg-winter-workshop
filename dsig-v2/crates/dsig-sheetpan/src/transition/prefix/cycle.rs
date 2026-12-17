//! Fixed-width repetition over an SFQ1 anchor. A base adapter and one
//! recursive step share a message schedule but have distinct equations.
use super::super::{
    cycle_key as ck, cycle_key_wide as ckw, line_gate as gate, line_poly, pin_gate, uniform::Shape,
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
// bound the widest term by 1 + 7 + 28 + 43 = 79.
const DEGREE: usize = 80;
type Quotient<'a> = dyn Fn(&[E], &[E], &mut [E]) -> Result<(), String> + 'a;
pub(crate) const EXTRA: usize = 8 + 5 * WIDTH;
const WORK: usize = super::payment::WORDS;
const WORK_WIRE: &[u8; 4] = b"SCW1";
const WIDE_WIRE: &[u8; 4] = b"SC5W";
const WIRE: &[u8; 4] = b"SCY1";
pub(super) const SEGMENTS: [(&str, usize); 3] = [
    ("counter", ck::VARS),
    ("line", gate::VARS),
    ("pin", pin_gate::VARS),
];
pub(crate) fn extra(wide: bool) -> usize {
    EXTRA + if wide { 4 } else { 0 }
}

#[derive(Clone, Copy)]
pub(super) enum Phase<'a> {
    Plain,
    Base([u8; 50], Option<super::payment::Anchor>, bool),
    Step(Job<'a>),
}
#[derive(Clone, Copy)]
pub(super) struct Job<'a> {
    pub base: [u8; 50],
    pub step: [u8; 50],
    pub count: u64,
    pub(super) wide_old: Option<[u64; 5]>,
    maps: Option<&'a Maps>,
    quotient: Option<&'a Quotient<'a>>,
    pub(super) ops: Option<[u64; 8]>,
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
        if key.layout.bit_vars() != 27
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
    wide: bool,
) -> Result<(), String> {
    let layout = &a.key.layout;
    let spec = &mut a.key.spec;
    let counter = layout.id("counter").unwrap();
    let line = layout.id("line").unwrap();
    let at = layout.word_range(counter).start;
    a.words[at..at + 7].copy_from_slice(&digest_words(step));
    spec.dynamic_positions.extend(at..at + 7);
    let new_word = if wide { ckw::NEW_WORD } else { ck::NEW_WORD };
    let count_words = if wide { 5 } else { 1 };
    spec.dynamic_positions
        .extend(at + new_word..at + new_word + count_words);
    let mut first = StructWordRegion::new(counter, 0, if wide { ckw::VARS } else { ck::VARS } - 6);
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
        job: Job<'_>,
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
        let wide = job.wide_old.is_some();
        let base = public.len() - extra(wide);
        let spec = &mut key.spec;
        if spec.dynamic_positions.len() != public.len() {
            return Err("child cycle port count".into());
        }
        spec.dynamic_positions.truncate(base + 7);
        public.truncate(base + 7);
        let counter = key
            .layout
            .word_range(key.layout.id("counter").unwrap())
            .start;
        if wide {
            for i in 0..5 {
                spec.dynamic_positions.push(counter + ckw::NEW_WORD + i);
                public.push(a.words[counter + ckw::NEW_WORD + i]);
            }
        } else {
            spec.dynamic_positions.push(counter + ck::NEW_WORD);
            public.push(job.count + 1);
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
    let wide = job.wide_old.is_some();
    let count_words = if wide { 5 } else { 1 };
    if pins.len() < extra(wide) || q.len() > TAPS {
        return Err(format!("cycle geometry {} {}", pins.len(), q.len()));
    }
    let base = pins.len() - extra(wide);
    let line = layout.id("line").unwrap();
    let counter = layout.id("counter").unwrap();
    let old = decode(&pins[base + 7 + count_words..]);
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
    let nonzero = job.wide_old.map_or(job.count != 0, |xs| xs != [0; 5]);
    fresh[SELECT] = E::from_bit(nonzero);
    let mut flag = StructWordRegion::new(line, gate::VARS - 9, 3);
    for w in 1..5 {
        flag.push_xor(f + SELECT, 1, W::same(w));
    }
    spec.word_regions.push(flag);
    copy(
        spec,
        counter,
        line,
        &[(
            if wide {
                ckw::SELECTOR_WORD
            } else {
                ck::SELECTOR_WORD
            },
            (f + SELECT) * 8,
        )],
    );
    let mut pairs: Vec<_> = (0..7)
        .map(|i| (uni::compact_pin_word(base + i), ck::STEP_WORD + i))
        .collect();
    for i in 0..count_words {
        pairs.push((
            uni::compact_pin_word(base + 7 + i),
            if wide {
                ckw::OLD_WORD + i
            } else {
                ck::OLD_WORD
            },
        ));
    }
    copy(spec, main, counter, &pairs);
    pairs.clear();
    for j in 0..WIDTH {
        for limb in 0..5 {
            pairs.push((
                uni::compact_pin_word(base + 7 + count_words + j * 5 + limb),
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
            if nonzero { job.step } else { job.base },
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

/// The public anchor remains the first two query vectors and graph
/// outputs. No fresh coordinates or quotient coefficients are sent
/// separately at later steps. The 32-bit counter cannot wrap.
pub struct Cycle<'g, 'a> {
    first: ProjectedVerifier<'g, 'a>,
    bridge: Query,
    first_id: [u8; 50],
    maps: Maps,
    initial: Option<super::payment::Anchor>,
    wide: bool,
}

impl<'a> Graph<'a> {
    /// Pin the source balances and original frontier history. The first
    /// continuation block starts a separate, zero-origin request digest.
    pub fn register_payments(
        &self,
        initial: [u64; 3],
        history: State,
    ) -> Result<Cycle<'_, 'a>, StepError> {
        self.register_payments_mode(initial, history, false)
    }

    pub fn register_payments_wide(
        &self,
        initial: [u64; 3],
        history: State,
    ) -> Result<Cycle<'_, 'a>, StepError> {
        self.register_payments_mode(initial, history, true)
    }

    fn register_payments_mode(
        &self,
        initial: [u64; 3],
        history: State,
        wide: bool,
    ) -> Result<Cycle<'_, 'a>, StepError> {
        let first = self.register_projected()?;
        // first_values packs the folded statement, then copies its raw
        // pins. Locate a direct copy of the tip using the receiver's own
        // serializer, before reading any receipt. Seal and Pair have
        // different pin layouts. Ignore all packed statement bytes.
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
        let tip_pin = header
            + pins
                .windows(left.len())
                .enumerate()
                .skip(statement.len().div_ceil(8))
                .find_map(|(i, zero)| {
                    let range = i..i + left.len();
                    (zero == [0; 4] && lo[range.clone()] == left && hi[range] == right).then_some(i)
                })
                .ok_or(StepError::BadStatement("missing payment graph tip pins"))?;
        let anchor = super::payment::Anchor {
            initial,
            history,
            tip_pin,
        };
        Cycle::register(first, Some(anchor), wide).map_err(StepError::Verifier)
    }

    pub fn register_cycle(&self) -> Result<Cycle<'_, 'a>, StepError> {
        Cycle::register(self.register_projected()?, None, false).map_err(StepError::Verifier)
    }
}
fn normalized(c: &mut Compiled, shape: &Shape) -> Result<(), String> {
    let k = &mut c.assembly.key;
    shape.apply(&k.layout, &mut k.spec)
}

impl<'g, 'a> Cycle<'g, 'a> {
    fn register(
        first: ProjectedVerifier<'g, 'a>,
        initial: Option<super::payment::Anchor>,
        wide: bool,
    ) -> Result<Self, String> {
        let first_id = first.key.spec.spec_digest();
        let blank = vec![0; first.key.spec.dynamic_positions.len()];
        let seed = compile_mode(
            &first.key,
            first_id,
            &blank,
            &Input::dummy(&first.key)?,
            true,
            Phase::Base([0; 50], initial, wide),
        )?;
        let bridge = seed.query;
        let mut base = seed.assembly.key;
        let raw = base.spec.clone();
        let blank = vec![0; base.spec.dynamic_positions.len()];
        let mut shape = None;
        for _ in 0..10 {
            let base_id = base.spec.spec_digest();
            let job = Job {
                base: base_id,
                step: [0; 50],
                count: 0,
                wide_old: wide.then_some([0; 5]),
                maps: None,
                quotient: None,
                ops: initial.map(|_| [0; 8]),
            };
            let mut next = compile_mode(
                &base,
                base_id,
                &blank,
                &Input::dummy(&base)?,
                true,
                Phase::Step(job),
            )?;
            let union = Shape::union(&raw, &next.assembly.key.spec)?;
            if shape.as_ref() == Some(&union) {
                normalized(&mut next, &union)?;
                let step = next.assembly.key;
                let step_id = step.spec.spec_digest();
                let job = Job {
                    base: base_id,
                    step: step_id,
                    count: 1,
                    wide_old: wide.then_some([1, 0, 0, 0, 0]),
                    maps: None,
                    quotient: None,
                    ops: initial.map(|_| [0; 8]),
                };
                let mut check = compile_mode(
                    &step,
                    step_id,
                    &blank,
                    &Input::dummy(&step)?,
                    true,
                    Phase::Step(job),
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
                    first,
                    bridge,
                    first_id,
                    maps,
                    initial,
                    wide,
                });
            }
            base.spec = raw.clone();
            union.apply(&base.layout, &mut base.spec)?;
            shape = Some(union);
        }
        Err("no stable compact schedule".into())
    }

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

    fn public(
        &self,
        outputs: &[State],
        anchor: &[E],
        count: [u64; 5],
        carry: &[E],
        work: Option<&[u64; WORK]>,
    ) -> Result<Vec<u64>, StepError> {
        let (a, b) = anchor.split_at(self.first.query.len());
        let mut public = self.first_values(outputs, a)?;
        let k = &self.first.key;
        let answer = self
            .bridge
            .evaluate(&k.layout, &k.spec, self.first_id, &public, b)
            .map_err(StepError::Verifier)?;
        append_query(&mut public, b, answer);
        if let Some(work) = work {
            public.extend(work);
        }
        public.extend(digest_words(&self.maps.step_id));
        public.extend_from_slice(&count[..if self.wide { 5 } else { 1 }]);
        encode(&mut public, carry);
        Ok(public)
    }
}
struct Frame<'a> {
    outputs: Vec<State>,
    anchor: Vec<E>,
    carry: Vec<E>,
    work: Option<[u64; WORK]>,
    proof: &'a [u8],
}
fn increment_count(old: [u64; 5], wide: bool) -> Result<[u64; 5], StepError> {
    let mut out = old;
    if !wide {
        if old[1..] != [0; 4] {
            return Err(StepError::BadStatement("narrow counter words"));
        }
        let n: u32 = old[0]
            .try_into()
            .map_err(|_| StepError::BadStatement("counter exhausted"))?;
        out[0] = n
            .checked_add(1)
            .ok_or(StepError::BadStatement("cycle counter exhausted"))?
            .into();
    } else {
        let mut carry = 1u64;
        for word in &mut out {
            let (sum, overflow) = word.overflowing_add(carry);
            *word = sum;
            carry = overflow as u64;
        }
        if carry != 0 {
            return Err(StepError::BadStatement("cycle counter exhausted"));
        }
    }
    Ok(out)
}
impl Cycle<'_, '_> {
    fn read<'a>(
        &self,
        tip: State,
        count: [u64; 5],
        bytes: &'a [u8],
    ) -> Result<Frame<'a>, StepError> {
        let mut r = Reader::new(bytes);
        r.tag(if self.wide {
            WIDE_WIRE
        } else if self.initial.is_some() {
            WORK_WIRE
        } else {
            WIRE
        })
        .ok_or(StepError::Codec)?;
        for expected in count.into_iter().take(if self.wide { 5 } else { 1 }) {
            if r.word() != Some(expected) {
                return Err(StepError::BadStatement("wrong cycle count"));
            }
        }
        let outputs = read_outputs(&mut r, self.first.child.graph.nodes.len(), tip)?;
        let work = if self.initial.is_some() {
            let mut work = [0; WORK];
            for word in &mut work {
                *word = r.word().ok_or(StepError::Codec)?;
            }
            Some(work)
        } else {
            None
        };
        let anchor = r
            .exts(self.first.query.len() + self.bridge.len())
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

    pub fn verify(&self, tip: State, count: u32, bytes: &[u8]) -> Result<(), StepError> {
        if self.wide {
            return Err(StepError::BadStatement("wide count required"));
        }
        self.verify_count(tip, [count.into(), 0, 0, 0, 0], bytes)
    }

    pub fn verify_wide(&self, tip: State, count: [u64; 5], bytes: &[u8]) -> Result<(), StepError> {
        if !self.wide {
            return Err(StepError::BadStatement("narrow count required"));
        }
        self.verify_count(tip, count, bytes)
    }

    fn verify_count(&self, tip: State, count: [u64; 5], bytes: &[u8]) -> Result<(), StepError> {
        let frame = self.read(tip, count, bytes)?;
        let pins = self.public(
            &frame.outputs,
            &frame.anchor,
            count,
            &frame.carry,
            frame.work.as_ref(),
        )?;
        let key = if count == [0; 5] {
            &self.maps.base
        } else {
            &self.maps.step
        };
        key.verify_values(&pins, frame.proof)
            .map_err(StepError::Verifier)?;
        if self
            .maps
            .at(&frame.carry[..S])
            .map_err(StepError::Verifier)?
            != frame.carry[S]
        {
            return Err(StepError::Verifier("cycle terminal scalar".into()));
        }
        Ok(())
    }

    /// Decide a complete payment receipt against the receiver's ordered
    /// request digest and three expected balances. The digest is linked to
    /// each predecessor in the circuit's reserved Keccak row.
    pub fn verify_payments(
        &self,
        outputs: &[State],
        count: u32,
        bytes: &[u8],
        balances: [u64; 3],
        history: [u64; 4],
    ) -> Result<(), StepError> {
        if self.wide {
            return Err(StepError::BadStatement("wide count required"));
        }
        self.verify_payments_count(
            outputs,
            [count.into(), 0, 0, 0, 0],
            bytes,
            balances,
            history,
        )
    }

    pub fn verify_payments_wide(
        &self,
        outputs: &[State],
        count: [u64; 5],
        bytes: &[u8],
        balances: [u64; 3],
        history: [u64; 4],
    ) -> Result<(), StepError> {
        if !self.wide {
            return Err(StepError::BadStatement("narrow count required"));
        }
        self.verify_payments_count(outputs, count, bytes, balances, history)
    }

    fn verify_payments_count(
        &self,
        outputs: &[State],
        count: [u64; 5],
        bytes: &[u8],
        balances: [u64; 3],
        history: [u64; 4],
    ) -> Result<(), StepError> {
        if self.initial.is_none() {
            return Err(StepError::BadStatement("payment registration required"));
        }
        let tip = *outputs
            .last()
            .ok_or(StepError::BadStatement("missing tip"))?;
        let frame = self.read(tip, count, bytes)?;
        let work = frame.work.ok_or(StepError::Codec)?;
        if frame.outputs != outputs || work[..3] != balances || work[11..15] != history {
            return Err(StepError::BadStatement("payment request mismatch"));
        }
        self.verify_count(tip, count, bytes)
    }

    fn issue(
        &self,
        outputs: &[State],
        count: [u64; 5],
        anchor: &[E],
        mut c: Compiled,
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        normalized(&mut c, &self.maps.shape).map_err(StepError::Prover)?;
        let key = if count == [0; 5] {
            &self.maps.base
        } else {
            &self.maps.step
        };
        if !key.same_registration(&c.assembly.key) {
            return Err(StepError::BadStatement("cycle registration drift"));
        }
        let carry = decode(&c.public[c.public.len() - WIDTH * 5..]);
        let work: Option<[u64; WORK]> = self.initial.map(|_| {
            c.public[c.public.len() - extra(self.wide) - WORK..c.public.len() - extra(self.wide)]
                .try_into()
                .unwrap()
        });
        if self.public(outputs, anchor, count, &carry, work.as_ref())? != c.public {
            return Err(StepError::BadStatement("cycle statement drift"));
        }
        let proof = key
            .prove_values(&c.public, c.assembly.words, seed)
            .map_err(StepError::Prover)?;
        let mut w = Writer::new();
        w.tag(if self.wide {
            WIDE_WIRE
        } else if self.initial.is_some() {
            WORK_WIRE
        } else {
            WIRE
        });
        for value in count.into_iter().take(if self.wide { 5 } else { 1 }) {
            w.word(value);
        }
        for state in &outputs[..outputs.len() - 1] {
            for &x in state {
                w.word(x);
            }
        }
        if let Some(work) = work {
            for x in work {
                w.word(x);
            }
        }
        w.exts(anchor);
        w.exts(&carry);
        w.part(&proof);
        Ok(w.finish())
    }
    /// Consume an unverified SFQ1 as the witness of the base adapter.
    pub fn begin(&self, tip: State, bytes: &[u8], seed: [u8; 32]) -> Result<Vec<u8>, StepError> {
        let mut r = Reader::new(bytes);
        r.tag(TAG).ok_or(StepError::Codec)?;
        let outputs = read_outputs(&mut r, self.first.child.graph.nodes.len(), tip)?;
        let mut anchor = r.exts(self.first.query.len()).ok_or(StepError::Codec)?;
        let pins = self.first_values(&outputs, &anchor)?;
        let input = Input::read(&mut r, true)?;
        let c = compile_mode(
            &self.first.key,
            self.first_id,
            &pins,
            &input,
            false,
            Phase::Base(self.maps.step_id, self.initial, self.wide),
        )
        .map_err(StepError::Prover)?;
        anchor.extend_from_slice(&c.coords);
        self.issue(&outputs, [0; 5], &anchor, c, seed)
    }
    /// Prove one successor from only its predecessor. Do not decide
    /// the old claim here. It is merged into the new terminal equation.
    pub fn advance(
        &self,
        tip: State,
        count: u32,
        bytes: &[u8],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        if self.wide {
            return Err(StepError::BadStatement("wide count required"));
        }
        self.advance_impl(
            tip,
            [count.into(), 0, 0, 0, 0],
            bytes,
            seed,
            None,
            |old, fresh, out| {
                let q = line_poly::prove(old, fresh, DEGREE, |x| self.maps.at(x))?;
                out.copy_from_slice(&q);
                Ok(())
            },
        )
    }

    /// Delegate the line restriction. The inputs end in (b, s), and
    /// `out` holds ascending coefficients of the quotient by T(T+1).
    /// The callback supplies the coefficients before the merge draw.
    /// A wrong answer can give a locally valid proof with a false
    /// terminal claim. Always use `verify` on the final receipt.
    pub fn advance_with_quotient(
        &self,
        tip: State,
        count: u32,
        bytes: &[u8],
        seed: [u8; 32],
        fill: impl Fn(&[E], &[E], &mut [E]) -> Result<(), String>,
    ) -> Result<Vec<u8>, StepError> {
        if self.wide {
            return Err(StepError::BadStatement("wide count required"));
        }
        self.advance_impl(tip, [count.into(), 0, 0, 0, 0], bytes, seed, None, fill)
    }

    pub fn pay(
        &self,
        tip: State,
        count: u32,
        bytes: &[u8],
        ops: [u64; 8],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        if self.wide {
            return Err(StepError::BadStatement("wide count required"));
        }
        if self.initial.is_none() {
            return Err(StepError::BadStatement("payment registration required"));
        }
        self.advance_impl(
            tip,
            [count.into(), 0, 0, 0, 0],
            bytes,
            seed,
            Some(ops),
            |old, fresh, out| {
                let q = line_poly::prove(old, fresh, DEGREE, |x| self.maps.at(x))?;
                out.copy_from_slice(&q);
                Ok(())
            },
        )
    }

    pub fn pay_wide(
        &self,
        tip: State,
        count: [u64; 5],
        bytes: &[u8],
        ops: [u64; 8],
        seed: [u8; 32],
    ) -> Result<Vec<u8>, StepError> {
        if !self.wide || self.initial.is_none() {
            return Err(StepError::BadStatement(
                "wide payment registration required",
            ));
        }
        self.advance_impl(tip, count, bytes, seed, Some(ops), |old, fresh, out| {
            let q = line_poly::prove(old, fresh, DEGREE, |x| self.maps.at(x))?;
            out.copy_from_slice(&q);
            Ok(())
        })
    }

    fn advance_impl(
        &self,
        tip: State,
        count: [u64; 5],
        bytes: &[u8],
        seed: [u8; 32],
        ops: Option<[u64; 8]>,
        fill: impl Fn(&[E], &[E], &mut [E]) -> Result<(), String>,
    ) -> Result<Vec<u8>, StepError> {
        if self.initial.is_some() != ops.is_some() {
            return Err(StepError::BadStatement("wrong cycle work mode"));
        }
        let next = increment_count(count, self.wide)?;
        let frame = self.read(tip, count, bytes)?;
        let pins = self.public(
            &frame.outputs,
            &frame.anchor,
            count,
            &frame.carry,
            frame.work.as_ref(),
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
            count: count[0],
            wide_old: self.wide.then_some(count),
            maps: Some(m),
            quotient: Some(&fill),
            ops,
        };
        let c = compile_mode(child, id, &pins, &input, false, Phase::Step(job))
            .map_err(StepError::Prover)?;
        self.issue(&frame.outputs, next, &frame.anchor, c, seed)
    }
}
