//! N steps of one emitted step program as N lanes of one proof: the harness of `checked_lanes`
//! and `class_lanes`.
//!
//! A [`Template`] is the rows a lane proves, in one of the forms Lean emits for a step: the step's
//! own rows over its whole trace ([`Template::trace`]), or a slab circuit ([`Template::slbc`])
//! over the trace words its `.keep` map names, whose ports are either its public words (the slab
//! form, linear witness elimination) or, for the lane form, a `.forms` list in which each port
//! position is a lane word, a constant or a free value (Lean `Dsig.Compiler.SlabLinElim.PortForm`,
//! `PanZk.Zkvm.WordSlab.stepLanes_relation`).
//!
//! [`Lanes::solve`] runs the step from a start state, one call per lane, each lane starting in the
//! state the one before it left: the lanes are one chain. [`prove`] proves them with one
//! [`SimdWordAndCo`] (or [`RaggedSimdWordAndCo`]) and, when the template has a constant-one lane
//! word, one [`AdjacentLinkCo`] stating what connects them:
//!
//! * the chain: lane `u`'s output state words are lane `u + 1`'s input state words;
//! * the instructions: every lane's published words that are lane words, and its three link
//!   words, are the rows of a public table the receiver supplies;
//! * the ends: lane 0's input state is the public start state, the last lane's output state the
//!   public end state.
//!
//! Three words past the circuit's words (inside the lane's power-of-two stride, read by no row)
//! are the link's enables, each a public column: `NEXT` (1 in every lane but the last), `FIRST`
//! (1 in lane 0) and `LAST` (1 in the last lane). A link port's first value word is its enable and
//! is compared with the record's first word, the constant-one word: a lane word some row reads
//! alone and fixes to 1. A template without one proves the lanes' rows only (the family form).
//!
//! The positions of the lane form that are not lane words are the receiver's
//! ([`Template::receiver`]).
//!
//! A lane form with multiplication rows (Lean `mulRows`, each on four bare lane words `[a, b, lo,
//! hi]`: `a * b = lo + 2^64 hi`, [`LoadedSlabCircuit::word_and_mul_rows`]) proves them with one
//! [`IntMulCo::strided`] of shape [`MulShape::WORD`] over the lane segment: the template is the
//! rows' words within a lane, the stride the lane's, the count the lanes', so every lane's rows are
//! one group of one shape, on a mask segment of its own ([`MASK`]).
#![allow(dead_code)]

use std::collections::HashMap;
use std::sync::Arc;
use std::time::{Duration, Instant};

use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::XofRng;
use dsig_slab::adjacent_link::{PublicTable, RecordSource, StaticTarget};
use dsig_slab::word_ops::{RaggedRegionSpec, RaggedSimdWordAndCo, SimdWordAndCo, WordSystem};
use dsig_slab::hidden::{ApprovedHidingPayload, Coprocessor, HiddenProof};
use dsig_slab::{IntMulCo, MulShape};
use dsig_slab::zk::{ZkSlabProver, ZkSlabVerifier};
use dsig_slab::{
    AdjacentHost, AdjacentLinkCo, CoProver, CoVerifier, Layout, LinkPort, LoadedSlabCircuit, SegId, SlabProver, SlabVerifier, Wiring,
};
use panzk_zkvm::word_ivc::cycle::StepProgram;

// Every large table on transparent huge pages (`dsig_field::huge_alloc`): the provers' fresh
// tables fault once per 2 MiB (fail_lanes at 2^30 bits on persvati: a third of the page faults,
// 5% of the proving time at 1 and 3 threads).
dsig_field::huge_pages_allocator!();

pub const STATEMENT: &[u8] = b"panzk-zkvm/checked-lanes/v1";
pub const SEG: &str = "lanes";
/// The multiplier's mask segment, when the lanes have multiplication rows.
pub const MASK: &str = "mulmask";

/// Where one port position's value is in a lane (Lean `PortForm`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PortForm {
    Word(usize),
    Const(u64),
    /// A value of the lane that no word holds, named by its number.
    Free(u64),
}

pub fn u32s(bytes: &[u8]) -> Vec<usize> {
    bytes.chunks_exact(4).map(|b| u32::from_le_bytes(b.try_into().unwrap()) as usize).collect()
}

/// `.forms` (Lean `PanZk.Zkvm.LaneBytes.encodeForm`): per position a kind byte (0 word,
/// 1 constant, 2 free value) and a `u64` LE payload.
pub fn port_forms(bytes: &[u8]) -> Vec<PortForm> {
    assert_eq!(bytes.len() % 9, 0);
    bytes
        .chunks_exact(9)
        .map(|b| {
            let v = u64::from_le_bytes(b[1..].try_into().unwrap());
            match b[0] {
                0 => PortForm::Word(v as usize),
                1 => PortForm::Const(v),
                2 => PortForm::Free(v),
                k => panic!("port form kind {k}"),
            }
        })
        .collect()
}

/// The rows a lane proves, its ports and the lane geometry, all read from the emitted bytes.
pub struct Template {
    /// The step program that solves a lane's trace, when the lanes come from one.
    pub step: Option<StepProgram>,
    pub system: WordSystem,
    /// A slab circuit and, per lane word `k`, the trace word `keep[k]`.
    pub reduced: Option<(LoadedSlabCircuit, Vec<usize>)>,
    /// Per port position, state_in (`s`) ++ published (`p`) ++ state_out (`s`) [++ one extra
    /// word, the constant one], its form.
    pub ports: Vec<PortForm>,
    pub s: usize,
    pub p: usize,
    /// The state positions that are lane words on both sides, linked lane to lane, and their
    /// input and output words.
    pub chained: Vec<usize>,
    pub state_in: Vec<usize>,
    pub state_out: Vec<usize>,
    /// The published positions that are lane words, and their words.
    pub public_pos: Vec<usize>,
    pub public: Vec<usize>,
    /// The constant-one lane word: some row reads it alone, holds when it is 1 and fails when it
    /// is 0. `None`: the family form, no links.
    pub one: Option<usize>,
    /// The circuit's words; the link words are the three after them.
    pub words: usize,
    pub word_vars: usize,
    /// The lane words `[a, b, lo, hi]` of each multiplication row, `a * b = lo + 2^64 hi`.
    pub mul: Vec<[usize; 4]>,
}

impl Template {
    /// The step's own rows `system` over its whole trace, its ports its trace words.
    pub fn trace(step: StepProgram, system: WordSystem) -> Self {
        let ports = step.program().ports();
        let (s, p) = (ports.state_in.len(), ports.public.len());
        let words = ports.state_in.iter().chain(&ports.public).chain(&ports.state_out);
        let forms = words.map(|&w| PortForm::Word(w)).collect();
        Self::new(Some(step), system, None, forms, s, p)
    }

    /// Rows `system` whose lanes the caller makes, with `s` state and `p` published positions of
    /// forms `forms` ([`Template::check_ports`] checks each lane).
    pub fn rows(system: WordSystem, forms: Vec<PortForm>, s: usize, p: usize) -> Self {
        Self::new(None, system, None, forms, s, p)
    }

    /// A slab circuit of AND rows over the trace words `keep` names (every word, in order, when
    /// `None`), its ports its public words or, without public words, `forms`.
    pub fn slbc(step: StepProgram, slbc: &[u8], keep: Option<&[u8]>, forms: Option<&[u8]>) -> Self {
        let c = LoadedSlabCircuit::from_slbc_bytes(slbc).unwrap();
        assert!(c.is_word_and_only(), "a lane proves AND rows only");
        let keep = keep.map_or_else(|| (0..c.num_words()).collect(), u32s);
        assert_eq!(keep.len(), c.num_words());
        let forms = match forms {
            Some(bytes) => {
                assert_eq!(c.pub_io_len(), 0);
                port_forms(bytes)
            }
            None => c.pub_io_words().iter().map(|&w| PortForm::Word(w)).collect(),
        };
        let system = c.word_system().unrolled();
        let ports = step.program().ports();
        let (s, p) = (ports.state_in.len(), ports.public.len());
        Self::new(Some(step), system, Some((c, keep)), forms, s, p)
    }

    fn new(
        step: Option<StepProgram>,
        mut system: WordSystem,
        reduced: Option<(LoadedSlabCircuit, Vec<usize>)>,
        forms: Vec<PortForm>,
        s: usize,
        p: usize,
    ) -> Self {
        use PortForm::*;
        assert!(forms.len() == 2 * s + p || forms.len() == 2 * s + p + 1, "{} port positions", forms.len());
        // Lean `PanZk.Zkvm.WordSlab.chainOk forms s p`: a state position is a word on both sides
        // (linked), one constant on both sides, or one free value on both sides (passed through
        // every lane; the receiver checks it); anything else has no chain.
        let mut chained = Vec::new();
        for j in 0..s {
            match (forms[j], forms[s + p + j]) {
                (Word(_), Word(_)) => chained.push(j),
                (Const(a), Const(b)) => assert_eq!(a, b, "state position {j}: no step follows another"),
                (Free(a), Free(b)) if a == b => {}
                pair => panic!("state position {j}: no link for {pair:?}"),
            }
        }
        let word = |k: usize| match forms[k] {
            Word(w) => w,
            f => unreachable!("{f:?}"),
        };
        let state_in = chained.iter().map(|&j| word(j)).collect();
        let state_out = chained.iter().map(|&j| word(s + p + j)).collect();
        let public_pos: Vec<usize> = (0..p).filter(|&i| matches!(forms[s + i], Word(_))).collect();
        let public = public_pos.iter().map(|&i| word(s + i)).collect();

        let n = system.word_count;
        let one = (0..system.num_rows()).find_map(|r| {
            let mut read = (0..3).flat_map(|side| system.row_terms(r, side)).map(|t| t.word_index());
            let w = read.next()?;
            if read.any(|x| x != w) {
                return None;
            }
            let holds = |v: u64| {
                let mut words = vec![0u64; n];
                words[w] = v;
                let [a, b, c] = system.eval_row(r, &words);
                (a & b) ^ c == 0
            };
            (holds(1) && !holds(0)).then_some(w)
        });
        if one.is_some() {
            // Room for the link words: words past the circuit's, read by no row.
            system.word_count = n + 3;
        }
        let word_vars = system.transparent_word_vars();
        Self { step, system, reduced, ports: forms, s, p, chained, state_in, state_out, public_pos, public, one, words: n, word_vars, mul: Vec::new() }
    }

    /// The template with the multiplication rows `mul` (lane words `[a, b, lo, hi]` each).
    pub fn with_mul(mut self, mul: &[[usize; 4]]) -> Self {
        assert!(mul.iter().flatten().all(|&w| w < self.words), "a multiplication row reads a lane word");
        self.mul = mul.to_vec();
        self
    }

    /// One strided multiplier for every lane's multiplication rows: template the rows' words,
    /// stride the lane's words, count the lanes. `None` without multiplication rows.
    pub fn mul_co(&self, layout: &Layout, lane_vars: usize) -> Option<IntMulCo> {
        (!self.mul.is_empty()).then(|| {
            let template = self.mul.iter().flatten().map(|&w| w as u32).collect();
            IntMulCo::strided(layout, SEG, MASK, MulShape::WORD.into(), template, 0, 1 << self.word_vars, 1 << lane_vars).unwrap()
        })
    }

    pub fn step(&self) -> &StepProgram {
        self.step.as_ref().expect("a template of a step program")
    }

    pub fn next(&self) -> usize {
        self.words
    }
    pub fn first(&self) -> usize {
        self.words + 1
    }
    pub fn last(&self) -> usize {
        self.words + 2
    }

    /// The lane word of state position `j`, on the input side or the output side.
    pub fn state_word(&self, j: usize, output: bool) -> usize {
        match self.ports[if output { self.s + self.p + j } else { j }] {
            PortForm::Word(w) => w,
            f => panic!("state position {j} is {f:?}"),
        }
    }

    /// The port values of a step from `before` publishing `x` to `after`.
    fn io(&self, before: &[u64], x: &[u64], after: &[u64]) -> Vec<u64> {
        let extra = self.ports.len() - 2 * self.s - self.p;
        before.iter().chain(x).chain(after).copied().chain(std::iter::repeat_n(1, extra)).collect()
    }

    /// A lane's words from its solved trace `w`, which ran from `before` publishing `x` to
    /// `after`: the trace itself, or the words `keep` names, which satisfy the circuit (with the
    /// port values as its public words when it has them); the port forms hold.
    pub fn lane(&self, before: &[u64], x: &[u64], after: &[u64], w: &[u64]) -> Vec<u64> {
        let io = self.io(before, x, after);
        let lane = match &self.reduced {
            None => w.to_vec(),
            Some((c, keep)) => {
                let lane: Vec<u64> = keep.iter().map(|&k| w[k]).collect();
                c.check_witness(if c.pub_io_len() == 0 { &[] } else { &io }, &lane).unwrap();
                lane
            }
        };
        self.check_ports(&io, &lane).unwrap_or_else(|k| panic!("port position {k}"));
        lane
    }

    /// Lean `forms.map (eval w f) = s ++ x ++ t [++ extra]` for some free values `f`: a word
    /// position holds its lane word, a constant position its constant, positions naming one free
    /// value one value.
    pub fn check_ports(&self, io: &[u64], lane: &[u64]) -> Result<(), usize> {
        let mut free = HashMap::new();
        for (k, (&f, &v)) in self.ports.iter().zip(io).enumerate() {
            let holds = match f {
                PortForm::Word(w) => lane[w] == v,
                PortForm::Const(c) => c == v,
                PortForm::Free(f) => *free.entry(f).or_insert(v) == v,
            };
            if !holds {
                return Err(k);
            }
        }
        Ok(())
    }

    /// What the receiver checks itself, the port positions that are no lane word: Lean
    /// `PanZk.Zkvm.WordSlab.receiverOk forms s p start stop xs`. A constant state position holds
    /// its constant at the start and at the end; a free value a state position names holds the
    /// start's value at the first input position naming it (`throughPos`) at every state position
    /// naming it, at the start and the end, and at every lane's published positions naming it; a
    /// free value only published positions name holds the lane's value at the first of them
    /// (`ownPos`, `laneFree`); a constant published position holds its constant in every lane.
    /// With `chainOk` and the links, `stepLanes_chain` makes lane `u` a step from `boundary u` to
    /// `boundary (u + 1)`.
    pub fn receiver(&self, st: &Statement<'_>) -> Result<(), String> {
        use PortForm::*;
        let (s, p) = (self.s, self.p);
        let mut through = HashMap::new();
        for j in 0..s {
            let holds = match self.ports[j] {
                Word(_) => true,
                Const(c) => st.start[j] == c && st.end[j] == c,
                Free(f) => {
                    let v = *through.entry(f).or_insert(st.start[j]);
                    st.start[j] == v && st.end[j] == v
                }
            };
            if !holds {
                return Err(format!("state position {j}"));
            }
        }
        for (u, x) in st.public.iter().enumerate() {
            let mut own = HashMap::new();
            for (i, &xi) in x.iter().enumerate().take(p) {
                let holds = match self.ports[s + i] {
                    Word(_) => true,
                    Const(c) => xi == c,
                    Free(f) => match through.get(&f) {
                        Some(&v) => xi == v,
                        None => *own.entry(f).or_insert(xi) == xi,
                    },
                };
                if !holds {
                    return Err(format!("published position {i} of lane {u}"));
                }
            }
        }
        Ok(())
    }

    pub fn stride_vars(&self) -> usize {
        6 + self.word_vars
    }

    pub fn layout(&self, lane_vars: usize) -> Layout {
        let seg = (SEG, self.system.simd_segment_vars(lane_vars));
        if self.mul.is_empty() {
            Layout::new(&[seg]).unwrap()
        } else {
            Layout::new(&[seg, (MASK, MulShape::WORD.mask_segment_vars())]).unwrap()
        }
    }

    /// Words per lane: the circuit's, the stride's, the rows and the terms.
    pub fn describe(&self) -> String {
        format!(
            "{} words (stride 2^{}{}), {} rows (row vars {}), {} multiplication rows, {} terms, {} port positions ({} chained state words, {} published words)",
            self.words,
            self.word_vars,
            if self.one.is_some() { ", 3 link words" } else { ", no constant-one word: no links" },
            self.system.num_rows(),
            self.system.transparent_row_vars(),
            self.mul.len(),
            self.system.num_terms(),
            self.ports.len(),
            self.chained.len(),
            self.public_pos.len()
        )
    }
}

/// The start state, then per lane its published words, its words ([`Template::lane`]) and the
/// state it leaves.
#[derive(Clone)]
pub struct Lanes {
    pub start: Vec<u64>,
    pub public: Vec<Vec<u64>>,
    pub traces: Vec<Vec<u64>>,
    pub after: Vec<Vec<u64>>,
}

impl Lanes {
    /// `n` steps from `start`, lane `u` given the step's state and `inputs(u, attempt, state)`
    /// (the declared inputs after the state); an attempt the step has no trace for is followed
    /// by the next, up to 64.
    pub fn solve(tpl: &Template, start: Vec<u64>, n: usize, mut inputs: impl FnMut(usize, usize, &[u64]) -> Vec<u64>) -> Self {
        let (step, p) = (tpl.step(), tpl.step().program());
        let mut state = start.clone();
        let (mut public, mut traces, mut afters) = (Vec::with_capacity(n), Vec::with_capacity(n), Vec::with_capacity(n));
        for u in 0..n {
            let w = (0..64)
                .find_map(|attempt| {
                    let given: Vec<u64> = state.iter().copied().chain(inputs(u, attempt, &state)).collect();
                    let w = step.witness(&given).ok()?;
                    p.check(&state, &w).is_ok().then_some(w)
                })
                .unwrap_or_else(|| panic!("lane {u}: no step in 64 attempts"));
            let (x, after) = (p.public_of(&w), p.state_of(&w));
            traces.push(tpl.lane(&state, &x, &after, &w));
            public.push(x);
            afters.push(after.clone());
            state = after;
        }
        Lanes { start, public, traces, after: afters }
    }

    pub fn end(&self) -> &[u64] {
        self.after.last().unwrap()
    }

    pub fn statement(&self) -> Statement<'_> {
        Statement { public: &self.public, start: &self.start, end: self.end() }
    }
}

/// What a receiver is given: the published words of every lane, the start and the end state.
pub struct Statement<'a> {
    pub public: &'a [Vec<u64>],
    pub start: &'a [u64],
    pub end: &'a [u64],
}

/// The public instruction table: per lane `[1, NEXT, FIRST, LAST, published words..]` (the
/// published positions that are lane words).
fn instructions(tpl: &Template, public: &[Vec<u64>], lane_vars: usize) -> PublicTable {
    let n = public.len();
    let rows = (0..n)
        .map(|u| {
            let mut r = vec![1, u64::from(u + 1 < n), u64::from(u == 0), u64::from(u + 1 == n)];
            r.extend(tpl.public_pos.iter().map(|&i| public[u][i]));
            r
        })
        .collect();
    PublicTable { lane_vars, rows }
}

/// The links of statement `st`: the chain, the instruction table, the start and the end, over the
/// lane words of the chained state positions and of the published positions.
fn link(tpl: &Template, one: usize, layout: &Layout, lane_vars: usize, st: &Statement<'_>) -> AdjacentLinkCo {
    let seg = layout.id(SEG).unwrap();
    let host = |target, source, record: Vec<usize>, en: usize, values: &[usize]| AdjacentHost {
        seg,
        lane_vars,
        stride_vars: tpl.stride_vars(),
        target,
        source,
        record,
        ports: vec![LinkPort { en_word: en, addr_word: None, val_words: [en].iter().chain(values).copied().collect() }],
        chain: false,
    };
    let row = |state: &[u64]| {
        let r: Vec<u64> = [1].into_iter().chain(tpl.chained.iter().map(|&j| state[j])).collect();
        RecordSource::Public(Arc::new(PublicTable { lane_vars: 0, rows: vec![r] }))
    };
    let cols = |c: usize| (0..c).collect::<Vec<_>>();
    let own: Vec<usize> = [tpl.next(), tpl.first(), tpl.last()].iter().chain(&tpl.public).copied().collect();
    let s = tpl.chained.len();
    let table = instructions(tpl, st.public, lane_vars);
    let hosts = vec![
        // Lane u's output state is lane u + 1's input state.
        host(StaticTarget::Shift(1), RecordSource::Host, [one].iter().chain(&tpl.state_in).copied().collect(), tpl.next(), &tpl.state_out),
        // Lane u's link words and published words are row u of the instruction table.
        host(StaticTarget::Shift(0), RecordSource::Public(Arc::new(table)), cols(1 + own.len()), one, &own),
        // Lane 0 starts in the start state; the last lane ends in the end state.
        host(StaticTarget::Row(0), row(st.start), cols(1 + s), tpl.first(), &tpl.state_in),
        host(StaticTarget::Row(0), row(st.end), cols(1 + s), tpl.last(), &tpl.state_out),
    ];
    AdjacentLinkCo::new(layout, hosts).unwrap()
}

/// The committed words: lane `u` at `u << word_vars`, its link words when there are links, and
/// the multiplier's mask (uniform words) when there are multiplication rows.
pub fn table(tpl: &Template, layout: &Layout, lanes: &Lanes) -> Vec<u64> {
    let n = lanes.traces.len();
    let mut words = vec![0u64; layout.words()];
    let range = layout.word_range(layout.id(SEG).unwrap());
    let seg = &mut words[range];
    for (u, w) in lanes.traces.iter().enumerate() {
        let lane = &mut seg[u << tpl.word_vars..(u + 1) << tpl.word_vars];
        lane[..w.len()].copy_from_slice(w);
        if tpl.one.is_some() {
            lane[tpl.next()] = u64::from(u + 1 < n);
            lane[tpl.first()] = u64::from(u == 0);
            lane[tpl.last()] = u64::from(u + 1 == n);
        }
    }
    if let Some(mask) = layout.id(MASK) {
        let mut rng = XofRng::from_seed([0x6d; 32]);
        for w in &mut words[layout.word_range(mask)] {
            *w = rng.next_u64();
        }
    }
    words
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Form {
    Simd,
    Ragged,
}

#[derive(Default, Debug, Clone, Copy)]
pub struct Cost {
    pub commit: Duration,
    pub lanes: Duration,
    pub links: Duration,
    pub mul: Duration,
    pub wiring: Duration,
    pub open: Duration,
    pub verify: Duration,
    /// Of `verify`, the links' share.
    pub verify_links: Duration,
    pub lanes_bytes: usize,
    pub links_bytes: usize,
    pub mul_bytes: usize,
    pub wiring_bytes: usize,
    pub opening_bytes: usize,
    /// The first 8 bytes of a challenge the prover's transcript draws after the opening: it has
    /// absorbed every message, so two proofs of one statement with equal fingerprints sent the same
    /// messages (a prover change that should not change the proof keeps it).
    pub fingerprint: u64,
}

impl Cost {
    pub fn prove(&self) -> Duration {
        self.commit + self.lanes + self.mul + self.links + self.wiring + self.open
    }
    pub fn bytes(&self) -> usize {
        self.lanes_bytes + self.mul_bytes + self.links_bytes + self.wiring_bytes + self.opening_bytes
    }
}

/// The opening target of the transparent prover: `Everyday80`, or `Classical128` with
/// `LANES_TARGET=classical128` (the target of the lane measurements before 2026-12-17 18:45).
pub fn transparent_target() -> BinTarget {
    match std::env::var("LANES_TARGET").as_deref() {
        Ok("classical128") => BinTarget::Classical128,
        _ => BinTarget::Everyday80,
    }
}

/// Commit `words`, run `co`, the multiplier, the link (prover's, verifier's) and the wiring when
/// there are, open, verify.
pub fn run<C>(
    layout: &Layout,
    words: Vec<u64>,
    co: &C,
    bytes: impl Fn(&<C as CoProver>::Proof) -> usize,
    mul: Option<&IntMulCo>,
    link: Option<(&AdjacentLinkCo, &AdjacentLinkCo)>,
    wiring: Option<&Wiring>,
) -> Result<Cost, String>
where
    C: CoProver + CoVerifier<Proof = <C as CoProver>::Proof>,
    <C as CoProver>::Error: std::fmt::Debug,
    <C as CoVerifier>::Error: std::fmt::Debug,
{
    let target = transparent_target();
    let mut cost = Cost::default();
    let mut rng = XofRng::from_seed([0x5c; 32]);
    let mut t = BinTranscript::new(STATEMENT);
    let s = Instant::now();
    let mut sp = SlabProver::commit(layout.clone(), words, target, dsig_binfield::Destination::Offchain, STATEMENT, &mut t).map_err(|e| format!("commit {e:?}"))?;
    cost.commit = s.elapsed();
    let s = Instant::now();
    let lanes = sp.run(co, &mut rng, &mut t).map_err(|e| format!("lanes {e:?}"))?;
    cost.lanes = s.elapsed();
    let s = Instant::now();
    let muls = match mul {
        Some(m) => Some(sp.run(m, &mut rng, &mut t).map_err(|e| format!("mul {e:?}"))?),
        None => None,
    };
    cost.mul = s.elapsed();
    let s = Instant::now();
    let links = match link {
        Some((prover_link, _)) => Some(sp.run(prover_link, &mut rng, &mut t).map_err(|e| format!("links {e:?}"))?),
        None => None,
    };
    cost.links = s.elapsed();
    let s = Instant::now();
    let wired = match wiring {
        Some(w) => Some(sp.run(w, &mut rng, &mut t).map_err(|e| format!("wiring {e:?}"))?),
        None => None,
    };
    cost.wiring = s.elapsed();
    let s = Instant::now();
    let opening = sp.open(&mut t).map_err(|e| format!("open {e:?}"))?;
    cost.open = s.elapsed();
    cost.fingerprint = u64::from_le_bytes(t.challenge_bytes32()[..8].try_into().unwrap());
    cost.lanes_bytes = bytes(&lanes);
    cost.mul_bytes = muls.as_ref().map_or(0, |m| m.byte_len());
    cost.links_bytes = links.as_ref().map_or(0, |l| l.byte_len());
    cost.wiring_bytes = wired.as_ref().map_or(0, |w| w.byte_len());
    cost.opening_bytes = opening.byte_len();

    let s = Instant::now();
    let mut tv = BinTranscript::new(STATEMENT);
    let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, target, dsig_binfield::Destination::Offchain, STATEMENT, &mut tv).map_err(|e| format!("verify {e:?}"))?;
    sv.run(co, &lanes, &mut tv).map_err(|e| format!("verify lanes {e:?}"))?;
    if let (Some(m), Some(proof)) = (mul, &muls) {
        sv.run(m, proof, &mut tv).map_err(|e| format!("verify mul {e:?}"))?;
    }
    if let (Some((_, verifier_link)), Some(links)) = (link, &links) {
        let l = Instant::now();
        sv.run(verifier_link, links, &mut tv).map_err(|e| format!("verify links {e:?}"))?;
        cost.verify_links = l.elapsed();
    }
    if let (Some(w), Some(proof)) = (wiring, &wired) {
        sv.run(w, proof, &mut tv).map_err(|e| format!("verify wiring {e:?}"))?;
    }
    sv.finish(&opening, &mut tv).map_err(|e| format!("verify opening {e:?}"))?;
    cost.verify = s.elapsed();
    Ok(cost)
}

/// Prove the lanes in `form` and verify against the receiver's statement (the lanes' own when
/// `None`): the instruction table, start and end states it is given, which it first checks
/// itself ([`Template::receiver`]). Without a constant-one word the lanes' rows only.
pub fn prove(tpl: &Template, form: Form, lanes: &Lanes, words: Vec<u64>, receiver: Option<Statement<'_>>) -> Result<Cost, String> {
    prove_wired(tpl, form, lanes, words, receiver, None)
}

/// [`prove`] with one more coprocessor, a [`Wiring`] on the lanes' table.
pub fn prove_wired(
    tpl: &Template,
    form: Form,
    lanes: &Lanes,
    words: Vec<u64>,
    receiver: Option<Statement<'_>>,
    wiring: Option<&Wiring>,
) -> Result<Cost, String> {
    prove_in(tpl, form, Mode::Transparent, lanes, words, receiver, wiring)
}

/// Whether a proof hides the lanes' words: [`SlabProver`] (`Transparent`) or [`ZkSlabProver`]
/// under `Everyday80` with every coprocessor run hidden (`Hiding`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Transparent,
    Hiding,
}

impl Mode {
    /// `LANES_HIDING=1` selects [`Mode::Hiding`].
    pub fn from_env() -> Self {
        match std::env::var("LANES_HIDING").as_deref() {
            Ok("1") => Mode::Hiding,
            _ => Mode::Transparent,
        }
    }
}

/// [`prove_wired`] in `mode`.
pub fn prove_in(
    tpl: &Template,
    form: Form,
    mode: Mode,
    lanes: &Lanes,
    words: Vec<u64>,
    receiver: Option<Statement<'_>>,
    wiring: Option<&Wiring>,
) -> Result<Cost, String> {
    let n = lanes.traces.len();
    assert!(n.is_power_of_two() && n >= 2);
    let lane_vars = n.trailing_zeros() as usize;
    let layout = tpl.layout(lane_vars);
    let links = match tpl.one {
        Some(one) => {
            let st = receiver.unwrap_or_else(|| lanes.statement());
            tpl.receiver(&st).map_err(|e| format!("receiver {e}"))?;
            Some((link(tpl, one, &layout, lane_vars, &lanes.statement()), link(tpl, one, &layout, lane_vars, &st)))
        }
        None => {
            assert!(receiver.is_none(), "no links: nothing binds a statement");
            None
        }
    };
    let link = links.as_ref().map(|(p, v)| (p, v));
    let mul = tpl.mul_co(&layout, lane_vars);
    let mul = mul.as_ref();
    match (form, mode) {
        (Form::Simd, Mode::Transparent) => {
            let co = SimdWordAndCo::new(&layout, SEG, &tpl.system, lane_vars).unwrap();
            run(&layout, words, &co, |p| p.byte_len(), mul, link, wiring)
        }
        (Form::Simd, Mode::Hiding) => {
            let co = SimdWordAndCo::new(&layout, SEG, &tpl.system, lane_vars).unwrap();
            run_hiding(&layout, words, &co, mul, link, wiring)
        }
        (Form::Ragged, mode) => {
            let seg = layout.id(SEG).unwrap();
            assert_eq!(seg, SegId(0));
            let co = RaggedSimdWordAndCo::new(&layout, &[RaggedRegionSpec::new(seg, lane_vars, &tpl.system)]).unwrap();
            match mode {
                Mode::Transparent => run(&layout, words, &co, |p| p.byte_len(), mul, link, wiring),
                Mode::Hiding => run_hiding(&layout, words, &co, mul, link, wiring),
            }
        }
    }
}

/// Bytes of one hidden coprocessor proof: its field elements and what hiding adds.
fn hidden_bytes<P: ApprovedHidingPayload>(p: &HiddenProof<P>) -> usize {
    p.inner().payload_field_count().unwrap_or(0) * dsig_binfield::BIN_EXT_BYTES + p.added_bytes()
}

/// [`run`] in hiding mode: one [`ZkSlabProver`] (`Everyday80`, the uniform opening) with a mask
/// slot per coprocessor, every coprocessor run hidden, verified by a [`ZkSlabVerifier`].
pub fn run_hiding<C: Coprocessor>(
    layout: &Layout,
    words: Vec<u64>,
    co: &C,
    mul: Option<&IntMulCo>,
    link: Option<(&AdjacentLinkCo, &AdjacentLinkCo)>,
    wiring: Option<&Wiring>,
) -> Result<Cost, String>
where
    C::Error: std::fmt::Debug,
{
    let mut shapes = vec![co.hidden_shape(layout).mask_shape()];
    if let Some(m) = mul {
        shapes.push(m.hidden_shape(layout).mask_shape());
    }
    if let Some((l, _)) = link {
        shapes.push(l.hidden_shape(layout).mask_shape());
    }
    if let Some(w) = wiring {
        shapes.push(w.hidden_shape(layout).mask_shape());
    }
    let mut cost = Cost::default();
    let mut rng = XofRng::from_seed([0x5c; 32]);
    let mut t = BinTranscript::new(STATEMENT);
    let s = Instant::now();
    let mut zp = ZkSlabProver::commit_uniform(layout.clone(), &words, &shapes, STATEMENT, dsig_binfield::BinZkProfile::Everyday80, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut rng, &mut t).map_err(|e| format!("commit {e:?}"))?;
    drop(words);
    cost.commit = s.elapsed();
    let s = Instant::now();
    let lanes = zp.run_hidden(co, &mut rng, &mut t).map_err(|e| format!("lanes {e:?}"))?;
    cost.lanes = s.elapsed();
    let s = Instant::now();
    let muls = match mul {
        Some(m) => Some(zp.run_hidden(m, &mut rng, &mut t).map_err(|e| format!("mul {e:?}"))?),
        None => None,
    };
    cost.mul = s.elapsed();
    let s = Instant::now();
    let links = match link {
        Some((prover_link, _)) => Some(zp.run_hidden(prover_link, &mut rng, &mut t).map_err(|e| format!("links {e:?}"))?),
        None => None,
    };
    cost.links = s.elapsed();
    let s = Instant::now();
    let wired = match wiring {
        Some(w) => Some(zp.run_hidden(w, &mut rng, &mut t).map_err(|e| format!("wiring {e:?}"))?),
        None => None,
    };
    cost.wiring = s.elapsed();
    let s = Instant::now();
    let opening = zp.open_uniform(&mut t).map_err(|e| format!("open {e:?}"))?;
    cost.open = s.elapsed();
    cost.fingerprint = u64::from_le_bytes(t.challenge_bytes32()[..8].try_into().unwrap());
    cost.lanes_bytes = hidden_bytes(&lanes);
    cost.mul_bytes = muls.as_ref().map_or(0, hidden_bytes);
    cost.links_bytes = links.as_ref().map_or(0, hidden_bytes);
    cost.wiring_bytes = wired.as_ref().map_or(0, hidden_bytes);
    cost.opening_bytes = opening.byte_len();

    let s = Instant::now();
    let mut tv = BinTranscript::new(STATEMENT);
    let mut zv = ZkSlabVerifier::new_uniform(layout.clone(), &shapes, &opening, STATEMENT, dsig_binfield::BinZkProfile::Everyday80, &dsig_slab::zk::PlanChoice::Table(dsig_binfield::Destination::Offchain), &mut tv).map_err(|e| format!("verify {e:?}"))?;
    zv.run_hidden(co, &lanes, &mut tv).map_err(|e| format!("verify lanes {e:?}"))?;
    if let (Some(m), Some(proof)) = (mul, &muls) {
        zv.run_hidden(m, proof, &mut tv).map_err(|e| format!("verify mul {e:?}"))?;
    }
    if let (Some((_, verifier_link)), Some(links)) = (link, &links) {
        let l = Instant::now();
        zv.run_hidden(verifier_link, links, &mut tv).map_err(|e| format!("verify links {e:?}"))?;
        cost.verify_links = l.elapsed();
    }
    if let (Some(w), Some(proof)) = (wiring, &wired) {
        zv.run_hidden(w, proof, &mut tv).map_err(|e| format!("verify wiring {e:?}"))?;
    }
    zv.finish_uniform(&opening, &mut tv).map_err(|e| format!("verify opening {e:?}"))?;
    cost.verify = s.elapsed();
    Ok(cost)
}

/// The first word of lane 5 whose change breaks one of its rows, changed: the proof does not
/// verify.
pub fn changed_word_fails(tpl: &Template, ok: &Lanes, words_of: impl Fn(&Lanes) -> Vec<u64>, form: Form) {
    let lane = &ok.traces[5];
    let breaks = |w: usize| {
        let mut l = lane.clone();
        l[w] ^= 1;
        l.resize(tpl.system.word_count, 0);
        !tpl.system.eval_check(&l)
    };
    let w = (0..lane.len()).find(|&w| breaks(w)).expect("a word some row reads");
    let mut traces = ok.traces.clone();
    traces[5][w] ^= 1;
    let changed = Lanes { traces, ..ok.clone() };
    let e = prove(tpl, form, &changed, words_of(&changed), None).unwrap_err();
    assert!(e.starts_with("verify lanes"), "word {w} of lane 5, {form:?}: {e}");
}

pub fn peak_rss_kib() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    line.split_whitespace().nth(1)?.parse().ok()
}

pub fn sizes(var: &str) -> Vec<usize> {
    std::env::var(var).unwrap_or_else(|_| "16,256,4096".into()).split(',').map(|s| s.trim().parse().unwrap()).collect()
}

pub fn reps() -> usize {
    std::env::var("CHECKED_LANES_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3)
}

/// Prove `lanes(n)` for every `n` of `sizes`, with the wiring `wiring(n)` when there is one, best
/// of `reps`, and print one `LANES` line each: the prover's split, verification, proof bytes,
/// solving and filling, peak RSS.
pub fn lanes_cost(
    tpl: &Template,
    label: &str,
    form: Form,
    sizes: &[usize],
    reps: usize,
    lanes: impl Fn(usize) -> Lanes,
    wiring: impl Fn(usize) -> Option<Wiring>,
) {
    let threads = std::env::var("DSIG_THREADS").unwrap_or_else(|_| "default".into());
    let mode = Mode::from_env();
    let target = transparent_target();
    eprintln!("\ntemplate {label}: {}", tpl.describe());
    for &n in sizes {
        let s = Instant::now();
        let l = lanes(n);
        let solve = s.elapsed();
        let layout = tpl.layout(n.trailing_zeros() as usize);
        let s = Instant::now();
        let words = table(tpl, &layout, &l);
        let fill = s.elapsed();
        let wired = wiring(n);
        let mut best: Option<Cost> = None;
        let mut all = vec![];
        for rep in 0..reps {
            // With `DSIG_PAR_TRACE=1` the thread pool's calls of the last repetition (its proof and
            // verification) are printed by call site after its line.
            if rep + 1 == reps {
                dsig_field::par::trace_reset();
            }
            let c = prove_in(tpl, form, mode, &l, words.clone(), None, wired.as_ref()).unwrap();
            all.push(c.prove().as_secs_f64() * 1e3);
            if best.is_none_or(|b| c.prove() < b.prove()) {
                best = Some(c);
            }
        }
        let b = best.unwrap();
        let ms = |d: Duration| d.as_secs_f64() * 1e3;
        let peak = peak_rss_kib().map_or("n/a".into(), |k| format!("{:.1} MiB", k as f64 / 1024.0));
        eprintln!(
            "LANES template={label} form={form:?} mode={mode:?} target={target:?} threads={threads} n={n} committed_bits=2^{} prove_ms={:.3} commit_ms={:.3} lanes_ms={:.3} mul_ms={:.3} links_ms={:.3} wiring_ms={:.3} open_ms={:.3} verify_ms={:.3} verify_links_ms={:.3} bytes={} (lanes {} mul {} links {} wiring {} opening {}) solve_ms={:.3} fill_ms={:.3} peak_rss={peak} reps_ms={all:.3?} us_per_lane={:.3} fingerprint={:016x}",
            layout.bit_vars(),
            ms(b.prove()),
            ms(b.commit),
            ms(b.lanes),
            ms(b.mul),
            ms(b.links),
            ms(b.wiring),
            ms(b.open),
            ms(b.verify),
            ms(b.verify_links),
            b.bytes(),
            b.lanes_bytes,
            b.mul_bytes,
            b.links_bytes,
            b.wiring_bytes,
            b.opening_bytes,
            ms(solve),
            ms(fill),
            ms(b.prove()) * 1e3 / n as f64,
            b.fingerprint,
        );
        if let Some(calls) = dsig_field::par::trace_summary() {
            eprintln!("{calls}");
        }
    }
}
