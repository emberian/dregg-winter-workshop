//! The registered step program of the recursive cycle.
//!
//! A [`Program`] is a flat [`WordSystem`] (the rows of a Lean-emitted `WPRG`)
//! together with [`Ports`]: which witness words hold the predecessor state,
//! the successor state, the words this step publishes, and words fixed to
//! registered constants. Optional [`HashPort`]s constrain one-block
//! TurboSHAKE12 hashes between witness words. Everything else in the witness
//! is existential advice. The relation a Step key enforces is
//! `PanZk.Zkvm.CycleSound.Relation` of exactly these rows and ports.
//!
//! Every row is an index-for-index copy of a loaded row. This module adds
//! only equalities to the predecessor statement, the registered constants
//! and the rolling digest of the published words:
//!
//! ```text
//! digest' = chain(digest, public ‖ state')
//! ```
//!
//! where `chain` absorbs sixteen words at a time through one-block
//! TurboSHAKE12 with a 168-byte rate, carrying four words between blocks.
//! The step counter is bound separately and is not hashed.
//!
//! The public tail of a cycle statement is `state ‖ public ‖ digest`.
//!
//! [`Program::repeated`] registers `copies` consecutive applications in one
//! step. The rows are registered once over a lane axis: lane `l` holds the
//! complete trace of application `l`, every loaded row and fixed word holds
//! in every lane, and one shifted row per state word makes the state a lane
//! starts from the state the previous lane ends in. The digest is extended
//! once per lane, so a step of `k` copies leaves the state and digest that
//! `k` single steps leave, and its statement publishes the words of the last
//! application only. `PanZk.Zkvm.CycleLanes.step_iff` states this relation.
//! A receiver's work is independent of `copies`.
use super::standard_unified as uni;
use super::super::wrap::Rows;
use crate::circuit::StepError;
use crate::structured::{LinkRangeRule, StructWordLin as W, StructWordRegion, StructWordTerm as T};
use crate::transition::HashPort;
use crate::unified::UnifiedStepSpec;
use dsig_field::keccak::keccak_p12;
use dsig_slab::word_ops::{ShiftOp, WordCircuitBundle, WordSystem};
use dsig_slab::{Layout, SegId};

pub type Digest = [u64; 4];
/// Message words absorbed by one digest block after the carried digest.
const CHUNK: usize = 16;
/// Largest work segment: 2^19 words. The 27-variable table has 41.4M free
/// bits beside the verifier's own segments, so one 2^25-bit segment fits.
/// A 28-variable table has room for more, which this bound does not use.
/// Lanes and the words of one lane are each rounded up to a power of two.
pub const MAX_VARS: usize = 25;

/// Witness word indices of a registered program.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ports {
    /// Linked to the predecessor's public state.
    pub state_in: Vec<usize>,
    /// Published as the successor state. Same length as `state_in`.
    pub state_out: Vec<usize>,
    /// Published and absorbed into the rolling digest at each step:
    /// requests, results, or both.
    pub public: Vec<usize>,
    /// Words equal to registered constants in every step.
    pub fixed: Vec<(usize, u64)>,
}

/// Where the first state comes from. Both are fixed at registration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Start {
    /// The Base key fixes the state to these words.
    Constant(Vec<u64>),
    /// The Base key links a four-word state to the anchor graph's tip,
    /// so the cycle continues the anchored history.
    Tip,
}

#[derive(Clone, Debug)]
pub struct Program {
    system: WordSystem,
    ports: Ports,
    hashes: Vec<HashPort>,
    copies: usize,
    // Statement words after the public ones that this program fixes to
    // zero, so that it shares a statement width with another program.
    pad: usize,
    word_vars: usize,
    vars: usize,
}

/// What a registration can hold and what this program uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capacity {
    /// Words, registered rows and terms of one application.
    pub words: usize,
    pub rows: usize,
    pub terms: usize,
    /// Applications in one step.
    pub copies: usize,
    pub state_words: usize,
    pub public_words: usize,
    /// Keccak rows of one step, over all applications.
    pub hashes: usize,
    pub digest_blocks: usize,
    pub segment_vars: usize,
}

/// Domain byte of a digest block of a Step.
const STEP_DOMAIN: u64 = 0x1f;
/// Domain byte of a digest block of a Join, so that no Join block is a
/// Step block of another message.
const JOIN_DOMAIN: u64 = 0x1e;

fn block(prev: Digest, chunk: &[u64], domain: u64) -> [u64; 25] {
    let mut state = [0; 25];
    state[..4].copy_from_slice(&prev);
    state[4..4 + chunk.len()].copy_from_slice(chunk);
    state[4 + chunk.len()] ^= domain;
    state[20] ^= 1 << 63;
    state
}

// Padding constant of input word `i` in a digest block with `len` message
// words. Words below 4 + len are linked, not constant.
fn pad(len: usize, i: usize, domain: u64) -> u64 {
    let mut v = 0;
    if i == 4 + len {
        v ^= domain;
    }
    if i == 20 {
        v ^= 1 << 63;
    }
    v
}

fn chain(old: Digest, message: &[u64], domain: u64) -> Digest {
    message.chunks(CHUNK).fold(old, |prev, chunk| {
        let mut s = block(prev, chunk, domain);
        keccak_p12(&mut s);
        s[..4].try_into().unwrap()
    })
}

impl Program {
    /// Use the header convention of a Lean `WPRG`: the declared inputs are
    /// the state followed by this step's public words, and the declared
    /// outputs are the next state. Integer-multiply rows are not lowered.
    pub fn from_lean_wprg(bytes: &[u8]) -> Result<Self, StepError> {
        Self::from_lean_wprg_hashed(bytes, &[])
    }

    /// [`Self::from_lean_wprg`] with the hash ports Lean emitted beside the
    /// circuit: twelve little-endian 32-bit word indices for each port,
    /// eight inputs then four outputs.
    pub fn from_lean_wprg_hashed(bytes: &[u8], ports: &[u8]) -> Result<Self, StepError> {
        if ports.len() % 48 != 0 {
            return Err(StepError::Codec);
        }
        let hashes: Vec<HashPort> = ports
            .chunks_exact(48)
            .map(|port| {
                let word = |i: usize| {
                    u32::from_le_bytes(port[4 * i..4 * i + 4].try_into().unwrap()) as usize
                };
                HashPort {
                    input: core::array::from_fn(word),
                    output: core::array::from_fn(|i| word(8 + i)),
                }
            })
            .collect();
        let bundle =
            WordCircuitBundle::from_lean_wprg_bytes(bytes).map_err(|_| StepError::Codec)?;
        let state = bundle.output_words;
        if bundle.input_words < state {
            return Err(StepError::BadStatement("fewer inputs than state words"));
        }
        let ports = Ports {
            state_in: (0..state).collect(),
            state_out: (bundle.output_offset..bundle.output_offset + state).collect(),
            public: (state..bundle.input_words).collect(),
            fixed: vec![],
        };
        Self::from_bundle(bundle, ports, &hashes)
    }

    /// The header convention of a Lean `WPRG` that a Join key runs
    /// (`PanZk.Zkvm.CycleSound.JoinRelation`): the declared inputs are the
    /// left child's state, the right child's state, then the words the
    /// Join publishes, and the declared outputs are the joined state.
    pub fn join_from_lean_wprg(bytes: &[u8]) -> Result<Self, StepError> {
        let bundle =
            WordCircuitBundle::from_lean_wprg_bytes(bytes).map_err(|_| StepError::Codec)?;
        let state = bundle.output_words;
        if bundle.input_words < 2 * state {
            return Err(StepError::BadStatement("fewer inputs than two states"));
        }
        let ports = Ports {
            state_in: (0..2 * state).collect(),
            state_out: (bundle.output_offset..bundle.output_offset + state).collect(),
            public: (2 * state..bundle.input_words).collect(),
            fixed: vec![],
        };
        Self::from_bundle(bundle, ports, &[])
    }

    /// Register a decoded circuit under explicit ports.
    pub fn from_bundle(
        bundle: WordCircuitBundle,
        ports: Ports,
        hashes: &[HashPort],
    ) -> Result<Self, StepError> {
        bundle.validate().map_err(|_| StepError::Codec)?;
        if !bundle.mul_rows.is_empty() {
            return Err(StepError::BadStatement("integer-multiply rows unsupported"));
        }
        Self::new(bundle.and_system, ports, hashes)
    }

    pub fn new(system: WordSystem, ports: Ports, hashes: &[HashPort]) -> Result<Self, StepError> {
        let n = system.word_count;
        let bad = StepError::BadStatement("invalid cycle program ports");
        if !system.blocks.is_empty() || system.validate().is_err() {
            return Err(StepError::BadStatement("expected a flat word system"));
        }
        let mut seen = vec![false; n];
        // Published positions are distinct statement words.
        for &i in ports.state_out.iter().chain(&ports.public) {
            if i >= n || std::mem::replace(&mut seen[i], true) {
                return Err(bad);
            }
        }
        if ports.state_in.is_empty()
            || ports.state_in.len() != ports.state_out.len()
            || ports.state_in.iter().any(|&i| i >= n)
            || ports.fixed.iter().any(|&(i, _)| i >= n)
            || hashes
                .iter()
                .any(|h| h.input.iter().chain(&h.output).any(|&i| i >= n))
        {
            return Err(bad);
        }
        let word_vars = (n + 4).next_power_of_two().max(64).ilog2() as usize;
        if 6 + word_vars > MAX_VARS {
            return Err(StepError::BadStatement("cycle program exceeds 2^19 words"));
        }
        Ok(Self {
            system,
            ports,
            hashes: hashes.to_vec(),
            copies: 1,
            pad: 0,
            word_vars,
            vars: 6 + word_vars,
        })
    }

    /// Apply this program `copies` times in one step. Application `l + 1`
    /// starts from the state application `l` ends in. The statement keeps
    /// its shape: the final state, the words the last application
    /// publishes, and the digest extended once per application.
    pub fn repeated(mut self, copies: usize) -> Result<Self, StepError> {
        if copies == 0 || self.copies != 1 {
            return Err(StepError::BadStatement("invalid copy count"));
        }
        let vars = 6 + self.word_vars + copies.next_power_of_two().ilog2() as usize;
        if vars > MAX_VARS {
            return Err(StepError::BadStatement("cycle program exceeds 2^19 words"));
        }
        self.copies = copies;
        self.vars = vars;
        Ok(self)
    }

    /// Applications in one step.
    pub fn copies(&self) -> usize {
        self.copies
    }

    /// Give the statement `public` public words: this program's own,
    /// then words it fixes to zero. A Step program and a Join program of
    /// one registration share a statement width this way. The digest
    /// absorbs only the program's own words.
    pub(super) fn padded(mut self, public: usize) -> Result<Self, StepError> {
        let pad = public
            .checked_sub(self.public_words())
            .ok_or(StepError::BadStatement("statement narrower than the program"))?;
        let n = self.system.word_count;
        let word_vars = (n + 4 + pad).next_power_of_two().max(64).ilog2() as usize;
        let vars = 6 + word_vars + self.copies.next_power_of_two().ilog2() as usize;
        if vars > MAX_VARS {
            return Err(StepError::BadStatement("cycle program exceeds 2^19 words"));
        }
        self.pad = pad;
        self.word_vars = word_vars;
        self.vars = vars;
        Ok(self)
    }

    pub fn ports(&self) -> &Ports {
        &self.ports
    }
    pub fn state_words(&self) -> usize {
        self.ports.state_in.len()
    }
    pub fn public_words(&self) -> usize {
        self.ports.public.len()
    }
    /// Witness length expected by `Cycle::advance`: the complete trace of
    /// each application, in order.
    pub fn witness_words(&self) -> usize {
        self.copies * self.system.word_count
    }
    /// The trace of application `copy` in a step witness.
    pub fn trace<'w>(&self, witness: &'w [u64], copy: usize) -> &'w [u64] {
        let n = self.system.word_count;
        &witness[copy * n..(copy + 1) * n]
    }
    /// Length of `state ‖ public ‖ digest` in a cycle statement,
    /// including public words fixed to zero.
    pub fn statement_words(&self) -> usize {
        self.ports.state_out.len() + self.public_words() + self.pad + 4
    }
    pub(super) fn vars(&self) -> usize {
        self.vars
    }
    fn digest_blocks(&self) -> usize {
        (self.state_words() + self.public_words()).div_ceil(CHUNK)
    }
    // Work words fixed to zero: four, which the Base key publishes as the
    // empty digest, then the statement's padding.
    fn zero(&self) -> usize {
        self.system.word_count
    }
    fn zeros(&self) -> std::ops::Range<usize> {
        self.zero()..self.zero() + 4 + self.pad
    }
    // Statement order after the state: public words, padding, digest.
    fn padding(&self) -> std::ops::Range<usize> {
        self.zero() + 4..self.zero() + 4 + self.pad
    }

    pub fn capacity(&self) -> Capacity {
        Capacity {
            words: self.system.word_count,
            rows: self.system.num_rows(),
            terms: self.system.num_terms(),
            copies: self.copies,
            state_words: self.state_words(),
            public_words: self.public_words(),
            hashes: self.copies * self.hashes.len(),
            digest_blocks: self.copies * self.digest_blocks(),
            segment_vars: self.vars,
        }
    }

    /// The digest after one application, as the registered Keccak rows
    /// compute it. A step of `copies` applications extends it once for each.
    pub fn digest(&self, old: Digest, public: &[u64], state: &[u64]) -> Result<Digest, StepError> {
        if public.len() != self.public_words() || state.len() != self.state_words() {
            return Err(StepError::BadStatement("cycle digest shape"));
        }
        let message: Vec<u64> = public.iter().chain(state).copied().collect();
        Ok(chain(old, &message, STEP_DOMAIN))
    }

    /// The digest of a Join, as the registered Keccak rows compute it
    /// from the two children's digests, the words the Join publishes and
    /// the joined state. `state` is the output state: half the declared
    /// input.
    pub fn join_digest(
        &self,
        left: Digest,
        right: Digest,
        public: &[u64],
        state: &[u64],
    ) -> Result<Digest, StepError> {
        if public.len() != self.public_words() || 2 * state.len() != self.state_words() {
            return Err(StepError::BadStatement("cycle digest shape"));
        }
        let message: Vec<u64> = right.iter().chain(public).chain(state).copied().collect();
        Ok(chain(left, &message, JOIN_DOMAIN))
    }

    /// The state after the last application of a step witness.
    pub fn state_of(&self, witness: &[u64]) -> Vec<u64> {
        self.state_at(witness, self.copies - 1)
    }
    /// The words the last application of a step witness publishes.
    pub fn public_of(&self, witness: &[u64]) -> Vec<u64> {
        self.public_at(witness, self.copies - 1)
    }
    pub fn state_at(&self, witness: &[u64], copy: usize) -> Vec<u64> {
        let w = self.trace(witness, copy);
        self.ports.state_out.iter().map(|&i| w[i]).collect()
    }
    pub fn public_at(&self, witness: &[u64], copy: usize) -> Vec<u64> {
        let w = self.trace(witness, copy);
        self.ports.public.iter().map(|&i| w[i]).collect()
    }

    /// Evaluate the registered relation on a complete witness. A prover
    /// uses this before spending a proof. Receivers never rely on it.
    pub fn check(&self, old: &[u64], witness: &[u64]) -> Result<(), StepError> {
        if witness.len() != self.witness_words() {
            return Err(StepError::BadStatement("cycle witness length"));
        }
        let mut state = old.to_vec();
        for copy in 0..self.copies {
            let w = self.trace(witness, copy);
            if self.ports.state_in.iter().map(|&i| w[i]).ne(state.iter().copied()) {
                return Err(StepError::BadStatement("witness does not start at the old state"));
            }
            if self.ports.fixed.iter().any(|&(i, v)| w[i] != v) {
                return Err(StepError::BadStatement("witness differs from a fixed word"));
            }
            if !self.system.eval_check(w) {
                return Err(StepError::BadStatement("unsatisfied step program"));
            }
            for h in &self.hashes {
                if h.permutation(w).1[..4] != h.output.map(|i| w[i]) {
                    return Err(StepError::BadStatement("incorrect program hash"));
                }
            }
            state = self.state_at(witness, copy);
        }
        Ok(())
    }

    // The loaded rows and the registered constants in every lane, the zero
    // words, and the state carried from each lane to the next.
    fn region(&self, seg: SegId) -> StructWordRegion {
        let k = self.copies;
        let mut reg = StructWordRegion::new(seg, self.vars - 6 - self.word_vars, self.word_vars);
        let sys = &self.system;
        for row in 0..sys.num_rows() {
            let [a, b, c] = core::array::from_fn(|side| W {
                terms: sys
                    .row_terms(row, side)
                    .iter()
                    .map(|t| T::same(t.word_idx, t.shift_op()))
                    .collect(),
                constant: sys.consts[row][side],
            });
            reg.push_and(0, k, a, b, c);
        }
        for &(i, v) in &self.ports.fixed {
            reg.push_xor(0, k, W::same(i as u32).with_const(v));
        }
        for i in self.zeros() {
            reg.push_xor(0, 1, W::same(i as u32));
        }
        if k > 1 {
            for (&i, &o) in self.ports.state_in.iter().zip(&self.ports.state_out) {
                reg.push_xor(
                    1,
                    k - 1,
                    W::same(i as u32).with_term(T::shifted(o as u32, ShiftOp::Id, -1)),
                );
            }
        }
        reg
    }

    fn segment(&self, layout: &Layout, name: &str) -> Result<SegId, String> {
        let seg = layout.id(name).ok_or("missing work segment")?;
        if layout.segment(seg).vars != self.vars {
            return Err("work segment width".into());
        }
        Ok(seg)
    }
}

fn link(
    spec: &mut UnifiedStepSpec,
    src: (SegId, usize),
    dst: (SegId, usize),
    pairs: Vec<(usize, usize)>,
) {
    link_each(spec, src, dst, 1, (0, 0), pairs)
}

// The same word pairs at `count` positions, `1 << strides.0` source words
// and `1 << strides.1` destination words apart. One position has no stride.
fn link_each(
    spec: &mut UnifiedStepSpec,
    src: (SegId, usize),
    dst: (SegId, usize),
    count: usize,
    strides: (usize, usize),
    pairs: Vec<(usize, usize)>,
) {
    let strides = if count == 1 { (0, 0) } else { strides };
    for group in pairs.chunks(240) {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: src.0,
            src_word_base: src.1,
            src_stride_log: strides.0,
            dst_seg: dst.0,
            dst_word_base: dst.1,
            dst_stride_log: strides.1,
            count,
            word_pairs: group.to_vec(),
        });
    }
}

// The common KeccakCo covers every row of the tree segment. Program
// instances sit directly below the Merkle range and above the duplex.
fn tree(
    layout: &Layout,
    spec: &UnifiedStepSpec,
    rows: Rows,
    first: usize,
) -> Result<SegId, String> {
    let tree = layout.id("tree").ok_or("missing tree segment")?;
    if layout.word_range(tree).len() != 2 * rows.instances * 32
        || spec
            .transcript
            .as_ref()
            .is_some_and(|t| t.keccak_seg != tree || t.t_calls > first)
    {
        return Err("program hashes collide with the transcript rows".into());
    }
    Ok(tree)
}

// `row` is the whole tree segment: inputs, then as many outputs.
fn fill(row: &mut [u64], instance: usize, mut state: [u64; 25]) -> Digest {
    let input = instance * 32;
    let output = row.len() / 2 + input;
    row[input..input + 25].copy_from_slice(&state);
    row[input + 25..input + 32].fill(0);
    keccak_p12(&mut state);
    row[output..output + 25].copy_from_slice(&state);
    row[output + 25..output + 32].fill(0);
    state[..4].try_into().unwrap()
}

/// Base key: publish the first state, zero public words and the empty
/// digest. `tip_pin` locates the anchor tip among the child's pins.
pub(super) fn base(
    layout: &Layout,
    main: SegId,
    program: &Program,
    start: &Start,
    tip_pin: usize,
    pins: &[u64],
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    public: &mut Vec<u64>,
) -> Result<(), String> {
    let seg = program.segment(layout, "work")?;
    let range = layout.word_range(seg);
    let p = &program.ports;
    let mut reg = StructWordRegion::new(seg, 0, program.vars - 6);
    let w = &mut words[range.clone()];
    w.fill(0);
    match start {
        Start::Constant(values) => {
            if values.len() != p.state_out.len() {
                return Err("initial state length".into());
            }
            for (&i, &v) in p.state_out.iter().zip(values) {
                w[i] = v;
                reg.push_xor(0, 1, W::same(i as u32).with_const(v));
            }
        }
        Start::Tip => {
            if p.state_out.len() != 4 || tip_pin + 4 > pins.len() {
                return Err("a tip start needs a four-word state".into());
            }
            for (j, &i) in p.state_out.iter().enumerate() {
                w[i] = pins[tip_pin + j];
            }
            link(
                spec,
                (main, 0),
                (seg, 0),
                (0..4)
                    .map(|j| (uni::compact_pin_word(tip_pin + j), p.state_out[j]))
                    .collect(),
            );
        }
    }
    let digest = [0, 1, 2, 3].map(|j| program.zero() + j);
    for i in p.public.iter().copied().chain(digest).chain(program.padding()) {
        reg.push_xor(0, 1, W::same(i as u32));
    }
    spec.word_regions.push(reg);
    for i in p
        .state_out
        .iter()
        .chain(&p.public)
        .copied()
        .chain(program.padding())
        .chain(digest)
    {
        spec.dynamic_positions.push(range.start + i);
        public.push(words[range.start + i]);
    }
    Ok(())
}

/// Step key: run the program from the child's state and publish the new
/// state, this step's public words and the extended digest. `at` is the
/// first work word in the child's pins and in `public`.
#[allow(clippy::too_many_arguments)]
pub(super) fn step(
    layout: &Layout,
    main: SegId,
    program: &Program,
    witness: Option<&[u64]>,
    rows: Rows,
    pins: &[u64],
    at: usize,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    public: &mut [u64],
) -> Result<(), String> {
    apply(
        layout, "work", &[(main, pins)], program, witness, rows, at, words, spec, public,
    )
}

/// Join key: run the join program from the two children's states, the
/// left child's then the right child's, and publish the joined state, the
/// Join's public words and the digest of the two children's digests with
/// them. Both children's statements hold their work words at `at`.
#[allow(clippy::too_many_arguments)]
pub(super) fn join(
    layout: &Layout,
    children: [(SegId, &[u64]); 2],
    program: &Program,
    witness: Option<&[u64]>,
    rows: Rows,
    at: usize,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    public: &mut [u64],
) -> Result<(), String> {
    if program.copies != 1 {
        return Err("a join program runs once".into());
    }
    apply(
        layout, "join", &children, program, witness, rows, at, words, spec, public,
    )
}

// One child is a Step and two are a Join. The children's states fill the
// program's declared input in order. The digest chain starts from the
// first child's digest. A second child's digest is the first four words
// of the message, under the Join domain byte.
#[allow(clippy::too_many_arguments)]
fn apply(
    layout: &Layout,
    name: &str,
    children: &[(SegId, &[u64])],
    program: &Program,
    witness: Option<&[u64]>,
    rows: Rows,
    at: usize,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    public: &mut [u64],
) -> Result<(), String> {
    let seg = program.segment(layout, name)?;
    let range = layout.word_range(seg);
    let p = &program.ports;
    let (main, pins) = children[0];
    // Words of one child's state, of the statement's public part
    // (padding included) and of this program's own public words.
    let s = p.state_out.len();
    let m = p.public.len() + program.pad;
    let join = children.len() == 2;
    if p.state_in.len() != children.len() * s
        || children
            .iter()
            .any(|(_, pins)| at + s + m + 4 > pins.len() || pins.len() != public.len())
    {
        return Err("work pins".into());
    }
    let n = program.system.word_count;
    let k = program.copies;
    let stride = 1usize << program.word_vars;
    words[range.clone()].fill(0);
    if let Some(witness) = witness {
        if witness.len() != k * n {
            return Err("cycle witness length".into());
        }
        for copy in 0..k {
            let to = range.start + copy * stride;
            words[to..to + n].copy_from_slice(program.trace(witness, copy));
        }
    }
    spec.word_regions.push(program.region(seg));
    for (c, &(child, _)) in children.iter().enumerate() {
        link(
            spec,
            (child, 0),
            (seg, 0),
            (0..s)
                .map(|i| (uni::compact_pin_word(at + i), p.state_in[c * s + i]))
                .collect(),
        );
    }

    // Keccak rows, column-major: block j of application c is row
    // first + j * k + c, and port q of application c follows all blocks at
    // row hash0 + q * k + c. Each column is one strided link.
    let (domain, lead) = if join { (JOIN_DOMAIN, 4) } else { (STEP_DOMAIN, 0) };
    // Message words: a second child's digest, linked from its pins, then
    // the program's public words and new state, linked from the work.
    let message: Vec<usize> = p.public.iter().chain(&p.state_out).copied().collect();
    let length = lead + message.len();
    let blocks = length.div_ceil(CHUNK);
    let ports = program.hashes.len();
    let first = rows
        .base
        .checked_sub(k * (blocks + ports))
        .ok_or("too many program hashes")?;
    let tree = tree(layout, spec, rows, first)?;
    let tree_range = layout.word_range(tree);
    let lane = |copy: usize, i: usize| words[range.start + copy * stride + i];
    let pinned = at + s + m;
    let values: Vec<Vec<u64>> = (0..k)
        .map(|copy| {
            let other = children.get(1).map_or(&[][..], |(_, pins)| &pins[pinned..pinned + 4]);
            other
                .iter()
                .copied()
                .chain(message.iter().map(|&i| lane(copy, i)))
                .collect()
        })
        .collect();
    let hashed: Vec<Vec<[u64; 25]>> = program
        .hashes
        .iter()
        .map(|h| {
            (0..k)
                .map(|copy| HashPort::padded(h.input.map(|i| lane(copy, i))))
                .collect()
        })
        .collect();
    let mut constants = StructWordRegion::new(tree, layout.segment(tree).vars - 11, 5);
    let row = &mut words[tree_range.clone()];
    let input = |instance: usize| (tree, instance * 32);
    let output = |instance: usize| (tree, (rows.instances + instance) * 32);
    let carried: Vec<(usize, usize)> = (0..4).map(|i| (i, i)).collect();

    // Rolling digest. Block j carries the output of block j-1, and the
    // first block of an application carries the digest of the previous
    // application, or of the first child's statement.
    let mut digest: Digest = pins[pinned..pinned + 4].try_into().unwrap();
    for (copy, values) in values.iter().enumerate() {
        for (j, chunk) in values.chunks(CHUNK).enumerate() {
            digest = fill(row, first + j * k + copy, block(digest, chunk, domain));
        }
    }
    for j in 0..blocks {
        let column = first + j * k;
        if j == 0 {
            link(
                spec,
                (main, 0),
                input(column),
                (0..4)
                    .map(|i| (uni::compact_pin_word(pinned + i), i))
                    .collect(),
            );
            if let Some(&(other, _)) = children.get(1) {
                link(
                    spec,
                    (other, 0),
                    input(column),
                    (0..4)
                        .map(|i| (uni::compact_pin_word(pinned + i), 4 + i))
                        .collect(),
                );
            }
            if k > 1 {
                link_each(
                    spec,
                    output(first + (blocks - 1) * k),
                    input(column + 1),
                    k - 1,
                    (5, 5),
                    carried.clone(),
                );
            }
        } else {
            link_each(spec, output(column - k), input(column), k, (5, 5), carried.clone());
        }
        // Positions lead.. of the whole message are work words.
        let from = (j * CHUNK).max(lead);
        let to = ((j + 1) * CHUNK).min(length);
        if from < to {
            link_each(
                spec,
                (seg, 0),
                input(column),
                k,
                (program.word_vars, 5),
                (from..to)
                    .map(|at| (message[at - lead], 4 + at - j * CHUNK))
                    .collect(),
            );
        }
    }
    // Every full block has the same padding, so one row per word covers
    // them all. The last block is padded at its own length.
    let full = length / CHUNK;
    if full > 0 {
        for i in 4 + CHUNK..32 {
            constants.push_xor(
                first,
                full * k,
                W::same(i as u32).with_const(pad(CHUNK, i, domain)),
            );
        }
    }
    if full < blocks {
        let len = length % CHUNK;
        for i in 4 + len..32 {
            constants.push_xor(
                first + full * k,
                k,
                W::same(i as u32).with_const(pad(len, i, domain)),
            );
        }
    }

    // One Keccak row per registered hash port and application.
    let hash0 = first + blocks * k;
    for (q, (h, states)) in program.hashes.iter().zip(hashed).enumerate() {
        let column = hash0 + q * k;
        for (copy, state) in states.into_iter().enumerate() {
            fill(row, column + copy, state);
        }
        link_each(
            spec,
            (seg, 0),
            input(column),
            k,
            (program.word_vars, 5),
            h.input.into_iter().zip(0..8).collect(),
        );
        link_each(
            spec,
            output(column),
            (seg, 0),
            k,
            (5, program.word_vars),
            (0..4).zip(h.output).collect(),
        );
    }
    if ports > 0 {
        let padded = HashPort::padded([0; 8]);
        for i in 8..32 {
            constants.push_xor(
                hash0,
                ports * k,
                W::same(i as u32).with_const(padded.get(i).copied().unwrap_or(0)),
            );
        }
    }
    spec.word_regions.push(constants);

    let last = range.start + (k - 1) * stride;
    let out = tree_range.start + (rows.instances + hash0 - 1) * 32;
    let own = p.public.len();
    for i in 0..s + m + 4 {
        let position = if i < s {
            last + p.state_out[i]
        } else if i < s + own {
            last + p.public[i - s]
        } else if i < s + m {
            // Padding lives in the first lane.
            range.start + program.padding().start + i - s - own
        } else {
            out + i - s - m
        };
        spec.dynamic_positions[at + i] = position;
        public[at + i] = words[position];
    }
    debug_assert_eq!(public[at + s + m..at + s + m + 4], digest);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transition::join::wrap::opening::empty;
    use dsig_slab::Bits;

    const MIX: &[u8] = include_bytes!("../../../descriptors/transition_mixer.wprg");
    const PERM: &[u8] = include_bytes!("../../../descriptors/transition_permutation.wprg");
    const JOURNAL: &[u8] = include_bytes!("../../../descriptors/cycle_journal.wprg");
    const JOURNAL_PORTS: &[u8] = include_bytes!("../../../descriptors/cycle_journal.ports");

    // PanZk.Zkvm.TransitionExamples.mixer_iff, evaluated natively.
    fn mix(s: [u64; 4], m: u64) -> [u64; 4] {
        [s[1], s[2], s[3], (s[0] ^ m) ^ (s[1] & s[2])]
    }

    fn trace(s: [u64; 4], m: u64) -> Vec<u64> {
        let mut w = s.to_vec();
        w.extend(mix(s, m));
        w.push(m);
        w
    }

    fn mixer() -> Program {
        let bundle = WordCircuitBundle::from_lean_wprg_bytes(MIX).unwrap();
        let ports = Ports {
            state_in: (0..4).collect(),
            state_out: (4..8).collect(),
            public: vec![8],
            fixed: vec![],
        };
        Program::from_bundle(bundle, ports, &[]).unwrap()
    }

    struct Fixture {
        layout: Layout,
        spec: UnifiedStepSpec,
        words: Vec<u64>,
        public: Vec<u64>,
    }

    fn check(f: &Fixture) -> Result<(), String> {
        f.spec.check_witness(
            &Bits {
                layout: &f.layout,
                words: &f.words,
            },
            &f.public,
        )
    }

    // A stand-in child statement: three unrelated pins, then the work words.
    fn assemble(program: &Program, old: &[u64], digest: Digest, witness: &[u64]) -> Fixture {
        let layout = Layout::new(&[
            ("tree", 25),
            ("main", uni::SEGMENT_VARS),
            ("work", program.vars()),
        ])
        .unwrap();
        let main = layout.id("main").unwrap();
        let mut words = vec![0; layout.words()];
        let mut pins = vec![7, 8, 9];
        pins.extend_from_slice(old);
        pins.extend(vec![0; program.public_words()]);
        pins.extend(digest);
        let start = layout.word_range(main).start;
        let mut spec = empty();
        for (i, &v) in pins.iter().enumerate() {
            words[start + uni::compact_pin_word(i)] = v;
            spec.dynamic_positions
                .push(start + uni::compact_pin_word(i));
        }
        let mut public = pins.clone();
        step(
            &layout,
            main,
            program,
            Some(witness),
            Rows {
                instances: 8192,
                base: super::super::super::wrap::COMPACT_TREE_BASE,
            },
            &pins,
            3,
            &mut words,
            &mut spec,
            &mut public,
        )
        .unwrap();
        spec.validate(&layout).unwrap();
        Fixture {
            layout,
            spec,
            words,
            public,
        }
    }

    // PanZk.Zkvm.CycleJournal: the head is the port's hash of the head and
    // the request, and the sequence number grows by one (journal_sound).
    #[test]
    fn lean_hash_ports() {
        let p = Program::from_lean_wprg_hashed(JOURNAL, JOURNAL_PORTS).unwrap();
        assert_eq!(p.hashes, [HashPort { input: [0, 1, 2, 3, 5, 6, 7, 8], output: [10, 11, 12, 13] }]);
        assert_eq!((p.state_words(), p.public_words(), p.witness_words()), (5, 4, 15));
        assert!(Program::from_lean_wprg_hashed(JOURNAL, &JOURNAL_PORTS[..47]).is_err());
        let old = [9, 8, 7, 6, 41];
        let mut w = vec![0; 15];
        w[..5].copy_from_slice(&old);
        w[5..9].copy_from_slice(&[1, 2, 3, 4]);
        w[9] = 1;
        let mut s = HashPort::padded([9, 8, 7, 6, 1, 2, 3, 4]);
        dsig_field::keccak::keccak_p(&mut s, 12);
        w[10..14].copy_from_slice(&s[..4]);
        w[14] = 42;
        p.check(&old, &w).unwrap();
        // The same rows without the port accept any head.
        let rows = Program::from_lean_wprg(JOURNAL).unwrap();
        let mut other = w.clone();
        other[10] ^= 1;
        rows.check(&old, &other).unwrap();
        assert!(p.check(&old, &other).is_err());
        other = w.clone();
        other[14] = 43;
        assert!(rows.check(&old, &other).is_err());
    }

    #[test]
    fn lean_header_ports() {
        let p = Program::from_lean_wprg(PERM).unwrap();
        assert_eq!((p.state_words(), p.public_words()), (4, 0));
        assert_eq!(p.capacity().digest_blocks, 1);
        assert!(Program::from_lean_wprg(&MIX[..MIX.len() - 1]).is_err());
        let mut ports = mixer().ports().clone();
        ports.public = vec![4];
        let bundle = WordCircuitBundle::from_lean_wprg_bytes(MIX).unwrap();
        assert!(Program::from_bundle(bundle, ports, &[]).is_err());
    }

    #[test]
    fn step_region_is_the_registered_relation() {
        let program = mixer();
        let old = [1, 17, 23, 41];
        let digest = [5, 6, 7, 8];
        let witness = trace(old, 0xfeed);
        let next = mix(old, 0xfeed);
        assert_eq!(program.state_of(&witness), next);
        program.check(&old, &witness).unwrap();
        let f = assemble(&program, &old, digest, &witness);
        check(&f).unwrap();
        assert_eq!(&f.public[..3], &[7, 8, 9]);
        assert_eq!(&f.public[3..7], &next);
        assert_eq!(f.public[7], 0xfeed);
        assert_eq!(
            &f.public[8..],
            &program.digest(digest, &[0xfeed], &next).unwrap()
        );

        // The same registration decides every witness as the relation does.
        let key = f.spec.spec_digest();
        for (state, message, flip) in [(old, 3, None), (next, u64::MAX, None), (old, 9, Some(7))] {
            let mut w = trace(state, message);
            if let Some(i) = flip {
                w[i] ^= 1 << 40;
            }
            let g = assemble(&program, &state, digest, &w);
            assert_eq!(g.spec.spec_digest(), key);
            assert_eq!(check(&g).is_ok(), program.check(&state, &w).is_ok());
            assert_eq!(check(&g).is_ok(), flip.is_none());
        }

        // Each statement word and each linked word is bound.
        let mut f = f;
        for i in 3..f.public.len() {
            f.public[i] ^= 1;
            assert!(check(&f).is_err(), "public word {i}");
            f.public[i] ^= 1;
        }
        let work = f.layout.word_range(f.layout.id("work").unwrap()).start;
        for i in 0..program.witness_words() + 4 {
            f.words[work + i] ^= 2;
            assert!(check(&f).is_err(), "work word {i}");
            f.words[work + i] ^= 2;
        }
        let main = f.layout.word_range(f.layout.id("main").unwrap()).start;
        for i in 3..f.public.len() - 5 {
            f.words[main + uni::compact_pin_word(i)] ^= 1;
            assert!(check(&f).is_err(), "old state pin {i}");
            f.words[main + uni::compact_pin_word(i)] ^= 1;
        }
        check(&f).unwrap();
    }

    const PORT: HashPort = HashPort {
        input: [0, 1, 2, 3, 8, 9, 10, 11],
        output: [36, 37, 38, 39],
    };

    // Twenty public words force two digest blocks. One hash port reads
    // the state and four public words and writes four advice words, and
    // the next state is the old state XOR that hash.
    fn hashing() -> Program {
        let mut sys = WordSystem::new(40);
        for i in 0..4 {
            sys.push_lin(
                &dsig_slab::word_ops::WordLin::zero(),
                &dsig_slab::word_ops::WordLin::zero(),
                &dsig_slab::word_ops::WordLin::word(i)
                    .xor_with(&dsig_slab::word_ops::WordLin::word(36 + i))
                    .xor_with(&dsig_slab::word_ops::WordLin::word(4 + i)),
            );
        }
        let ports = Ports {
            state_in: (0..4).collect(),
            state_out: (4..8).collect(),
            public: (8..28).collect(),
            fixed: vec![(30, 99)],
        };
        Program::new(sys, ports, &[PORT]).unwrap()
    }

    fn hashing_trace(old: [u64; 4], salt: u64) -> Vec<u64> {
        let mut w = vec![0; 40];
        w[..4].copy_from_slice(&old);
        for i in 8..28 {
            w[i] = salt + i as u64;
        }
        w[30] = 99;
        let out = PORT.permutation(&w).1;
        w[36..40].copy_from_slice(&out[..4]);
        for i in 0..4 {
            w[4 + i] = w[i] ^ w[36 + i];
        }
        w
    }

    #[test]
    fn digest_chain_and_hash_ports() {
        let program = hashing();
        assert_eq!(program.capacity().digest_blocks, 2);
        let old = [3, 1, 4, 1];
        let w = hashing_trace(old, 1000);
        program.check(&old, &w).unwrap();
        let mut f = assemble(&program, &old, [0; 4], &w);
        check(&f).unwrap();
        let public = program.public_of(&w);
        let state = program.state_of(&w);
        let want = program.digest([0; 4], &public, &state).unwrap();
        assert_eq!(&f.public[3 + 4 + 20..], &want);
        // Independent two-block evaluation.
        let mut a = [0u64; 25];
        a[4..20].copy_from_slice(&public[..16]);
        a[20] = 0x1f ^ (1 << 63);
        keccak_p12(&mut a);
        let mut b = [0u64; 25];
        b[..4].copy_from_slice(&a[..4]);
        b[4..8].copy_from_slice(&public[16..]);
        b[8..12].copy_from_slice(&state);
        b[12] = 0x1f;
        b[20] = 1 << 63;
        keccak_p12(&mut b);
        assert_eq!(want, b[..4]);

        let tree = f.layout.word_range(f.layout.id("tree").unwrap()).start;
        let first = super::super::super::wrap::COMPACT_TREE_BASE - 3;
        for instance in first..first + 3 {
            for i in 0..32 {
                f.words[tree + instance * 32 + i] ^= 1;
                assert!(check(&f).is_err(), "instance {instance} input {i}");
                f.words[tree + instance * 32 + i] ^= 1;
            }
        }
        let mut bad = w.clone();
        bad[36] ^= 1;
        bad[4] ^= 1;
        assert!(program.check(&old, &bad).is_err());
        assert!(check(&assemble(&program, &old, [0; 4], &bad)).is_err());
        let mut bad = w.clone();
        bad[30] = 98;
        assert!(program.check(&old, &bad).is_err());
        assert!(check(&assemble(&program, &old, [0; 4], &bad)).is_err());
    }

    // Five applications over eight lanes. The statement is the one five
    // single steps reach, and it has the length of a single step.
    #[test]
    fn repeated_step_is_consecutive_applications() {
        let one = mixer();
        let k = 5;
        let program = mixer().repeated(k).unwrap();
        assert_eq!(program.capacity().copies, k);
        assert_eq!(program.vars(), one.vars() + 3);
        assert_eq!(program.statement_words(), one.statement_words());
        assert!(mixer().repeated(0).is_err());
        assert!(mixer().repeated(1 << 14).is_err());
        let old = [1, 17, 23, 41];
        let digest = [5, 6, 7, 8];
        let run = |from: [u64; 4], messages: [u64; 5]| {
            let (mut state, mut d, mut w) = (from, digest, vec![]);
            for m in messages {
                w.extend(trace(state, m));
                state = mix(state, m);
                d = one.digest(d, &[m], &state).unwrap();
            }
            (w, state, d)
        };
        let messages = [9, 0, u64::MAX, 77, 3];
        let (witness, state, want) = run(old, messages);
        program.check(&old, &witness).unwrap();
        assert_eq!(program.state_of(&witness), state);
        assert_eq!(program.public_of(&witness), [3]);
        assert_eq!(program.public_at(&witness, 1), [0]);
        let mut f = assemble(&program, &old, digest, &witness);
        check(&f).unwrap();
        assert_eq!(&f.public[3..7], &state);
        assert_eq!(f.public[7], 3);
        assert_eq!(&f.public[8..], &want);
        assert_eq!(
            f.public.len(),
            assemble(&one, &old, digest, &trace(old, 9)).public.len()
        );

        // One registration for every witness, deciding as the relation does.
        let key = f.spec.spec_digest();
        assert_ne!(key, assemble(&one, &old, digest, &trace(old, 9)).spec.spec_digest());
        let (other, _, _) = run(state, [1, 2, 3, 4, 5]);
        let g = assemble(&program, &state, digest, &other);
        assert_eq!(g.spec.spec_digest(), key);
        check(&g).unwrap();
        // A lane that is a correct application from another state.
        for copy in 1..k {
            let mut w = witness.clone();
            w[copy * 9..(copy + 1) * 9].copy_from_slice(&trace([4, 3, 2, 1], messages[copy]));
            assert!(program.check(&old, &w).is_err());
            let g = assemble(&program, &old, digest, &w);
            assert_eq!(g.spec.spec_digest(), key);
            assert!(check(&g).is_err(), "lane {copy} detached from lane {}", copy - 1);
        }
        // A lane that starts correctly and is not an application.
        let mut w = witness.clone();
        w[3 * 9 + 7] ^= 1;
        assert!(program.check(&old, &w).is_err());
        assert!(check(&assemble(&program, &old, digest, &w)).is_err());

        let work = f.layout.word_range(f.layout.id("work").unwrap()).start;
        for copy in 0..k {
            for i in 0..9 {
                f.words[work + copy * 64 + i] ^= 4;
                assert!(check(&f).is_err(), "lane {copy} word {i}");
                f.words[work + copy * 64 + i] ^= 4;
            }
        }
        for i in 3..f.public.len() {
            f.public[i] ^= 1;
            assert!(check(&f).is_err(), "public word {i}");
            f.public[i] ^= 1;
        }
        check(&f).unwrap();
    }

    // Three applications, each with two digest blocks and one hash port.
    #[test]
    fn repeated_hash_ports_and_digest_blocks() {
        let one = hashing();
        let program = hashing().repeated(3).unwrap();
        let c = program.capacity();
        assert_eq!((c.digest_blocks, c.hashes), (6, 3));
        let old = [3, 1, 4, 1];
        let (mut state, mut want, mut witness) = (old, [7, 7, 7, 7], vec![]);
        for salt in [1000, 2000, 3000] {
            let w = hashing_trace(state, salt);
            state = one.state_of(&w).try_into().unwrap();
            want = one.digest(want, &one.public_of(&w), &state).unwrap();
            witness.extend(w);
        }
        program.check(&old, &witness).unwrap();
        let mut f = assemble(&program, &old, [7, 7, 7, 7], &witness);
        check(&f).unwrap();
        assert_eq!(&f.public[3..7], &state);
        assert_eq!(&f.public[3 + 4 + 20..], &want);
        let tree = f.layout.word_range(f.layout.id("tree").unwrap()).start;
        let first = super::super::super::wrap::COMPACT_TREE_BASE - 9;
        for instance in first..first + 9 {
            for i in 0..32 {
                f.words[tree + instance * 32 + i] ^= 1;
                assert!(check(&f).is_err(), "instance {instance} input {i}");
                f.words[tree + instance * 32 + i] ^= 1;
            }
        }
        // The hash output of the middle application, with the state it
        // feeds recomputed so only the port is wrong.
        let mut bad = witness.clone();
        bad[40 + 36] ^= 1;
        bad[40 + 4] ^= 1;
        bad[80] ^= 1;
        bad[80 + 4] ^= 1;
        assert!(program.check(&old, &bad).is_err());
        assert!(check(&assemble(&program, &old, [7, 7, 7, 7], &bad)).is_err());
    }

    #[test]
    fn base_publishes_the_registered_start() {
        let program = mixer();
        let layout = Layout::new(&[("main", uni::SEGMENT_VARS), ("work", program.vars())]).unwrap();
        let main = layout.id("main").unwrap();
        let at = layout.word_range(main).start;
        let pins = vec![0, 0, 11, 12, 13, 14];
        for start in [Start::Constant(vec![5, 6, 7, 8]), Start::Tip] {
            let mut words = vec![0; layout.words()];
            let mut spec = empty();
            for (i, &v) in pins.iter().enumerate() {
                words[at + uni::compact_pin_word(i)] = v;
                spec.dynamic_positions.push(at + uni::compact_pin_word(i));
            }
            let mut public = pins.clone();
            base(
                &layout, main, &program, &start, 2, &pins, &mut words, &mut spec, &mut public,
            )
            .unwrap();
            spec.validate(&layout).unwrap();
            let want: &[u64] = if start == Start::Tip {
                &[11, 12, 13, 14]
            } else {
                &[5, 6, 7, 8]
            };
            assert_eq!(&public[6..10], want);
            assert_eq!(&public[10..], &[0; 5]);
            let decide = |words: &[u64], public: &[u64]| {
                spec.check_witness(
                    &Bits {
                        layout: &layout,
                        words,
                    },
                    public,
                )
            };
            decide(&words, &public).unwrap();
            for i in 6..public.len() {
                public[i] ^= 1;
                assert!(decide(&words, &public).is_err());
                public[i] ^= 1;
            }
            let work = layout.word_range(layout.id("work").unwrap()).start;
            for i in [4, 5, 6, 7, 8, 9, 10, 11, 12] {
                words[work + i] ^= 1;
                assert!(decide(&words, &public).is_err(), "base work word {i}");
                words[work + i] ^= 1;
            }
            if start == Start::Tip {
                words[at + uni::compact_pin_word(3)] ^= 1;
                assert!(decide(&words, &public).is_err());
            }
        }
        assert!(
            base(
                &layout,
                main,
                &program,
                &Start::Constant(vec![1]),
                0,
                &pins,
                &mut vec![0; layout.words()],
                &mut empty(),
                &mut vec![],
            )
            .is_err()
        );
    }
}
