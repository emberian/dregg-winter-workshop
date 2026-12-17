//! The registered step program of the recursive cycle.
//!
//! A [`Program`] is a flat [`WordSystem`] (the rows of a Lean-emitted `WPRG`)
//! together with [`Ports`]: which witness words hold the predecessor state,
//! the successor state, the words this step publishes, and words fixed to
//! registered constants. Optional [`HashPort`]s constrain one-block
//! TurboSHAKE12 hashes between witness words. Everything else in the witness
//! is existential advice. The relation a Step key enforces is
//! `PanZk.Zkvm.CycleProgram.Relation` of exactly these rows and ports.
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
use super::standard_unified as uni;
use crate::circuit::StepError;
use crate::structured::{LinkRangeRule, StructWordLin as W, StructWordRegion, StructWordTerm as T};
use crate::transition::HashPort;
use crate::unified::UnifiedStepSpec;
use dsig_field::keccak::keccak_p12;
use dsig_slab::word_ops::{WordCircuitBundle, WordSystem};
use dsig_slab::{Layout, SegId};

pub type Digest = [u64; 4];
/// Message words absorbed by one digest block after the carried digest.
const CHUNK: usize = 16;
const INSTANCES: usize = 8192;
/// Largest work segment: 2^19 words. The 27-variable table has 41.4M free
/// bits beside the verifier's own segments, so one 2^25-bit segment fits.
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
    vars: usize,
}

/// What a registration can hold and what this program uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capacity {
    pub words: usize,
    pub rows: usize,
    pub terms: usize,
    pub state_words: usize,
    pub public_words: usize,
    pub hashes: usize,
    pub digest_blocks: usize,
    pub segment_vars: usize,
}

fn block(prev: Digest, chunk: &[u64]) -> [u64; 25] {
    let mut state = [0; 25];
    state[..4].copy_from_slice(&prev);
    state[4..4 + chunk.len()].copy_from_slice(chunk);
    state[4 + chunk.len()] ^= 0x1f;
    state[20] ^= 1 << 63;
    state
}

// Padding constant of input word `i` in a digest block with `len` message
// words. Words below 4 + len are linked, not constant.
fn pad(len: usize, i: usize) -> u64 {
    let mut v = 0;
    if i == 4 + len {
        v ^= 0x1f;
    }
    if i == 20 {
        v ^= 1 << 63;
    }
    v
}

impl Program {
    /// Use the header convention of a Lean `WPRG`: the declared inputs are
    /// the state followed by this step's public words, and the declared
    /// outputs are the next state. Integer-multiply rows are not lowered.
    pub fn from_lean_wprg(bytes: &[u8]) -> Result<Self, StepError> {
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
        let vars = 6 + (n + 4).next_power_of_two().max(64).ilog2() as usize;
        if vars > MAX_VARS {
            return Err(StepError::BadStatement("cycle program exceeds 2^19 words"));
        }
        Ok(Self {
            system,
            ports,
            hashes: hashes.to_vec(),
            vars,
        })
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
    /// Witness length expected by `Cycle::advance`.
    pub fn witness_words(&self) -> usize {
        self.system.word_count
    }
    /// Length of `state ‖ public ‖ digest` in a cycle statement.
    pub fn statement_words(&self) -> usize {
        self.state_words() + self.public_words() + 4
    }
    pub(super) fn vars(&self) -> usize {
        self.vars
    }
    fn digest_blocks(&self) -> usize {
        (self.state_words() + self.public_words()).div_ceil(CHUNK)
    }
    // Four work words fixed to zero. The Base key publishes them as the
    // empty digest.
    fn zero(&self) -> usize {
        self.system.word_count
    }

    pub fn capacity(&self) -> Capacity {
        Capacity {
            words: self.system.word_count,
            rows: self.system.num_rows(),
            terms: self.system.num_terms(),
            state_words: self.state_words(),
            public_words: self.public_words(),
            hashes: self.hashes.len(),
            digest_blocks: self.digest_blocks(),
            segment_vars: self.vars,
        }
    }

    /// The digest after one step, as the registered Keccak rows compute it.
    pub fn digest(&self, old: Digest, public: &[u64], state: &[u64]) -> Result<Digest, StepError> {
        if public.len() != self.public_words() || state.len() != self.state_words() {
            return Err(StepError::BadStatement("cycle digest shape"));
        }
        let message: Vec<u64> = public.iter().chain(state).copied().collect();
        Ok(message.chunks(CHUNK).fold(old, |prev, chunk| {
            let mut s = block(prev, chunk);
            keccak_p12(&mut s);
            s[..4].try_into().unwrap()
        }))
    }

    pub fn state_of(&self, witness: &[u64]) -> Vec<u64> {
        self.ports.state_out.iter().map(|&i| witness[i]).collect()
    }
    pub fn public_of(&self, witness: &[u64]) -> Vec<u64> {
        self.ports.public.iter().map(|&i| witness[i]).collect()
    }

    /// Evaluate the registered relation on a complete witness. A prover
    /// uses this before spending a proof. Receivers never rely on it.
    pub fn check(&self, old: &[u64], witness: &[u64]) -> Result<(), StepError> {
        if witness.len() != self.system.word_count {
            return Err(StepError::BadStatement("cycle witness length"));
        }
        if self.ports.state_in.iter().map(|&i| witness[i]).ne(old.iter().copied()) {
            return Err(StepError::BadStatement("witness does not start at the old state"));
        }
        if self.ports.fixed.iter().any(|&(i, v)| witness[i] != v) {
            return Err(StepError::BadStatement("witness differs from a fixed word"));
        }
        if !self.system.eval_check(witness) {
            return Err(StepError::BadStatement("unsatisfied step program"));
        }
        for h in &self.hashes {
            if h.permutation(witness).1[..4] != h.output.map(|i| witness[i]) {
                return Err(StepError::BadStatement("incorrect program hash"));
            }
        }
        Ok(())
    }

    // The loaded rows, the registered constants and the zero words.
    fn region(&self, seg: SegId) -> StructWordRegion {
        let mut reg = StructWordRegion::new(seg, 0, self.vars - 6);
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
            reg.push_and(0, 1, a, b, c);
        }
        for &(i, v) in &self.ports.fixed {
            reg.push_xor(0, 1, W::same(i as u32).with_const(v));
        }
        for i in self.zero()..self.zero() + 4 {
            reg.push_xor(0, 1, W::same(i as u32));
        }
        reg
    }

    fn segment(&self, layout: &Layout) -> Result<SegId, String> {
        let seg = layout.id("work").ok_or("missing work segment")?;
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
    for group in pairs.chunks(240) {
        spec.link_ranges.push(LinkRangeRule {
            src_seg: src.0,
            src_word_base: src.1,
            src_stride_log: 0,
            dst_seg: dst.0,
            dst_word_base: dst.1,
            dst_stride_log: 0,
            count: 1,
            word_pairs: group.to_vec(),
        });
    }
}

// The common KeccakCo covers all 8192 rows of the tree segment. Program
// instances sit directly below the Merkle range and above the duplex.
fn tree(layout: &Layout, spec: &UnifiedStepSpec, first: usize) -> Result<SegId, String> {
    let tree = layout.id("tree").ok_or("missing tree segment")?;
    if layout.word_range(tree).len() != 2 * INSTANCES * 32
        || spec
            .transcript
            .as_ref()
            .is_some_and(|t| t.keccak_seg != tree || t.t_calls > first)
    {
        return Err("program hashes collide with the transcript rows".into());
    }
    Ok(tree)
}

fn fill(row: &mut [u64], instance: usize, mut state: [u64; 25]) -> Digest {
    let input = instance * 32;
    let output = (INSTANCES + instance) * 32;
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
    let seg = program.segment(layout)?;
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
    for &i in p.public.iter().chain(&[0, 1, 2, 3].map(|j| program.zero() + j)) {
        reg.push_xor(0, 1, W::same(i as u32));
    }
    spec.word_regions.push(reg);
    for &i in p
        .state_out
        .iter()
        .chain(&p.public)
        .chain(&[0, 1, 2, 3].map(|j| program.zero() + j))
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
    pins: &[u64],
    at: usize,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    public: &mut [u64],
) -> Result<(), String> {
    let seg = program.segment(layout)?;
    let range = layout.word_range(seg);
    let p = &program.ports;
    let (s, m) = (p.state_in.len(), p.public.len());
    if at + s + m + 4 > pins.len() || public.len() != pins.len() {
        return Err("work pins".into());
    }
    let n = program.system.word_count;
    words[range.clone()].fill(0);
    if let Some(witness) = witness {
        if witness.len() != n {
            return Err("cycle witness length".into());
        }
        words[range.start..range.start + n].copy_from_slice(witness);
    }
    spec.word_regions.push(program.region(seg));
    link(
        spec,
        (main, 0),
        (seg, 0),
        (0..s)
            .map(|i| (uni::compact_pin_word(at + i), p.state_in[i]))
            .collect(),
    );

    let blocks = program.digest_blocks();
    let first = super::super::wrap::COMPACT_TREE_BASE
        .checked_sub(blocks + program.hashes.len())
        .ok_or("too many program hashes")?;
    let tree = tree(layout, spec, first)?;
    let tree_range = layout.word_range(tree);
    let lane = |i: usize| words[range.start + i];
    let message: Vec<usize> = p.public.iter().chain(&p.state_out).copied().collect();
    let values: Vec<u64> = message.iter().map(|&i| lane(i)).collect();
    let hashed: Vec<[u64; 25]> = program
        .hashes
        .iter()
        .map(|h| HashPort::padded(h.input.map(lane)))
        .collect();
    let mut constants = StructWordRegion::new(tree, 14, 5);
    let row = &mut words[tree_range.clone()];

    // Rolling digest. Block j carries the output of block j-1.
    let mut digest: Digest = pins[at + s + m..at + s + m + 4].try_into().unwrap();
    for (j, (chunk, ids)) in values.chunks(CHUNK).zip(message.chunks(CHUNK)).enumerate() {
        let instance = first + j;
        digest = fill(row, instance, block(digest, chunk));
        if j == 0 {
            link(
                spec,
                (main, 0),
                (tree, instance * 32),
                (0..4)
                    .map(|i| (uni::compact_pin_word(at + s + m + i), i))
                    .collect(),
            );
        } else {
            link(
                spec,
                (tree, (INSTANCES + instance - 1) * 32),
                (tree, instance * 32),
                (0..4).map(|i| (i, i)).collect(),
            );
        }
        link(
            spec,
            (seg, 0),
            (tree, instance * 32),
            ids.iter().enumerate().map(|(i, &w)| (w, 4 + i)).collect(),
        );
    }
    // Every full block has the same padding, so one row per word covers
    // them all. The last block is padded at its own length.
    let full = values.len() / CHUNK;
    if full > 0 {
        for i in 4 + CHUNK..32 {
            constants.push_xor(first, full, W::same(i as u32).with_const(pad(CHUNK, i)));
        }
    }
    if full < blocks {
        let len = values.len() % CHUNK;
        for i in 4 + len..32 {
            constants.push_xor(first + full, 1, W::same(i as u32).with_const(pad(len, i)));
        }
    }

    // One Keccak instance per registered hash port.
    let hash0 = first + blocks;
    for (k, (h, state)) in program.hashes.iter().zip(hashed).enumerate() {
        fill(row, hash0 + k, state);
        link(
            spec,
            (seg, 0),
            (tree, (hash0 + k) * 32),
            h.input.into_iter().zip(0..8).collect(),
        );
        link(
            spec,
            (tree, (INSTANCES + hash0 + k) * 32),
            (seg, 0),
            (0..4).zip(h.output).collect(),
        );
    }
    if !program.hashes.is_empty() {
        let padded = HashPort::padded([0; 8]);
        for i in 8..32 {
            constants.push_xor(
                hash0,
                program.hashes.len(),
                W::same(i as u32).with_const(padded.get(i).copied().unwrap_or(0)),
            );
        }
    }
    spec.word_regions.push(constants);

    let out = tree_range.start + (INSTANCES + first + blocks - 1) * 32;
    for i in 0..s + m + 4 {
        let position = if i < s {
            range.start + p.state_out[i]
        } else if i < s + m {
            range.start + p.public[i - s]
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

    #[test]
    fn digest_chain_and_hash_ports() {
        // Twenty public words force two digest blocks. One hash port
        // reads the state and writes four advice words.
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
        let port = HashPort {
            input: [0, 1, 2, 3, 8, 9, 10, 11],
            output: [36, 37, 38, 39],
        };
        let ports = Ports {
            state_in: (0..4).collect(),
            state_out: (4..8).collect(),
            public: (8..28).collect(),
            fixed: vec![(30, 99)],
        };
        let program = Program::new(sys, ports, &[port]).unwrap();
        assert_eq!(program.capacity().digest_blocks, 2);
        let old = [3, 1, 4, 1];
        let mut w = vec![0; 40];
        w[..4].copy_from_slice(&old);
        for i in 8..28 {
            w[i] = 1000 + i as u64;
        }
        w[30] = 99;
        let out = port.permutation(&w).1;
        w[36..40].copy_from_slice(&out[..4]);
        for i in 0..4 {
            w[4 + i] = w[i] ^ w[36 + i];
        }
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
