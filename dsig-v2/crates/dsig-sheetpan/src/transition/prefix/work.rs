//! The registered step program of the recursive cycle.
//!
//! A [`Program`] is a [`WordSystem`] (the rows of a Lean-emitted `WPRG`, and
//! uniform blocks of rows over slots of its trace)
//! together with [`Ports`]: which witness words hold the predecessor state,
//! the successor state, the words this step publishes, and words fixed to
//! registered constants. Optional [`HashPort`]s constrain TurboSHAKE12
//! sponges of any number of blocks between witness words. Everything else in the witness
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
//!
//! A Join program repeated `k` times joins `k + 1` children in one node by
//! a left comb: application 0 joins children 0 and 1, application `l + 1`
//! joins the state and digest application `l` ends in (its left input,
//! through the same shifted rows) with child `l + 2`, and the statement is
//! the last application's (`PanZk.Zkvm.CycleWork.comb_sound`, the
//! `CycleSound.Comb` of the children's frames).
//!
//! The rows, links, Keccak instances and statement positions of the Base,
//! Step and Join keys are the Lean templates `Dsig.Sheetpan.Work.template`
//! and `Dsig.Sheetpan.Work.Base.template` (`descriptors/work.spg`,
//! `descriptors/work_base.spg`), evaluated at [`Program`]'s registration
//! values (`Dsig.Sheetpan.Work.Reg.params`) and installed by
//! [`crate::lean_piece`]. This module writes the traces and the parameters.
//!
//! A uniform block of the program is `count` instances of one row template.
//! A block is registered when every word it reads is a word of the
//! instance's slot of `2^k` words, instance `i` reading slot `slot + i` of
//! its application's lane (`Dsig.Compiler.SlabCall.ofUniform`). The slots of
//! an application are then the lanes of one word region, so a Step or Join
//! key registers each template row once per application, active on the
//! instances' lanes, by `Dsig.Sheetpan.Blocks.template`
//! (`descriptors/blocks.spg`) at `Dsig.Sheetpan.Blocks.Reg.params`, installed
//! after the work template. `Dsig.Sheetpan.BlocksSound.rows_hold` states that
//! a table satisfying it satisfies every block row on every instance.
use super::standard_unified as uni;
use super::super::wrap::Rows;
use crate::circuit::StepError;
use crate::lean_piece::{Template, BLOCKS, WORK, WORK_BASE};
use crate::transition::HashPort;
use crate::unified::UnifiedStepSpec;
use dsig_field::keccak::keccak_p12;
use dsig_slab::slab_circuit::LoadedSlabCircuit;
use dsig_slab::word_ops::{UniformWordBlock, WordBlockRef, WordCircuitBundle, WordSystem};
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

/// Which first states a registration admits. A leaf states its first
/// state `s`, publishes it, and publishes the leaf digest
/// [`Program::leaf_digest`] of `s`, so the tree digest binds the start of
/// every leaf (`PanZk.Zkvm.CycleSound.Experiment.start`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Start {
    /// The Base key fixes the state to these words.
    Constant(Vec<u64>),
    /// Any state: the leaf digest is the only record of it.
    Stated,
    /// Any state whose leaf digest is this registered checkpoint.
    Checkpoint(Digest),
    /// Any state, stated as by `Stated`, by a verified leaf: its table
    /// also holds the rows of a flat proof's recorded receivers and
    /// carries the claim they leave (`CycleVerified.base_verified`).
    Verified(super::standard::Recorded),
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
    // Where each block of `system.blocks` reads.
    slots: Vec<Slots>,
}

/// The slots of a uniform block: instance `i` reads the `2^k` words of slot
/// `slot + i` of its application, code `c` of the template its word
/// `words[c]`.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Slots {
    slot: usize,
    k: usize,
    words: Vec<u64>,
}

/// What a registration can hold and what this program uses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capacity {
    /// Words, registered rows and terms of one application. A uniform
    /// block's template rows and terms count once, whatever its count.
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
/// Domain byte of a leaf's digest blocks, so that no leaf block is a Step
/// or Join block of another message (`Dsig.Sheetpan.Work.Base.leafDomain`).
const LEAF_DOMAIN: u64 = 0x1d;

fn block(prev: Digest, chunk: &[u64], domain: u64) -> [u64; 25] {
    let mut state = [0; 25];
    state[..4].copy_from_slice(&prev);
    state[4..4 + chunk.len()].copy_from_slice(chunk);
    state[4 + chunk.len()] ^= domain;
    state[20] ^= 1 << 63;
    state
}

fn chain(old: Digest, message: &[u64], domain: u64) -> Digest {
    message.chunks(CHUNK).fold(old, |prev, chunk| {
        let mut s = block(prev, chunk, domain);
        keccak_p12(&mut s);
        s[..4].try_into().unwrap()
    })
}

/// The hash ports Lean emits beside a circuit: twelve little-endian 32-bit word indices for each
/// port, eight inputs then four outputs.
fn lean_hash_ports(ports: &[u8]) -> Result<Vec<HashPort>, StepError> {
    if ports.len() % 48 != 0 {
        return Err(StepError::Codec);
    }
    Ok(ports
        .chunks_exact(48)
        .map(|port| {
            let word =
                |i: usize| u32::from_le_bytes(port[4 * i..4 * i + 4].try_into().unwrap()) as usize;
            HashPort {
                input: (0..8).map(word).collect(),
                output: (8..12).map(word).collect(),
            }
        })
        .collect())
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
        let hashes = lean_hash_ports(ports)?;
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
        Self::join_from_lean_wprg_hashed(bytes, &[])
    }

    /// [`Self::join_from_lean_wprg`] with the hash ports Lean emitted beside the circuit, in the
    /// encoding of [`Self::from_lean_wprg_hashed`].
    pub fn join_from_lean_wprg_hashed(bytes: &[u8], ports: &[u8]) -> Result<Self, StepError> {
        let hashes = lean_hash_ports(ports)?;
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
        Self::from_bundle(bundle, ports, &hashes)
    }

    /// A Step program from a Lean `SLBC` circuit (`Dsig.Compiler.SlabCircuit`), which unlike a
    /// `WPRG` carries uniform blocks (`Dsig.Compiler.SlabBlock.formBlock`): the template of a
    /// repeated gadget is registered once. The circuit's public words are the program's ports in
    /// order: the `state` words it starts from, the words it publishes, the `state` words it
    /// ends in. Only AND rows and blocks are a program's rows; anything else is refused.
    pub fn from_lean_slbc(bytes: &[u8], state: usize) -> Result<Self, StepError> {
        Self::from_slbc(bytes, state, state)
    }

    /// [`Self::from_lean_slbc`] for a Join key: the public words are the left child's state,
    /// the right child's state, the published words, then the joined state.
    pub fn join_from_lean_slbc(bytes: &[u8], state: usize) -> Result<Self, StepError> {
        Self::from_slbc(bytes, 2 * state, state)
    }

    fn from_slbc(bytes: &[u8], state_in: usize, state_out: usize) -> Result<Self, StepError> {
        let circuit = LoadedSlabCircuit::from_slbc_bytes(bytes).map_err(|_| StepError::Codec)?;
        if !circuit.is_word_and_only() {
            return Err(StepError::BadStatement("a cycle program has AND rows and blocks only"));
        }
        let io = circuit.pub_io_words();
        if state_out == 0 || io.len() < state_in + state_out {
            return Err(StepError::BadStatement("fewer public words than state words"));
        }
        let (ins, rest) = io.split_at(state_in);
        let (public, outs) = rest.split_at(rest.len() - state_out);
        let ports = Ports {
            state_in: ins.to_vec(),
            state_out: outs.to_vec(),
            public: public.to_vec(),
            fixed: vec![],
        };
        Self::new(circuit.word_system().clone(), ports, &[])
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

    /// Register `system` under `ports`. Each uniform block must read only
    /// words of its instance's slot (see the module documentation): one
    /// power-of-two stride `2^k`, all its words in one slot of `2^k` words,
    /// and the slots of all instances inside one application.
    pub fn new(system: WordSystem, ports: Ports, hashes: &[HashPort]) -> Result<Self, StepError> {
        let n = system.word_count;
        let bad = StepError::BadStatement("invalid cycle program ports");
        if system.validate().is_err() {
            return Err(StepError::BadStatement("invalid cycle program rows"));
        }
        let mut seen = vec![false; n];
        // Published positions are distinct statement words.
        for &i in ports.state_out.iter().chain(&ports.public) {
            if i >= n || std::mem::replace(&mut seen[i], true) {
                return Err(bad);
            }
        }
        // A Step program reads one state, a Join program two.
        if ports.state_in.is_empty()
            || (ports.state_in.len() != ports.state_out.len()
                && ports.state_in.len() != 2 * ports.state_out.len())
            || ports.state_in.iter().any(|&i| i >= n)
            || ports.fixed.iter().any(|&(i, _)| i >= n)
            || hashes.iter().any(|h| {
                h.output.len() > 17 || h.input.iter().chain(&h.output).any(|&i| i >= n)
            })
        {
            return Err(bad);
        }
        let word_vars = (n + 4).next_power_of_two().max(64).ilog2() as usize;
        if 6 + word_vars > MAX_VARS {
            return Err(StepError::BadStatement("cycle program exceeds 2^19 words"));
        }
        let slots = system
            .blocks
            .iter()
            .map(|b| slots(b, word_vars))
            .collect::<Result<_, _>>()?;
        Ok(Self {
            system,
            ports,
            hashes: hashes.to_vec(),
            copies: 1,
            pad: 0,
            word_vars,
            vars: 6 + word_vars,
            slots,
        })
    }

    /// Apply this program `copies` times in one step. Application `l + 1`
    /// starts from the state application `l` ends in (for a Join program,
    /// its left state; its right state is child `l + 2`'s). The statement
    /// keeps its shape: the final state, the words the last application
    /// publishes, and the digest extended once per application. A Join
    /// program repeated `k` times is the Join of `k + 1` children.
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
    // A Join program reads two states (`Program::new` accepts that form).
    fn joins(&self) -> bool {
        self.ports.state_in.len() == 2 * self.ports.state_out.len()
    }
    // Digest blocks of one application: a Join's right digest, the
    // published words, the new state (`Dsig.Sheetpan.Work.Reg.blocks`).
    fn digest_blocks(&self) -> usize {
        let lead = if self.joins() { 4 } else { 0 };
        (lead + self.public_words() + self.ports.state_out.len()).div_ceil(CHUNK)
    }

    pub fn capacity(&self) -> Capacity {
        let blocks = &self.system.blocks;
        Capacity {
            words: self.system.word_count,
            rows: self.system.flat_num_rows()
                + blocks.iter().map(UniformWordBlock::template_rows).sum::<usize>(),
            terms: self.system.num_terms() + blocks.iter().map(|b| b.terms.len()).sum::<usize>(),
            copies: self.copies,
            state_words: self.state_words(),
            public_words: self.public_words(),
            hashes: self.copies * self.port_blocks(),
            digest_blocks: self.copies * self.digest_blocks(),
            segment_vars: self.vars,
        }
    }

    /// The digest of a leaf that states `start`, as the Base key's Keccak
    /// rows compute it: the chain of `start` from the zero digest under
    /// the leaf domain byte (`Dsig.Sheetpan.WorkSound.BaseSound.leafDigest`).
    /// A history's digest starts here.
    pub fn leaf_digest(&self, start: &[u64]) -> Result<Digest, StepError> {
        if start.len() != self.ports.state_out.len() {
            return Err(StepError::BadStatement("cycle start length"));
        }
        Ok(chain([0; 4], start, LEAF_DOMAIN))
    }

    // Digest blocks of a leaf: its start (`Dsig.Sheetpan.Work.Base.leafChain`).
    fn leaf_blocks(&self) -> usize {
        self.ports.state_out.len().div_ceil(CHUNK)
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

    /// Children of a node of this program: one for a Step program, and
    /// for a Join program one more than its applications.
    pub fn children(&self) -> usize {
        if self.joins() {
            self.copies + 1
        } else {
            1
        }
    }

    /// Evaluate the registered relation on a complete witness. A prover
    /// uses this before spending a proof. Receivers never rely on it.
    /// `old` is the children's states in order: one state for a Step
    /// program, [`Self::children`] states for a Join program.
    pub fn check(&self, old: &[u64], witness: &[u64]) -> Result<(), StepError> {
        let s = self.ports.state_out.len();
        if witness.len() != self.witness_words() {
            return Err(StepError::BadStatement("cycle witness length"));
        }
        if old.len() != self.children() * s {
            return Err(StepError::BadStatement("cycle children's states length"));
        }
        let mut state = old[..self.ports.state_in.len()].to_vec();
        for copy in 0..self.copies {
            if copy > 0 && self.joins() {
                state.extend_from_slice(&old[(copy + 1) * s..(copy + 2) * s]);
            }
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
                if h.digest(w).iter().ne(h.output.iter().map(|&i| &w[i])) {
                    return Err(StepError::BadStatement("incorrect program hash"));
                }
            }
            state = self.state_at(witness, copy);
        }
        Ok(())
    }

    /// `Dsig.Sheetpan.Work.Reg.params` of this program in a Step key, or
    /// with `join` a Join key, whose children's work words start at
    /// statement word `at`, in a work segment of `work_vars` variables.
    /// The test `params_are_lean_reg_params` checks it against the words a
    /// Lean `#guard` computes for the same registration
    /// (`PanZk.Zkvm.CycleWork.journalParams`).
    fn params(&self, join: bool, at: usize, rows: Rows, tree_vars: usize, work_vars: usize) -> Vec<u64> {
        let sys = &self.system;
        let p = &self.ports;
        let header = [
            self.copies,
            self.word_vars,
            work_vars - 6 - self.word_vars,
            usize::from(join),
            at,
            rows.base,
            rows.instances,
            tree_vars - 11,
            uni::PIN_WORD,
            sys.word_count,
            self.pad,
            self.hashes.len(),
            sys.flat_num_rows(),
            self.port_blocks(),
        ];
        let mut lists = vec![
            indices(&p.state_in),
            indices(&p.state_out),
            indices(&p.public),
            p.fixed.iter().map(|&(i, _)| i as u64).collect(),
            p.fixed.iter().map(|&(_, v)| v).collect(),
            sys.consts.iter().flatten().copied().collect(),
        ];
        let mut offset = 0;
        for h in &self.hashes {
            lists.push(indices(&h.input));
            lists.push(indices(&h.output));
            lists.push(vec![offset as u64]);
            offset += h.blocks();
        }
        for row in 0..sys.flat_num_rows() {
            for side in 0..3 {
                let terms = sys.row_terms(row, side);
                lists.push(terms.iter().map(|t| u64::from(t.word_idx)).collect());
                lists.push(terms.iter().map(|t| u64::from(t.op)).collect());
            }
        }
        encode(&header, &lists)
    }

    /// `Dsig.Sheetpan.Blocks.Reg.params` of this program's uniform blocks.
    /// The test `program_blocks` checks it against the words a Lean `#guard`
    /// computes from the same block (`Dsig.Compiler.SlabProgramBlocks`).
    fn block_params(&self, work_vars: usize) -> Vec<u64> {
        let blocks = &self.system.blocks;
        let header = [
            self.copies,
            self.word_vars,
            work_vars - 6 - self.word_vars,
            blocks.len(),
        ];
        let mut lists = vec![];
        let mut first = 0;
        for (b, s) in blocks.iter().zip(&self.slots) {
            lists.push(indices(&[s.slot, s.k, b.count, b.template_rows(), first]));
            first += b.template_rows();
        }
        for (b, s) in blocks.iter().zip(&self.slots) {
            for row in 0..b.template_rows() {
                for side in 0..3 {
                    let terms = b.row_terms(row, side);
                    lists.push(terms.iter().map(|t| s.words[t.word_idx as usize]).collect());
                    lists.push(terms.iter().map(|t| u64::from(t.op)).collect());
                }
                lists.push(b.consts[row].to_vec());
            }
        }
        encode(&header, &lists)
    }

    /// Keccak blocks of the hash ports of one application
    /// (`Dsig.Sheetpan.Work.Reg.portTotal`).
    fn port_blocks(&self) -> usize {
        self.hashes.iter().map(HashPort::blocks).sum()
    }

    /// Keccak instances of a step below the rest of the tree segment's:
    /// the digest blocks and hash ports of every application
    /// (`Dsig.Sheetpan.Work.first`).
    fn keccak_rows(&self) -> usize {
        self.copies * (self.digest_blocks() + self.port_blocks())
    }

    // The work segment `name` and its variables: at least this program's,
    // so that a key of fewer applications installs into a segment a
    // registration sizes for its widest program of the same rows (one Join
    // program at two arities). The regions span the whole segment; rows
    // are active on the first `copies` lanes.
    fn segment(&self, layout: &Layout, name: &str) -> Result<(SegId, usize), String> {
        let seg = layout.id(name).ok_or("missing work segment")?;
        let vars = layout.segment(seg).vars;
        if vars < self.vars {
            return Err("work segment width".into());
        }
        Ok((seg, vars))
    }
}

fn indices(words: &[usize]) -> Vec<u64> {
    words.iter().map(|&i| i as u64).collect()
}

/// The slots a uniform block reads, if it has the form of
/// `Dsig.Compiler.SlabCall.ofUniform` with every word inside its slot and
/// its instances' slots inside one application of `2^word_vars` words.
fn slots(b: &UniformWordBlock, word_vars: usize) -> Result<Slots, StepError> {
    let refuse = |why| Err(StepError::BadStatement(why));
    if b.is_empty() {
        return refuse("empty uniform block");
    }
    let mut stride = None;
    let mut offs = Vec::with_capacity(b.refs.len());
    for r in &b.refs {
        let WordBlockRef::Affine { off, stride: s } = *r else {
            return refuse("uniform block reads an instance index");
        };
        if s == 0 {
            return refuse("uniform block reads a word shared by its instances");
        }
        if !s.is_power_of_two() {
            return refuse("uniform block stride is not a power of two");
        }
        if stride.is_some_and(|t| t != s) {
            return refuse("uniform block words have different strides");
        }
        stride = Some(s);
        offs.push(off);
    }
    let Some(stride) = stride else {
        return refuse("uniform block reads no words");
    };
    let k = stride.trailing_zeros() as usize;
    let slot = offs[0] >> k;
    if offs.iter().any(|&off| off >> k != slot) {
        return refuse("uniform block words lie in different slots");
    }
    if k > word_vars || slot + b.count > 1 << (word_vars - k) {
        return refuse("uniform block wider than an application");
    }
    Ok(Slots {
        slot,
        k,
        words: offs.iter().map(|&off| (off - (slot << k)) as u64).collect(),
    })
}

/// `Dsig.Sheetpan.Work.encode`: the header, each list's start and length,
/// then the lists.
fn encode(header: &[usize], lists: &[Vec<u64>]) -> Vec<u64> {
    let mut out: Vec<u64> = header.iter().map(|&w| w as u64).collect();
    let mut start = header.len() + 2 * lists.len();
    for l in lists {
        out.extend([start as u64, l.len() as u64]);
        start += l.len();
    }
    out.extend(lists.iter().flatten());
    out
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

// The `len` statement words the installed template published from `at`.
fn read_back(spec: &UnifiedStepSpec, words: &[u64], at: usize, len: usize, public: &mut [u64]) {
    for i in at..at + len {
        public[i] = words[spec.dynamic_positions[i]];
    }
}

/// Base key: the leaf states its first state, publishes it, zero public
/// words and padding, and the leaf digest of the state, one chain of
/// digest blocks in the tree segment directly below `rows.base`. The state
/// is the constant of `Start::Constant` and otherwise `stated`; a
/// registration compile without a leaf to prove passes `None`, which
/// states zeros and gives the same key.
#[allow(clippy::too_many_arguments)]
pub(super) fn base(
    layout: &Layout,
    program: &Program,
    start: &Start,
    stated: Option<&[u64]>,
    rows: Rows,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    public: &mut Vec<u64>,
) -> Result<(), String> {
    let (seg, vars) = program.segment(layout, "work")?;
    let p = &program.ports;
    let s = p.state_out.len();
    if s == 0 {
        return Err("a leaf states a nonempty first state".into());
    }
    let (fixed, checkpoint) = match start {
        Start::Constant(values) if values.len() == s => (values.clone(), vec![]),
        Start::Constant(_) => return Err("initial state length".into()),
        Start::Stated | Start::Verified(_) => (vec![], vec![]),
        Start::Checkpoint(c) => (vec![], c.to_vec()),
    };
    let values = match (start, stated) {
        (Start::Constant(values), Some(v)) if v != values => {
            return Err("the stated start is not the registered constant".into())
        }
        (Start::Constant(values), _) => values.clone(),
        (_, Some(v)) if v.len() == s => v.to_vec(),
        (_, Some(_)) => return Err("stated start length".into()),
        (_, None) => vec![0; s],
    };
    if let (Start::Checkpoint(c), Some(_)) = (start, stated) {
        if program.leaf_digest(&values).map_err(|e| format!("{e:?}"))? != *c {
            return Err("the stated start is not at the checkpoint".into());
        }
    }
    let at = public.len();
    if spec.dynamic_positions.len() != at {
        return Err("work statement position".into());
    }
    let first = rows
        .base
        .checked_sub(program.leaf_blocks())
        .ok_or("no Keccak rows for the leaf digest")?;
    let tree = tree(layout, spec, rows, first)?;
    let params = encode(
        &[
            program.system.word_count,
            program.pad,
            at,
            vars - 6,
            rows.instances,
            first,
            layout.segment(tree).vars - 11,
        ],
        &[indices(&p.state_out), indices(&p.public), fixed, checkpoint],
    );
    let range = layout.word_range(seg);
    words[range.clone()].fill(0);
    for (&i, &v) in p.state_out.iter().zip(&values) {
        words[range.start + i] = v;
    }
    Template::decode(WORK_BASE)?
        .piece(&params)?
        .install(layout, &[seg, tree], words, spec)?;
    let len = spec.dynamic_positions.len() - at;
    public.resize(at + len, 0);
    read_back(spec, words, at, len, public);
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

/// Join key: join the children by a left comb of the join program, one
/// application per child after the first ([`Program::repeated`] with
/// `children.len() - 1` copies): application 0 runs from child 0's state
/// then child 1's, application `l + 1` from the state application `l` ends
/// in then child `l + 2`'s. Publish the last application's state and
/// public words and the digest chained once per application, each time
/// over the next child's digest. Every child's statement holds its work
/// words at `at`.
#[allow(clippy::too_many_arguments)]
pub(super) fn join(
    layout: &Layout,
    children: &[(SegId, &[u64])],
    program: &Program,
    witness: Option<&[u64]>,
    rows: Rows,
    at: usize,
    words: &mut [u64],
    spec: &mut UnifiedStepSpec,
    public: &mut [u64],
) -> Result<(), String> {
    if !program.joins() || children.len() != program.children() {
        return Err("a join program applies once per child after the first".into());
    }
    apply(
        layout, "join", children, program, witness, rows, at, words, spec, public,
    )
}

// A Step program has one child and a Join program one more than its
// applications: write the traces, then install
// `Dsig.Sheetpan.Work.template`, and `Dsig.Sheetpan.Blocks.template` for a
// program with blocks.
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
    let (seg, vars) = program.segment(layout, name)?;
    let range = layout.word_range(seg);
    let p = &program.ports;
    let s = p.state_out.len();
    let m = p.public.len() + program.pad;
    let join = program.joins();
    if children.len() != program.children()
        || children
            .iter()
            .any(|(_, pins)| at + s + m + 4 > pins.len() || pins.len() != public.len())
        || spec.dynamic_positions.len() != public.len()
    {
        return Err("work pins".into());
    }
    let n = program.system.word_count;
    let k = program.copies;
    words[range.clone()].fill(0);
    if let Some(witness) = witness {
        if witness.len() != k * n {
            return Err("cycle witness length".into());
        }
        for copy in 0..k {
            let to = range.start + (copy << program.word_vars);
            words[to..to + n].copy_from_slice(program.trace(witness, copy));
        }
    }
    let first = rows
        .base
        .checked_sub(program.keccak_rows())
        .ok_or("too many program hashes")?;
    let tree = tree(layout, spec, rows, first)?;
    let mut segs = vec![seg, tree];
    segs.extend(children.iter().map(|&(child, _)| child));
    let params = program.params(join, at, rows, layout.segment(tree).vars, vars);
    Template::decode(WORK)?
        .piece(&params)?
        .install(layout, &segs, words, spec)?;
    if !program.system.blocks.is_empty() {
        Template::decode(BLOCKS)?
            .piece(&program.block_params(vars))?
            .install(layout, &[seg], words, spec)?;
    }
    read_back(spec, words, at, s + m + 4, public);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::transition::wrap::opening::empty;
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

    // `PanZk.Zkvm.CycleWork.journalParams`: `Dsig.Sheetpan.Work.Reg.params`
    // of `reg journalStep journalPorts [journalPort, wideJournalPort] false
    // journalLayout`, which a `#guard` there checks.
    const JOURNAL_PARAMS: [u64; 172] = [
        2, 6, 1, 0, 5, 100, 128, 3, 1024, 15, 0, 2, 3, 3, 74, 5, 79, 5, 84, 4, 88, 0, 88, 0, 88, 9, 97,
        8, 105, 4, 109, 1, 110, 20, 130, 5, 135, 1, 136, 0, 136, 0, 136, 0, 136, 0, 136, 1, 137, 1,
        138, 2, 140, 2, 142, 2, 144, 2, 146, 6, 152, 6, 158, 2, 160, 2, 162, 2, 164, 2, 166, 3, 169, 3,
        0, 1, 2, 3, 4, 10, 11, 12, 13, 14, 5, 6, 7, 8, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 2, 3, 5, 6, 7,
        8, 10, 11, 12, 13, 0, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 0, 1, 2, 3, 4, 10, 11,
        12, 13, 0, 1, 9, 0, 9, 14, 257, 257, 4, 14, 257, 257, 4, 9, 14, 4, 9, 14, 257, 257, 257, 0, 0,
        0, 4, 14, 16130, 16130, 9, 14, 16130, 16130, 4, 9, 14, 16130, 16130, 16130,
    ];

    // `Program::params` is the Lean template's parameter layout: the
    // journal program with its port, a second two-block port and two
    // copies (`CycleWork.journalLayout`).
    #[test]
    fn params_are_lean_reg_params() {
        let one = Program::from_lean_wprg_hashed(JOURNAL, JOURNAL_PORTS).unwrap();
        let wide = HashPort {
            input: (0..20).map(|i| i % 15).collect(),
            output: vec![10, 11, 12, 13, 0],
        };
        let hashes = [one.hashes[0].clone(), wide];
        let program = Program::new(one.system.clone(), one.ports.clone(), &hashes)
            .unwrap()
            .repeated(2)
            .unwrap();
        let rows = Rows {
            base: 100,
            instances: 128,
        };
        assert_eq!(program.params(false, 5, rows, 14, program.vars()), JOURNAL_PARAMS);
    }

    // PanZk.Zkvm.CycleJournal: the head is the port's hash of the head and
    // the request, and the sequence number grows by one (journal_sound).
    #[test]
    fn lean_hash_ports() {
        let p = Program::from_lean_wprg_hashed(JOURNAL, JOURNAL_PORTS).unwrap();
        assert_eq!(
            p.hashes,
            [HashPort { input: vec![0, 1, 2, 3, 5, 6, 7, 8], output: vec![10, 11, 12, 13] }]
        );
        assert_eq!((p.state_words(), p.public_words(), p.witness_words()), (5, 4, 15));
        assert!(Program::from_lean_wprg_hashed(JOURNAL, &JOURNAL_PORTS[..47]).is_err());
        let old = [9, 8, 7, 6, 41];
        let mut w = vec![0; 15];
        w[..5].copy_from_slice(&old);
        w[5..9].copy_from_slice(&[1, 2, 3, 4]);
        w[9] = 1;
        // One block: eight message words, the domain byte and the last
        // rate bit.
        let mut s = [0u64; 25];
        s[..8].copy_from_slice(&[9, 8, 7, 6, 1, 2, 3, 4]);
        s[8] = 0x1f;
        s[16] = 1 << 63;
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

    fn port() -> HashPort {
        HashPort {
            input: vec![0, 1, 2, 3, 8, 9, 10, 11],
            output: vec![36, 37, 38, 39],
        }
    }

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
        Program::new(sys, ports, &[port()]).unwrap()
    }

    fn hashing_trace(old: [u64; 4], salt: u64) -> Vec<u64> {
        let mut w = vec![0; 40];
        w[..4].copy_from_slice(&old);
        for i in 8..28 {
            w[i] = salt + i as u64;
        }
        w[30] = 99;
        let out = port().digest(&w);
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

    // Four flat rows pass the state on, its first word XOR word 18. One
    // block of two template rows over slots of four words from slot 4,
    // three instances: word 2 of an instance is word 0 AND word 1, word 3
    // is word 0 XOR word 1 rotated right by 8 XOR 0x55.
    fn blocked_system() -> (WordSystem, Ports) {
        use dsig_slab::word_ops::{ShiftOp, WordLin};
        let mut sys = WordSystem::new(28);
        for i in 0..4 {
            let mut c = WordLin::word(i).xor_with(&WordLin::word(4 + i));
            if i == 0 {
                c = c.xor_with(&WordLin::word(18));
            }
            sys.push_lin(&WordLin::zero(), &WordLin::zero(), &c);
        }
        let refs = (16..20)
            .map(|off| WordBlockRef::Affine { off, stride: 4 })
            .collect();
        let mut block = UniformWordBlock::new(3, 0, refs);
        block.push_lin(&WordLin::word(0), &WordLin::word(1), &WordLin::word(2));
        block.push_lin(
            &WordLin::zero(),
            &WordLin::zero(),
            &WordLin::word(0)
                .xor_with(&WordLin::shifted(1, ShiftOp::Rotr64(8)))
                .xor_with(&WordLin::word(3))
                .xor_with(&WordLin::from_const(0x55)),
        );
        sys.push_block(block);
        let ports = Ports {
            state_in: (0..4).collect(),
            state_out: (4..8).collect(),
            public: vec![8],
            fixed: vec![],
        };
        (sys, ports)
    }

    fn blocked_trace(old: [u64; 4], m: u64) -> Vec<u64> {
        let mut w = vec![0; 28];
        w[..4].copy_from_slice(&old);
        w[8] = m;
        for i in 0..3 {
            let s = 16 + 4 * i;
            w[s] = m.rotate_left(7 * i as u32) ^ old[i];
            w[s + 1] = !m ^ old[3];
            w[s + 2] = w[s] & w[s + 1];
            w[s + 3] = w[s] ^ w[s + 1].rotate_right(8) ^ 0x55;
        }
        w[4] = old[0] ^ w[18];
        w[5..8].copy_from_slice(&old[1..]);
        w
    }

    // Two applications of the program, each from the state the one before
    // ends in.
    fn blocked_witness(old: [u64; 4], messages: [u64; 2]) -> Vec<u64> {
        let first = blocked_trace(old, messages[0]);
        let next = first[4..8].try_into().unwrap();
        let mut w = first;
        w.extend(blocked_trace(next, messages[1]));
        w
    }

    // `Dsig.Compiler.SlabProgramBlocks`: the `#guard` on
    // `Blocks.Reg.params` of `ofUniform 2 4 testBlock`, two applications of
    // 64 words.
    const BLOCK_PARAMS: [u64; 57] = [
        2, 6, 1, 1, 34, 5, 39, 1, 40, 1, 41, 1, 42, 1, 43, 1, 44, 1, 45, 3, 48, 0, 48, 0, 48, 0, 48,
        0, 48, 3, 51, 3, 54, 3, 4, 2, 3, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 1, 3, 0, 2053, 0, 0, 0,
        85,
    ];

    // A program with a uniform block registers it once per application:
    // the key decides every witness as `Program::check` does, and every
    // word an instance reads is bound in both applications.
    #[test]
    fn program_blocks() {
        let (sys, ports) = blocked_system();
        let program = Program::new(sys, ports, &[]).unwrap().repeated(2).unwrap();
        assert_eq!(program.block_params(program.vars()), BLOCK_PARAMS);
        let c = program.capacity();
        assert_eq!((c.words, c.rows, c.terms), (28, 6, 15));
        let old = [3, 1, 4, 1];
        let witness = blocked_witness(old, [0x1234_5678_9abc_def0, 77]);
        program.check(&old, &witness).unwrap();
        let mut f = assemble(&program, &old, [5, 6, 7, 8], &witness);
        check(&f).unwrap();
        assert_eq!(&f.public[3..7], &program.state_of(&witness)[..]);
        assert_eq!(f.public[7], 77);
        assert_eq!(
            &f.public[8..],
            &program
                .digest(
                    program
                        .digest([5, 6, 7, 8], &program.public_at(&witness, 0), &program.state_at(&witness, 0))
                        .unwrap(),
                    &[77],
                    &program.state_of(&witness),
                )
                .unwrap()
        );

        let key = f.spec.spec_digest();
        let other = blocked_witness(old, [9, 10]);
        let g = assemble(&program, &old, [5, 6, 7, 8], &other);
        assert_eq!(g.spec.spec_digest(), key);
        check(&g).unwrap();
        for (copy, word) in [(0, 18), (1, 27), (1, 16)] {
            let mut w = other.clone();
            w[copy * 28 + word] ^= 1 << 33;
            assert!(program.check(&old, &w).is_err());
            let g = assemble(&program, &old, [5, 6, 7, 8], &w);
            assert_eq!(g.spec.spec_digest(), key);
            assert!(check(&g).is_err(), "application {copy} word {word}");
        }

        let work = f.layout.word_range(f.layout.id("work").unwrap()).start;
        for copy in 0..2 {
            for word in 16..28 {
                let at = work + (copy << 6) + word;
                f.words[at] ^= 1 << 9;
                assert!(check(&f).is_err(), "application {copy} word {word}");
                f.words[at] ^= 1 << 9;
            }
        }
        check(&f).unwrap();

        // Blocks that are not slot blocks of one application are refused.
        for (r, why) in [
            (
                WordBlockRef::Affine { off: 15, stride: 4 },
                "uniform block words lie in different slots",
            ),
            (
                WordBlockRef::Affine { off: 17, stride: 0 },
                "uniform block reads a word shared by its instances",
            ),
            (
                WordBlockRef::Affine { off: 17, stride: 2 },
                "uniform block words have different strides",
            ),
            (WordBlockRef::Index, "uniform block reads an instance index"),
        ] {
            let (mut sys, ports) = blocked_system();
            sys.blocks[0].refs[1] = r;
            assert!(
                matches!(Program::new(sys, ports, &[]), Err(StepError::BadStatement(m)) if m == why),
                "{why}"
            );
        }
        // One instance whose slot of 128 words is wider than the 64 words
        // of an application.
        let (mut sys, ports) = blocked_system();
        sys.blocks[0].count = 1;
        for r in &mut sys.blocks[0].refs {
            if let WordBlockRef::Affine { stride, .. } = r {
                *stride = 128;
            }
        }
        assert!(matches!(
            Program::new(sys, ports, &[]),
            Err(StepError::BadStatement("uniform block wider than an application"))
        ));
    }

    // A Join program over four-word states: the joined state is the left
    // state XOR the right state, its first word also XOR the public word.
    fn xor_join() -> Program {
        use dsig_slab::word_ops::WordLin;
        let mut sys = WordSystem::new(13);
        for i in 0..4 {
            let mut c = WordLin::word(8 + i)
                .xor_with(&WordLin::word(i))
                .xor_with(&WordLin::word(4 + i));
            if i == 0 {
                c = c.xor_with(&WordLin::word(12));
            }
            sys.push_lin(&WordLin::zero(), &WordLin::zero(), &c);
        }
        let ports = Ports {
            state_in: (0..8).collect(),
            state_out: (8..12).collect(),
            public: vec![12],
            fixed: vec![],
        };
        Program::new(sys, ports, &[]).unwrap()
    }

    fn xor_join_trace(left: [u64; 4], right: [u64; 4], m: u64) -> Vec<u64> {
        let mut w = left.to_vec();
        w.extend(right);
        w.extend((0..4).map(|i| left[i] ^ right[i] ^ if i == 0 { m } else { 0 }));
        w.push(m);
        w
    }

    // The comb of `kids` (state, digest) under one public word per
    // application: the witness, the final state and the final digest.
    fn xor_comb(kids: &[([u64; 4], Digest)], messages: &[u64]) -> (Vec<u64>, [u64; 4], Digest) {
        let one = xor_join();
        let (mut state, mut digest, mut witness) = (kids[0].0, kids[0].1, vec![]);
        for (l, &m) in messages.iter().enumerate() {
            let (right, d) = kids[l + 1];
            let w = xor_join_trace(state, right, m);
            state = one.state_of(&w).try_into().unwrap();
            digest = one.join_digest(digest, d, &[m], &state).unwrap();
            witness.extend(w);
        }
        (witness, state, digest)
    }

    // A Join node over stand-in child statements laid out as `assemble`
    // lays out a Step's child, the statement at child 0's pins.
    fn assemble_join(program: &Program, kids: &[([u64; 4], Digest)], witness: &[u64]) -> Fixture {
        let names: Vec<String> = (0..kids.len()).map(|i| format!("main{i}")).collect();
        let mut segments = vec![("tree", 25)];
        segments.extend(names.iter().map(|n| (n.as_str(), uni::SEGMENT_VARS)));
        segments.push(("join", program.vars()));
        let layout = Layout::new(&segments).unwrap();
        let mut words = vec![0; layout.words()];
        let mut spec = empty();
        let mut pins = vec![];
        for (i, (state, digest)) in kids.iter().enumerate() {
            let mut p = vec![7, 8, 9];
            p.extend_from_slice(state);
            p.extend(vec![0; program.public_words()]);
            p.extend(digest);
            let start = layout.word_range(layout.id(&names[i]).unwrap()).start;
            for (j, &v) in p.iter().enumerate() {
                words[start + uni::compact_pin_word(j)] = v;
                if i == 0 {
                    spec.dynamic_positions.push(start + uni::compact_pin_word(j));
                }
            }
            pins.push(p);
        }
        let mut public = pins[0].clone();
        let children: Vec<(SegId, &[u64])> = names
            .iter()
            .zip(&pins)
            .map(|(n, p)| (layout.id(n).unwrap(), &p[..]))
            .collect();
        join(
            &layout,
            &children,
            program,
            Some(witness),
            Rows {
                instances: 8192,
                base: super::super::super::wrap::COMPACT_TREE_BASE,
            },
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

    const KIDS: [([u64; 4], Digest); 4] = [
        ([1, 2, 3, 4], [11, 12, 13, 14]),
        ([5, 6, 7, 8], [21, 22, 23, 24]),
        ([9, 10, 11, 12], [31, 32, 33, 34]),
        ([13, 14, 15, 16], [41, 42, 43, 44]),
    ];

    // Four children in one node: three applications of the join program,
    // each from the state the one before ends in and the next child's
    // (`PanZk.Zkvm.CycleWork.comb_sound`). The statement is the one three
    // binary Joins down the left spine reach.
    #[test]
    fn join_of_four_children_is_a_left_comb() {
        let program = xor_join().repeated(3).unwrap();
        assert_eq!(program.children(), 4);
        assert_eq!(program.statement_words(), xor_join().statement_words());
        let (witness, state, digest) = xor_comb(&KIDS, &[0xa, 0xb, 0xc]);
        let old: Vec<u64> = KIDS.iter().flat_map(|k| k.0).collect();
        program.check(&old, &witness).unwrap();
        assert!(program.check(&old[..12], &witness).is_err());
        let mut f = assemble_join(&program, &KIDS, &witness);
        check(&f).unwrap();
        assert_eq!(&f.public[3..7], &state);
        assert_eq!(f.public[7], 0xc);
        assert_eq!(&f.public[8..], &digest);

        // One registration for every witness.
        let key = f.spec.spec_digest();
        let (other, _, _) = xor_comb(&KIDS, &[1, 2, 3]);
        let g = assemble_join(&program, &KIDS, &other);
        assert_eq!(g.spec.spec_digest(), key);
        check(&g).unwrap();
        // A lane whose right state is not its child's: the lane and every
        // lane after it are correct applications from the states they read.
        for copy in 1..3 {
            let mut w = witness.clone();
            for lane in copy..3 {
                let at = lane * 13;
                if lane == copy {
                    w[at + 4] ^= 1;
                } else {
                    w[at] ^= 1;
                }
                w[at + 8] ^= 1;
            }
            assert!(program.check(&old, &w).is_err());
            let g = assemble_join(&program, &KIDS, &w);
            assert_eq!(g.spec.spec_digest(), key);
            assert!(check(&g).is_err(), "lane {copy} detached from child {}", copy + 1);
        }

        for i in 3..f.public.len() {
            f.public[i] ^= 1;
            assert!(check(&f).is_err(), "public word {i}");
            f.public[i] ^= 1;
        }
        // Every child's state and digest pins are read.
        for n in 0..4 {
            let main = f.layout.word_range(f.layout.id(&format!("main{n}")).unwrap()).start;
            for i in (3..7).chain(8..12) {
                f.words[main + uni::compact_pin_word(i)] ^= 1;
                assert!(check(&f).is_err(), "child {n} pin {i}");
                f.words[main + uni::compact_pin_word(i)] ^= 1;
            }
        }
        check(&f).unwrap();
    }

    // Two children are one application, the binary Join.
    #[test]
    fn join_of_two_children_is_one_application() {
        let program = xor_join();
        assert_eq!(program.children(), 2);
        let (witness, state, digest) = xor_comb(&KIDS[..2], &[0xa]);
        assert_eq!(
            digest,
            program.join_digest(KIDS[0].1, KIDS[1].1, &[0xa], &state).unwrap()
        );
        let f = assemble_join(&program, &KIDS[..2], &witness);
        check(&f).unwrap();
        assert_eq!(&f.public[3..7], &state);
        assert_eq!(&f.public[8..], &digest);
        assert_ne!(
            f.spec.spec_digest(),
            assemble_join(&xor_join().repeated(3).unwrap(), &KIDS, &xor_comb(&KIDS, &[0xa, 0xb, 0xc]).0)
                .spec
                .spec_digest()
        );
    }

    #[test]
    fn base_publishes_the_stated_start_and_its_leaf_digest() {
        let program = mixer();
        let layout = Layout::new(&[
            ("tree", 25),
            ("main", uni::SEGMENT_VARS),
            ("work", program.vars()),
        ])
        .unwrap();
        let main = layout.id("main").unwrap();
        let at = layout.word_range(main).start;
        let pins = vec![0, 0, 11, 12, 13, 14];
        let rows = Rows {
            instances: 8192,
            base: super::super::super::wrap::COMPACT_TREE_BASE,
        };
        let stated = [21, 22, 23, 24];
        let checkpoint = program.leaf_digest(&stated).unwrap();
        let cases = [
            (Start::Constant(vec![5, 6, 7, 8]), None, [5, 6, 7, 8]),
            (Start::Stated, Some(&stated[..]), stated),
            (Start::Checkpoint(checkpoint), Some(&stated[..]), stated),
        ];
        for (start, values, want) in cases {
            let mut words = vec![0; layout.words()];
            let mut spec = empty();
            for (i, &v) in pins.iter().enumerate() {
                words[at + uni::compact_pin_word(i)] = v;
                spec.dynamic_positions.push(at + uni::compact_pin_word(i));
            }
            let mut public = pins.clone();
            base(&layout, &program, &start, values, rows, &mut words, &mut spec, &mut public)
                .unwrap();
            spec.validate(&layout).unwrap();
            assert_eq!(&public[6..10], &want);
            assert_eq!(public[10], 0);
            assert_eq!(&public[11..], &program.leaf_digest(&want).unwrap());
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
                assert!(decide(&words, &public).is_err(), "{start:?} statement word {i}");
                public[i] ^= 1;
            }
            let work = layout.word_range(layout.id("work").unwrap()).start;
            for i in [4, 5, 6, 7] {
                words[work + i] ^= 1;
                let accepted = decide(&words, &public).is_ok();
                words[work + i] ^= 1;
                assert!(!accepted, "{start:?} stated start word {i}");
            }
        }
        let other = program.leaf_digest(&[1, 2, 3, 4]).unwrap();
        assert_ne!(other, program.leaf_digest(&stated).unwrap());
        for (start, values) in [
            (Start::Constant(vec![1]), None),
            (Start::Constant(vec![5, 6, 7, 8]), Some(&stated[..])),
            (Start::Checkpoint(other), Some(&stated[..])),
            (Start::Stated, Some(&stated[..3])),
        ] {
            assert!(
                base(
                    &layout,
                    &program,
                    &start,
                    values,
                    rows,
                    &mut vec![0; layout.words()],
                    &mut empty(),
                    &mut vec![],
                )
                .is_err(),
                "{start:?}"
            );
        }
    }
}
