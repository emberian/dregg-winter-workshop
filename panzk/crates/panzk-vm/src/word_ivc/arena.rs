//! Lower immutable SemVM Arena effects to WordAnd rows.
//! The initial pairs are existential. The surrounding registration must
//! separately embed the region, bind non-memory effects and interpret its
//! returned pair. No host-supplied assignment determines circuit wiring.

use crate::sem_vm::{ArenaPort, SemEffect, SemRegion, SemVmProgram, StateRootMode};
use dsig_sheetpan::StepError;
use dsig_sheetpan::transition::prefix::{Count, Cycle, Ports, Program};
use dsig_slab::word_ops::{ShiftOp, WordLin as L, WordSystem, WordSystemComposer};
use std::collections::{BTreeMap, BTreeSet};

#[path = "arena/projection.rs"]
pub mod projection;

#[derive(Clone, Copy)]
enum Memory<'a> {
    Decoded,
    // Elide the heap if all initial addresses are statically disjoint.
    Auto,
    // Only the indices are supplied by the prover. The verifier supplies
    // the actual pairs and the length of the image.
    Projected {
        image: &'a [u64],
        reads: &'a [Option<u64>],
    },
}

const TOO_LARGE: StepError = StepError::BadStatement("Arena exceeds cycle program capacity");
/// The most words `Program::new` registers for one step (2^19 with its
/// four reserved words). Rows are bounded by the same number.
pub(crate) const MAX_WORDS: usize = (1 << 19) - 4;

/// Four state words of a root activation: the input record and the reply.
pub type State = [u64; 4];

/// Word indices of the root activation's input and reply.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RootPorts {
    pub input: [usize; 4],
    pub output: [usize; 4],
}

impl RootPorts {
    /// The cycle ports of one activation: the input as the state it starts
    /// from, the reply as the next state, nothing published.
    pub fn cycle(&self) -> Ports {
        Ports {
            state_in: self.input.to_vec(),
            state_out: self.output.to_vec(),
            public: vec![],
            fixed: vec![],
        }
    }
}

/// Bounds on a decoded heap. A full-image read multiplexes over every
/// cell, so its rows grow with the image; a projected read does not. These
/// keep a fully decoded heap small, well under [`MAX_WORDS`].
const HEAP_WORDS: usize = 4096;
const HEAP_ROWS: usize = 2048;

const ONCE: Count = [1, 0, 0, 0, 0];

/// Prove one application of `program` from `input` as a cycle registered
/// at that constant start: its leaf, then one Step. A receiver decides the
/// receipt with [`verify_once`] at count one.
pub fn prove_once(
    program: Program,
    input: State,
    witness: &[u64],
    seed: [u8; 32],
) -> Result<Vec<u8>, StepError> {
    let cycle = Cycle::register(program, input.to_vec())?;
    let mut leaf_seed = seed;
    leaf_seed[31] ^= 0x80;
    let leaf = cycle.leaf(leaf_seed)?;
    cycle.advance([0; 5], &leaf, witness, seed)
}

/// Register `program` at the constant start `input`, decide `receipt` at
/// count one and return the state it proves.
pub fn verify_once(program: Program, input: State, receipt: &[u8]) -> Result<State, StepError> {
    let accepted = Cycle::register(program, input.to_vec())?.verify(ONCE, receipt)?;
    accepted.state.try_into().map_err(|_| StepError::Codec)
}
const BAD_ALLOC: StepError = StepError::BadStatement("expected an Arena pair return");

/// A successful flat activation with only immutable reads and allocations.
/// Input is [entry, arg0, arg1, region cost]. Output is the four words of
/// its returned pair of cells. The initial heap is existential, with the
/// registered size. This establishes neither an authenticated pre-state
/// nor a transition between account commitments.
pub struct ArenaRelation<'a> {
    program: &'a SemVmProgram,
    entry: usize,
    plan: ArenaPlan,
    system: WordSystem,
    ports: RootPorts,
    /// `(word, copy)` for each reply word that repeats an earlier one.
    copies: Vec<(usize, usize)>,
}

impl<'a> ArenaRelation<'a> {
    /// Embed this entry's actual gate system. Reject additional effects
    /// to prevent unconstrained oracle replies.
    pub fn compile(
        program: &'a SemVmProgram,
        entry: usize,
        initial_cells: usize,
    ) -> Result<Self, StepError> {
        Self::lower(program, entry, initial_cells, Memory::Decoded)
    }

    fn lower(
        program: &'a SemVmProgram,
        entry: usize,
        initial_cells: usize,
        memory: Memory<'_>,
    ) -> Result<Self, StepError> {
        let bad =
            StepError::BadStatement("expected a flat ArenaHashPtr region with only memory effects");
        let r = program.regions().get(entry).ok_or(StepError::Codec)?;
        if program.root_mode() != StateRootMode::ArenaHashPtr
            || !program.channels().is_empty()
            || r.region_id != entry as u64
            || !r.carry_words().is_empty()
            || r.field.is_some()
            || !r.muls.is_empty()
            || r.cost == 0
            || r.effects
                .iter()
                .any(|e| !matches!(e, SemEffect::Read(_) | SemEffect::Alloc { .. }))
        {
            return Err(bad);
        }
        let Some(SemEffect::Alloc { cells, .. }) = r.effects.last() else {
            return Err(BAD_ALLOC);
        };
        if r.system.word_count > MAX_WORDS || r.system.num_rows() > MAX_WORDS {
            return Err(TOO_LARGE);
        }
        let mut c = WordSystemComposer::empty();
        let map = c.alloc_vec(r.system.word_count);
        c.embed(&r.system, &map).map_err(|_| StepError::Codec)?;
        let plan = ArenaPlan::pair(&mut c, r, 0, initial_cells, memory)?;
        // A region may return one word in two places (two zeros, say); the reply's ports are distinct words.
        let mut output = [cells[0][1], cells[0][2], cells[1][1], cells[1][2]];
        let mut copies = Vec::new();
        for k in 1..output.len() {
            if output[..k].contains(&output[k]) {
                let copy = c.alloc_word();
                copies.push((output[k], copy));
                output[k] = copy;
            }
        }
        let mut system = c.finish().map_err(|_| StepError::Codec)?;
        for &(word, copy) in &copies {
            system.push_lin(&L::zero(), &L::zero(), &L::word(word).xor_with(&L::word(copy)));
        }
        for (word, value) in [
            (r.en_word, u64::MAX),
            (r.region_id_word, r.region_id),
            (r.status_word, 0),
            (r.fuel_out_word, 0),
            (r.fuel_in_word, r.cost),
        ] {
            system.push_lin(
                &L::zero(),
                &L::zero(),
                &L::word(word).xor_with(&L::from_const(value)),
            );
        }
        if system.num_rows() > MAX_WORDS {
            return Err(TOO_LARGE);
        }
        let ports = RootPorts {
            input: [r.region_id_word, r.arg0_word, r.arg1_word, r.fuel_in_word],
            output,
        };
        Ok(Self {
            program,
            entry,
            plan,
            system,
            ports,
            copies,
        })
    }

    /// Fix a verifier-supplied prefix of the initial Arena in the key.
    /// Leave any remaining cells as existential advice.
    pub fn bind_prefix(mut self, cells: &[[u64; 2]]) -> Result<Self, StepError> {
        self.plan.bind_prefix(&mut self.system, cells)?;
        Ok(self)
    }

    pub fn system(&self) -> &WordSystem {
        &self.system
    }
    pub fn ports(&self) -> RootPorts {
        self.ports
    }
    /// The cycle step of one activation.
    pub fn program(&self) -> Result<Program, StepError> {
        Program::new(self.system.clone(), self.ports.cycle(), &[])
    }

    /// Solve one invocation: every word of [`Self::program`].
    pub fn witness(&self, arg0: u64, arg1: u64, arena: &[u64]) -> Result<Vec<u64>, StepError> {
        let r = &self.program.regions()[self.entry];
        let mut row = r
            .arena_lane([arg0, arg1], arena)
            .map_err(|_| StepError::BadStatement("Arena execution failed"))?;
        row.resize(self.system.word_count, 0);
        self.plan.fill(&mut row, arena)?;
        for &(word, copy) in &self.copies {
            row[copy] = row[word];
        }
        if !self.system.eval_check(&row) {
            return Err(StepError::BadStatement("invalid Arena witness"));
        }
        Ok(row)
    }
}

// Propagate pure XOR constants through straight-line emitted rows. This
// only prunes candidate addresses. Even optimized reads constrain the
// address in the proof. Unknown addresses use the bounded decoder below.
fn constants(sys: &WordSystem) -> Vec<Option<u64>> {
    let mut known = vec![None; sys.word_count];
    for (i, &[a, b, mut value]) in sys.consts.iter().enumerate() {
        if !(a == 0 && sys.row_terms(i, 0).is_empty() || b == 0 && sys.row_terms(i, 1).is_empty()) {
            continue;
        }
        let mut dst = None;
        for t in sys.row_terms(i, 2) {
            let w = t.word_idx as usize;
            if let Some(x) = known[w] {
                value ^= ShiftOp::unpack(t.op).unwrap().apply(x);
            } else if dst.is_none() && t.op == ShiftOp::Id.pack() {
                dst = Some(w);
            } else {
                dst = None;
                break;
            }
        }
        if let Some(w) = dst {
            known[w] = Some(value);
        }
    }
    known
}

struct Source {
    addr: u64,
    present: L,
    pair: [L; 2],
}

enum Advice {
    Allocate {
        length: L,
        en: usize,
        dst: usize,
    },
    Select {
        present: L,
        en: usize,
        addr: usize,
        index: u64,
        dst: usize,
    },
}

pub(super) struct ArenaPlan {
    initial: std::ops::Range<usize>,
    cells: usize,
    advice: Vec<Advice>,
}

impl ArenaPlan {
    pub(super) fn bind_prefix(
        &self,
        system: &mut WordSystem,
        cells: &[[u64; 2]],
    ) -> Result<(), StepError> {
        let indices = self.initial.clone();
        if cells.len() > indices.len() / 2 {
            return Err(StepError::BadStatement("prefix exceeds initial Arena"));
        }
        if system.num_rows() + 2 * cells.len() > HEAP_ROWS {
            return Err(TOO_LARGE);
        }
        let z = L::zero();
        for (idx, &value) in indices.zip(cells.iter().flatten()) {
            system.push_lin(&z, &z, &L::word(idx).xor_with(&L::from_const(value)));
        }
        Ok(())
    }

    /// The caller has already allocated the region words at `base`.
    pub(super) fn compile(
        composer: &mut WordSystemComposer,
        r: &SemRegion,
        base: usize,
        initial_cells: usize,
    ) -> Result<Self, StepError> {
        Self::pair(composer, r, base, initial_cells, Memory::Auto)
    }

    fn pair(
        composer: &mut WordSystemComposer,
        r: &SemRegion,
        base: usize,
        initial_cells: usize,
        memory: Memory<'_>,
    ) -> Result<Self, StepError> {
        let Some(SemEffect::Alloc {
            en_word,
            ptr_word,
            cells,
        }) = r.effects.last()
        else {
            return Err(BAD_ALLOC);
        };
        if cells.len() != 2 {
            return Err(BAD_ALLOC);
        }
        let mut heap = Self::lower(composer, &[(base, r)], initial_cells, memory)?;
        // The result must be the final enabled, aligned pair allocation.
        heap.rows.push_lin(
            &L::zero(),
            &L::zero(),
            &heap.arm.xor_with(&L::word(base + en_word)),
        );
        heap.rows.push_lin(
            &heap.arm,
            &L::word(base + r.ret0_word).xor_with(&L::word(base + ptr_word)),
            &L::zero(),
        );
        heap.finish(composer)
    }

    /// All the caller's expanded nodes see the same initial pairs.
    pub(super) fn read_only(
        composer: &mut WordSystemComposer,
        nodes: &[(usize, &SemRegion)],
        initial_cells: usize,
    ) -> Result<Self, StepError> {
        if nodes.iter().any(|(_, r)| {
            r.effects
                .iter()
                .any(|e| matches!(e, SemEffect::Alloc { .. }))
        }) {
            return Err(StepError::BadStatement("allocation in read-only call tree"));
        }
        Self::lower(composer, nodes, initial_cells, Memory::Decoded)?.finish(composer)
    }

    fn lower(
        composer: &mut WordSystemComposer,
        nodes: &[(usize, &SemRegion)],
        initial_cells: usize,
        memory: Memory<'_>,
    ) -> Result<Heap, StepError> {
        // For a globally single-use initial cell the read oracle itself is
        // the existential pair. Omit the whole copy for such layouts.
        let mut seen = BTreeSet::new();
        let known: Vec<_> = nodes.iter().map(|(_, r)| constants(&r.system)).collect();
        let mut routing = match memory {
            Memory::Projected { image, reads } => {
                if initial_cells.checked_mul(2) != Some(image.len()) {
                    return Err(StepError::BadStatement("wrong image length"));
                }
                Some((image, reads.iter()))
            }
            _ => None,
        };
        let disjoint = matches!(memory, Memory::Auto)
            && nodes.iter().zip(&known).all(|((_, r), k)| {
                r.effects.iter().all(|e| match e {
                    SemEffect::Read(p) => {
                        k[p.addr_word].is_some_and(|a| a < initial_cells as u64 && seen.insert(a))
                    }
                    _ => true,
                })
            });
        let start = composer.word_count();
        let count = if disjoint || routing.is_some() {
            0
        } else {
            initial_cells
        };
        let end = start.saturating_add(count.saturating_mul(2));
        if end > HEAP_WORDS || initial_cells > usize::MAX / 2 {
            return Err(TOO_LARGE);
        }
        composer.alloc_vec(end - start);
        let mut heap = Heap {
            rows: WordSystem::new(end),
            sources: (0..count)
                .map(|i| Source {
                    addr: i as u64,
                    present: L::from_const(u64::MAX),
                    pair: [L::word(start + 2 * i), L::word(start + 2 * i + 1)],
                })
                .collect(),
            lengths: BTreeMap::new(),
            enabled: BTreeSet::new(),
            arm: L::zero(),
            plan: Self {
                initial: start..end,
                cells: initial_cells,
                advice: Vec::new(),
            },
        };
        for (&(base, r), known) in nodes.iter().zip(known) {
            // pair() equates the terminal allocation enable to the arm
            // mask. No second mask or containment check is needed.
            if let Some(SemEffect::Alloc { en_word, .. }) = r.effects.last() {
                heap.enabled.insert(base + en_word);
            }
            heap.arm = L::word(base + r.en_word);
            heap.lengths = BTreeMap::from([(initial_cells, heap.arm.clone())]);
            for effect in &r.effects {
                match effect {
                    SemEffect::Read(p) => {
                        if let Some((image, route)) = &mut routing {
                            let index = route
                                .next()
                                .ok_or(StepError::BadStatement("missing read"))?;
                            heap.project(base, p, image, *index)?;
                        } else {
                            heap.read(composer, base, p, known[p.addr_word], disjoint);
                        }
                    }
                    SemEffect::Alloc {
                        en_word,
                        ptr_word,
                        cells,
                    } => heap.alloc(composer, base, *en_word, *ptr_word, cells)?,
                    // The surrounding compiler handles all other effects.
                    _ => continue,
                }
                if composer.word_count() > HEAP_WORDS || heap.rows.num_rows() > HEAP_ROWS {
                    return Err(TOO_LARGE);
                }
            }
        }
        if routing.is_some_and(|(_, rest)| rest.len() != 0) {
            return Err(StepError::BadStatement("extra reads"));
        }
        Ok(heap)
    }

    /// The active arm's lane has already been evaluated by the region JIT.
    /// Zero advice suffices for a disabled arm.
    pub(super) fn fill(&self, row: &mut [u64], arena: &[u64]) -> Result<(), StepError> {
        if arena.len() != 2 * self.cells {
            return Err(StepError::BadStatement("wrong initial Arena length"));
        }
        if !self.initial.is_empty() {
            row[self.initial.clone()].copy_from_slice(arena);
        }
        for op in &self.advice {
            match op {
                Advice::Allocate { length, en, dst } => row[*dst] = length.eval(row) & row[*en],
                Advice::Select {
                    present,
                    en,
                    addr,
                    index,
                    dst,
                } => {
                    row[*dst] = if row[*addr] == *index {
                        present.eval(row) & row[*en]
                    } else {
                        0
                    }
                }
            }
        }
        Ok(())
    }
}

struct Heap {
    rows: WordSystem,
    sources: Vec<Source>,
    lengths: BTreeMap<usize, L>,
    enabled: BTreeSet<usize>,
    arm: L,
    plan: ArenaPlan,
}

fn mask(rows: &mut WordSystem, w: usize) {
    rows.push_lin(
        &L::zero(),
        &L::zero(),
        &L::word(w).xor_with(&L::shifted(w, ShiftOp::Rotr64(1))),
    );
}

impl Heap {
    fn finish(mut self, composer: &mut WordSystemComposer) -> Result<ArenaPlan, StepError> {
        self.rows.word_count = composer.word_count();
        composer
            .embed(&self.rows, &(0..composer.word_count()).collect::<Vec<_>>())
            .map_err(|_| StepError::Codec)?;
        Ok(self.plan)
    }

    fn enable(&mut self, word: usize) -> L {
        let en = L::word(word);
        if self.enabled.insert(word) {
            mask(&mut self.rows, word);
            self.rows.push_lin(&self.arm, &en, &en);
        }
        en
    }

    // A route is a restriction of the relation. Every enabled access
    // must match the proposed cell, even when two cells have equal values.
    fn project(
        &mut self,
        base: usize,
        p: &ArenaPort,
        image: &[u64],
        index: Option<u64>,
    ) -> Result<(), StepError> {
        let en = self.enable(base + p.en_word);
        let z = L::zero();
        let pair = if let Some(i) = index {
            let j = usize::try_from(i).map_err(|_| StepError::Codec)?;
            if j >= image.len() / 2 {
                return Err(StepError::BadStatement("read outside image"));
            }
            let addr = L::word(base + p.addr_word).xor_with(&L::from_const(i));
            self.rows.push_lin(&en, &addr, &z);
            [image[2 * j], image[2 * j + 1]]
        } else {
            self.rows.push_lin(&z, &z, &en);
            [0; 2]
        };
        for (word, value) in [p.fst_word, p.snd_word].into_iter().zip(pair) {
            self.rows
                .push_lin(&en, &L::from_const(value), &L::word(base + word));
        }
        Ok(())
    }

    fn read(
        &mut self,
        c: &mut WordSystemComposer,
        base: usize,
        p: &ArenaPort,
        fixed: Option<u64>,
        disjoint: bool,
    ) {
        let en_word = base + p.en_word;
        let en = self.enable(en_word);
        let addr = base + p.addr_word;
        let outs = [L::word(base + p.fst_word), L::word(base + p.snd_word)];
        let z = L::zero();
        if disjoint {
            self.rows.push_lin(
                &en,
                &L::word(addr).xor_with(&L::from_const(fixed.unwrap())),
                &z,
            );
            for out in outs {
                self.rows.push_lin(&en, &out, &out);
            }
            return;
        }
        let sources = self
            .sources
            .iter()
            .filter(|s| fixed.is_none_or(|i| i == s.addr));
        if let Some(src) = sources
            .clone()
            .next()
            .filter(|_| sources.clone().nth(1).is_none())
        {
            self.rows.push_lin(&en, &src.present, &en);
            self.rows
                .push_lin(&en, &L::word(addr).xor_with(&L::from_const(src.addr)), &z);
            for (input, out) in src.pair.iter().zip(outs) {
                self.rows.push_lin(&en, input, &out);
            }
            return;
        }
        // A read can select at most one source. Different addresses cannot
        // match, and two producers at one address have disjoint guards by
        // construction. Parity therefore suffices for existence.
        let mut parity = en.clone();
        for src in sources {
            let dst = c.alloc_word();
            self.plan.advice.push(Advice::Select {
                present: src.present.clone(),
                en: en_word,
                addr,
                index: src.addr,
                dst,
            });
            mask(&mut self.rows, dst);
            let pick = L::word(dst);
            if src.present != L::from_const(u64::MAX) {
                self.rows.push_lin(&pick, &src.present, &pick);
            }
            self.rows
                .push_lin(&pick, &L::word(addr).xor_with(&L::from_const(src.addr)), &z);
            for (input, out) in src.pair.iter().zip(&outs) {
                self.rows.push_lin(&pick, &input.xor_with(out), &z);
            }
            parity.terms.push((dst, ShiftOp::Id));
        }
        self.rows.push_lin(&z, &z, &parity);
        for out in outs {
            self.rows.push_lin(&en, &out, &out);
        }
    }

    fn alloc(
        &mut self,
        c: &mut WordSystemComposer,
        base: usize,
        enable: usize,
        ptr: usize,
        cells: &[[usize; 3]],
    ) -> Result<(), StepError> {
        let n = cells.len();
        if !(1..=2).contains(&n) || cells[0][0] != ptr {
            return Err(BAD_ALLOC);
        }
        let en_word = base + enable;
        let en = self.enable(en_word);
        let ptr = L::word(base + ptr);
        self.rows.push_lin(&en, &ptr, &ptr);
        // Split each reachable length into "performed" and "skipped".
        // Only one length is live on an active arm. Converging paths can
        // be merged with XOR without merging their immutable contents.
        let previous = std::mem::take(&mut self.lengths);
        for (len, at_len) in previous {
            let taken = if at_len == self.arm {
                en.clone()
            } else {
                let dst = c.alloc_word();
                self.rows.push_lin(&at_len, &en, &L::word(dst));
                self.plan.advice.push(Advice::Allocate {
                    length: at_len.clone(),
                    en: en_word,
                    dst,
                });
                L::word(dst)
            };
            let start = len.next_multiple_of(n);
            let mut add = |i, guard: &L| {
                let m = self.lengths.entry(i).or_insert_with(L::zero);
                *m = m.xor_with(guard);
            };
            add(len, &at_len.xor_with(&taken));
            add(start + n, &taken);
            if len < start {
                self.sources.push(Source {
                    addr: len as u64,
                    present: taken.clone(),
                    pair: [L::zero(), L::zero()],
                });
            }
            for (i, &[addr, fst, snd]) in cells.iter().enumerate() {
                let index = (start + i) as u64;
                self.rows.push_lin(
                    &taken,
                    &L::word(base + addr).xor_with(&L::from_const(index)),
                    &L::zero(),
                );
                self.sources.push(Source {
                    addr: index,
                    present: taken.clone(),
                    pair: [L::word(base + fst), L::word(base + snd)],
                });
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::sem_vm::SemOutcome;

    const ON: u64 = u64::MAX;
    pub(super) const HOL: &[u8] = include_bytes!("../../../panzk-zkvm/artifacts/zolean/zkhol_semvm.sembook");
    const PAYMENT: &[u8] = include_bytes!("../../../panzk-zkvm/tests/sem_payment/payment.sembook");

    fn compile(r: &SemRegion, cells: usize) -> (ArenaPlan, WordSystem) {
        let mut c = WordSystemComposer::empty();
        let map = c.alloc_vec(r.system.word_count);
        c.embed(&r.system, &map).unwrap();
        let plan = ArenaPlan::compile(&mut c, r, 0, cells).unwrap();
        (plan, c.finish().unwrap())
    }

    #[test]
    fn payment_needs_no_extra_arena_words() {
        let p = SemVmProgram::from_lean_book_bytes(PAYMENT).unwrap();
        let arena = vec![22, 3, 4, 0, 5, 6, 7, 8];
        for r in p.regions() {
            let exec = p
                .execute(r.region_id, 2, r.region_id, r.cost, [0; 4], arena.clone())
                .unwrap();
            assert_eq!(exec.statement.outcome, SemOutcome::Ok);
            let (plan, sys) = compile(r, 4);
            assert_eq!(sys.word_count, r.system.word_count);
            let mut row = r
                .jit
                .eval_1_vec(&exec.region_lane_inputs[r.region_id as usize][0]);
            plan.fill(&mut row, &arena).unwrap();
            assert!(sys.eval_check(&row));
            assert!(plan.fill(&mut row, &arena[..7]).is_err());
            let disabled = r.jit.eval_1_vec(&r.disabled_lane_inputs(0, 0, 0).unwrap());
            assert!(sys.eval_check(&disabled));
        }
    }

    #[test]
    fn hol_env_entry_rejects_a_recomputed_alias_lie() {
        // Low sentinel. Both itemPtr ^ 1 and sortPtrs + 1 read cell 1.
        // Six later reads are disabled. Odd length adds one alignment cell.
        let p = SemVmProgram::from_lean_book_bytes(HOL).unwrap();
        let r = &p.regions()[9];
        assert_eq!(r.name, "hol_env_entry");
        let mut arena = vec![0; 30];
        arena[26] = 2 << 40;
        let exec = p.execute(9, 0, 0, 1, [0; 4], arena.clone()).unwrap();
        assert_eq!(exec.statement.outcome, SemOutcome::Ok);
        assert_eq!(exec.statement.ret0, 16);
        let (plan, sys) = compile(r, 15);
        let mut inputs = exec.region_lane_inputs[9][0].clone();
        let lane = |inputs: &[u64]| {
            let mut row = r.jit.eval_1_vec(inputs);
            row.resize(sys.word_count, 0);
            plan.fill(&mut row, &arena).unwrap();
            row
        };
        let good = lane(&inputs);
        assert!(sys.eval_check(&good));
        let SemEffect::Read(alias) = r.effects[6] else {
            panic!()
        };
        assert_eq!(good[alias.addr_word], 1);
        let i = r
            .jit
            .input_words()
            .iter()
            .position(|&x| x as usize == alias.fst_word)
            .unwrap();
        inputs[i] ^= 1;
        let lie = lane(&inputs);
        // Re-solving the region makes every local gate pass. Only the
        // common heap rules out this answer on the second read.
        assert!(r.system.eval_check(&lie));
        assert!(!sys.eval_check(&lie));
        let mut disabled = r.jit.eval_1_vec(&r.disabled_lane_inputs(0, 0, 0).unwrap());
        disabled.resize(sys.word_count, 0);
        assert!(sys.eval_check(&disabled));
        assert!(ArenaPlan::read_only(&mut WordSystemComposer::empty(), &[(0, r)], 15).is_err());
    }

    pub(super) fn real_entry() -> Vec<u64> {
        // One type variable in a three-entry sentinel-bracketed environment.
        // nodeCertArr[0] in cell 4 points to cells 6 and 7.
        let mut arena = vec![0; 30];
        arena[0] = 1;
        arena[1] = 1 << 62;
        arena[4] = 4;
        arena[6] = 1;
        arena[9] = 6;
        arena[25] = 1;
        arena[26] = 3 << 40;
        arena[27] = 1;
        arena[29] = 2;
        arena
    }

    fn fixed_entry(p: &SemVmProgram) -> ArenaRelation<'_> {
        let entire = real_entry()
            .chunks_exact(2)
            .map(|c| [c[0], c[1]])
            .collect::<Vec<_>>();
        ArenaRelation::compile(p, 9, 15)
            .unwrap()
            .bind_prefix(&entire)
            .unwrap()
    }

    /// One activation proved as a cycle (leaf, one Step) and decided by a
    /// separately compiled registration. Gate pending on hbox: `cargo test
    /// --locked -j4 -p panzk-zkvm --lib -- word_ivc::arena::tests::hol_env_entry_receipt
    /// --nocapture` with `DSIG_THREADS=4 RAYON_NUM_THREADS=4`.
    #[test]
    fn hol_env_entry_receipt() {
        let p = SemVmProgram::from_lean_book_bytes(HOL).unwrap();
        let entry = fixed_entry(&p);
        let row = entry.witness(0, 0, &real_entry()).unwrap();
        let input = [9, 0, 0, 1];
        let expected = [1 << 62, 0, 0, 0];
        let receipt = prove_once(entry.program().unwrap(), input, &row, [92; 32]).unwrap();
        eprintln!("HOL environment entry receipt {} bytes", receipt.len());
        let verifier = || fixed_entry(&p).program().unwrap();
        assert_eq!(verify_once(verifier(), input, &receipt).unwrap(), expected);
        let mut other = input;
        other[3] += 1;
        assert!(verify_once(verifier(), other, &receipt).is_err());
        let existential = ArenaRelation::compile(&p, 9, 15).unwrap().program().unwrap();
        assert!(verify_once(existential, input, &receipt).is_err());
    }

    #[test]
    fn hol_env_entry_returns_its_actual_record() {
        let p = SemVmProgram::from_lean_book_bytes(HOL).unwrap();
        let relation = ArenaRelation::compile(&p, 9, 15).unwrap();
        let arena = real_entry();
        let mut row = relation.witness(0, 0, &arena).unwrap();
        let t = relation.program().unwrap();
        let input = [9, 0, 0, 1];
        t.check(&input, &row).unwrap();
        assert_eq!(t.state_of(&row), [1 << 62, 0, 0, 0]);
        row[relation.ports().output[0]] ^= 1;
        assert!(t.check(&input, &row).is_err());
        let fixed = fixed_entry(&p);
        let fixed_key = fixed.program().unwrap();
        assert!(fixed.system().num_rows() > relation.system().num_rows());
        row[relation.ports().output[0]] ^= 1;
        fixed_key.check(&input, &row).unwrap();
        assert_eq!(fixed_key.state_of(&row), [1 << 62, 0, 0, 0]);
        let pinned = relation.bind_prefix(&[[1, 1 << 62]]).unwrap();
        let mut changed = arena.clone();
        changed[1] = 0;
        changed[0] = 0;
        // This is a valid low sentinel for the original existential key.
        let other = ArenaRelation::compile(&p, 9, 15)
            .unwrap()
            .witness(0, 0, &changed)
            .unwrap();
        assert!(!pinned.system().eval_check(&other));
        assert!(pinned.witness(0, 0, &arena).is_ok());
        assert!(pinned.bind_prefix(&[[0, 0]; 16]).is_err());
        assert!(ArenaRelation::compile(&p, 0, 15).is_err()); // Calls.
        let payment = SemVmProgram::from_lean_book_bytes(PAYMENT).unwrap();
        assert!(ArenaRelation::compile(&payment, 0, 4).is_err()); // Hashes.
    }

    #[test]
    fn nonsequential_constant_addresses_share_one_pair() {
        let mut r = SemVmProgram::from_lean_book_bytes(PAYMENT)
            .unwrap()
            .regions()[0]
            .clone();
        // A memory-only fixture with addresses 3, 0, 3 and an aligned return.
        r.system = WordSystem::new(13);
        r.en_word = 0;
        r.ret0_word = 11;
        r.effects.clear();
        for (i, address) in [3, 0, 3].into_iter().enumerate() {
            r.system.push_lin(
                &L::zero(),
                &L::zero(),
                &L::word(2 + i).xor_with(&L::from_const(address)),
            );
            r.effects.push(SemEffect::Read(ArenaPort {
                en_word: 1,
                addr_word: 2 + i,
                fst_word: 5 + 2 * i,
                snd_word: 6 + 2 * i,
            }));
        }
        r.effects.push(SemEffect::Alloc {
            en_word: 0,
            ptr_word: 11,
            cells: vec![[11, 5, 6], [12, 7, 8]],
        });
        let (plan, sys) = compile(&r, 4);
        assert!(plan.advice.is_empty());
        let mut row = vec![ON, ON, 3, 0, 3, 16, 17, 10, 11, 16, 17, 4, 5];
        row.resize(sys.word_count, 0);
        plan.fill(&mut row, &[10, 11, 12, 13, 14, 15, 16, 17])
            .unwrap();
        assert!(sys.eval_check(&row));
        row[9] ^= 1;
        assert!(!sys.eval_check(&row));
        // Replacing the shared cell to satisfy the second read breaks the first.
        row[plan.initial.start + 6] ^= 1;
        assert!(!sys.eval_check(&row));
    }

    #[test]
    fn conditional_allocations_padding_and_read_order() {
        // Isolate the memory equations. No region row or JIT can mask
        // an error here. The first allocation may supply address 1, or
        // that address may be inserted as zero padding by the second.
        let mut r = SemVmProgram::from_lean_book_bytes(PAYMENT)
            .unwrap()
            .regions()[0]
            .clone();
        r.system = WordSystem::new(24);
        r.en_word = 0;
        r.ret0_word = 23;
        r.effects = vec![
            SemEffect::Alloc {
                en_word: 1,
                ptr_word: 2,
                cells: vec![[2, 3, 4]],
            },
            SemEffect::Alloc {
                en_word: 5,
                ptr_word: 6,
                cells: vec![[6, 7, 8], [9, 10, 11]],
            },
            SemEffect::Read(ArenaPort {
                en_word: 12,
                addr_word: 13,
                fst_word: 14,
                snd_word: 15,
            }),
            SemEffect::Alloc {
                en_word: 16,
                ptr_word: 17,
                cells: vec![[17, 18, 19], [20, 21, 22]],
            },
        ];
        let (plan, sys) = compile(&r, 1);
        let accepts = |w: [u64; 24]| {
            let mut row = w.to_vec();
            row.resize(sys.word_count, 0);
            plan.fill(&mut row, &[42, 43]).unwrap();
            sys.eval_check(&row)
        };
        for first in [false, true] {
            for second in [false, true] {
                let ret = if second { 4 } else { 2 };
                let mut w = [
                    ON,
                    0,
                    0,
                    3,
                    4,
                    0,
                    0,
                    7,
                    8,
                    0,
                    10,
                    11,
                    ON,
                    0,
                    42,
                    43,
                    ON,
                    ret,
                    0,
                    0,
                    ret + 1,
                    0,
                    0,
                    ret,
                ];
                if first {
                    w[1] = ON;
                    w[2] = 1;
                }
                if second {
                    w[5] = ON;
                    w[6] = 2;
                    w[9] = 3;
                }
                assert!(accepts(w));
                for i in [2, 6, 14, 15, 17, 20, 23] {
                    let mut forged = w;
                    forged[i] ^= 1;
                    assert!(!accepts(forged), "word {i}");
                }
                w[13..16].copy_from_slice(&[ret, 0, 0]);
                assert!(!accepts(w)); // Future allocation.
                w[13..16].copy_from_slice(&[3, 10, 11]);
                assert_eq!(accepts(w), second);
                w[13..16].copy_from_slice(&[1, 3, 4]);
                assert_eq!(accepts(w), first);
                w[13..16].copy_from_slice(&[1, 0, 0]);
                assert_eq!(accepts(w), !first && second);
                w[13] = u64::MAX;
                assert!(!accepts(w));
                w[12] = 0;
                assert!(accepts(w));
                w[15] = 1;
                assert!(!accepts(w));
                w[12] = 1;
                assert!(!accepts(w));
            }
        }
    }
}
