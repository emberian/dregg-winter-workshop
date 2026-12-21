//! A fold program with its hash compressions as one uniform block (`solana-fold-blocks`:
//! `FoldStep.stepBlocked`, `FoldJoin.joinBlocked`), and a solver for it from a vector.
//!
//! A vector (`solana_vector::placed`) names words of the program written out
//! (`FoldStep.stepCircuit`, `FoldJoin.joinCircuit`). The word map `.from` gives, for each word
//! `k` of the blocked circuit, the written-out word it takes (`u32::MAX` for a word nothing reads,
//! whose value is 0): the witness of `stepBlocked_complete` and `joinBlocked_complete`. The map is
//! not one-to-one. In Step, `Dsig.Compiler.SlabCall.gather` gives each compression port words of
//! its own, each tied by a row `port = caller` to the caller word it reads (`portSrc`), so a
//! written-out word a compression reads is taken by its own blocked word and every port tied to
//! it. In Join, `FoldJoin.unplace` is total: the words between `shaBase` and the first slot, and
//! the 88 padding words after each 936-word region in its 1024-word slot, take written-out words
//! too, though no row reads them.
//!
//! So a vector's word is placed at the lowest blocked word that takes it and that a row or a
//! public word reads: in Step its own (the words outside the compressions are packed first, the
//! slots after them), whose tie rows give the ports; in Join `place` of it. A written-out word
//! that nothing reads in either layout (a vector names every word no row determines, unused ones
//! included) is placed at the lowest blocked word that takes it. Every other blocked word that
//! nothing reads is an input of value 0, which satisfies every row as well as the value `.from`
//! gives it. Every word the rows do not determine is then given, and the solver fills the rest
//! from the blocked circuit's own rows, expanded into flat rows.
//!
//! The vectors of one program name the same words, so the words a solver takes as known and the
//! solver compiled for them are made once ([`Plan`]) and every application after the first only
//! runs it. `solve` takes `&self`: the applications of independent lines of a fold are solved on
//! different threads. It does not evaluate the rows on its result: the registered program does
//! (`Program::check`, which every caller runs on the witness, the provers inside
//! `Cycle::advance` and `Cycle::join`).

use dsig_slab::slab_circuit::LoadedSlabCircuit;
use dsig_slab::word_ops::WordSystem;
use panzk_zkvm::simd_jit::CompiledWordWitness;
use std::sync::{Arc, Mutex};

/// The solver for the vectors that name the written-out words `index`.
struct Plan {
    index: Vec<usize>,
    /// The blocked words given as inputs: the free words no vector word is placed at, which are
    /// 0, then the placed word of each entry of `index`.
    known: Vec<usize>,
    /// How many of `known` are the zero words.
    zeros: usize,
    solver: CompiledWordWitness,
}

pub struct Blocked {
    pub system: WordSystem,
    /// The circuit's public words: the input states, then the output state.
    pub io: Vec<usize>,
    /// Written-out word `i` is placed at blocked word `place[i]`.
    place: Vec<usize>,
    /// The blocked words that are 0 unless a vector's word is placed there: those taking no
    /// written-out word, and those no row and no public word reads.
    free: Vec<usize>,
    plan: Mutex<Option<Arc<Plan>>>,
}

impl Blocked {
    pub fn new(slbc: &[u8], from: &[u8]) -> Self {
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).unwrap();
        let system = circuit.word_system().unrolled();
        let io = circuit.pub_io_words().to_vec();
        assert_eq!(from.len(), 4 * system.word_count, "one map entry per blocked word");
        let mut read = vec![false; system.word_count];
        for t in &system.terms {
            read[t.word_idx as usize] = true;
        }
        for &i in &io {
            read[i] = true;
        }
        let src: Vec<u32> = from.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
        let mut place = Vec::new();
        for (k, &i) in src.iter().enumerate() {
            if i == u32::MAX {
                continue;
            }
            let i = i as usize;
            if place.len() <= i {
                place.resize(i + 1, usize::MAX);
            }
            let p = place[i];
            if p == usize::MAX || (!read[p] && read[k]) {
                place[i] = k;
            }
        }
        let free = (0..system.word_count).filter(|&k| src[k] == u32::MAX || !read[k]).collect();
        Self { system, io, place, free, plan: Mutex::new(None) }
    }

    /// The plan for vectors naming `index`: the one in hand if it is for these words, else a new
    /// one, which replaces it.
    fn plan(&self, index: &[usize]) -> Arc<Plan> {
        let mut held = self.plan.lock().unwrap();
        if let Some(plan) = held.as_ref().filter(|p| p.index == index) {
            return plan.clone();
        }
        let placed: Vec<usize> = index
            .iter()
            .map(|&i| {
                let k = self.place.get(i).copied().unwrap_or(usize::MAX);
                assert_ne!(k, usize::MAX, "written-out word {i} has no blocked word");
                k
            })
            .collect();
        let mut named = vec![false; self.system.word_count];
        for &k in &placed {
            named[k] = true;
        }
        let mut known: Vec<usize> = self.free.iter().copied().filter(|&k| !named[k]).collect();
        let zeros = known.len();
        known.extend(placed);
        let solver = CompiledWordWitness::compile(&self.system, &known).unwrap();
        let plan = Arc::new(Plan { index: index.to_vec(), known, zeros, solver });
        *held = Some(plan.clone());
        plan
    }

    /// Every word of the blocked circuit from the values of written-out words `index`.
    pub fn solve(&self, index: &[usize], values: &[u64]) -> Vec<u64> {
        assert_eq!(index.len(), values.len(), "one value per named word");
        let plan = self.plan(index);
        let mut inputs = vec![0; plan.zeros + values.len()];
        inputs[plan.zeros..].copy_from_slice(values);
        let mut witness = plan.solver.eval_1_vec(&inputs);
        witness.truncate(self.system.word_count);
        for (&k, &v) in plan.known.iter().zip(&inputs) {
            assert_eq!(witness[k], v, "input word {k}");
        }
        witness
    }
}
