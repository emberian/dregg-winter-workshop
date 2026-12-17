//! A fold program with its hash compressions as one uniform block (`solana-fold-blocks`:
//! `FoldStep.stepBlocked`, `FoldJoin.joinBlocked`), and a solver for it from a vector.
//!
//! A vector (`solana_vector::placed`) names words of the program written out
//! (`FoldStep.stepCircuit`, `FoldJoin.joinCircuit`). The word map `.from` gives, for each word
//! `k` of the blocked circuit, the written-out word it takes (`u32::MAX` for a word nothing reads,
//! whose value is 0): the witness of `stepBlocked_complete` and `joinBlocked_complete`. Its inverse
//! places the vector's words in the blocked layout. The unread slot words are inputs of value 0,
//! so every word the rows do not determine is given; the solver then fills the rest from the
//! blocked circuit's own rows, expanded into flat rows.

use dsig_slab::slab_circuit::LoadedSlabCircuit;
use dsig_slab::word_ops::WordSystem;
use panzk_zkvm::simd_jit::CompiledWordWitness;

pub struct Blocked {
    pub system: WordSystem,
    /// The circuit's public words: the input states, then the output state.
    pub io: Vec<usize>,
    /// Written-out word `i` is blocked word `place[i]`.
    place: Vec<usize>,
    /// The blocked words nothing reads.
    unread: Vec<usize>,
    compiled: Option<(Vec<usize>, CompiledWordWitness)>,
}

impl Blocked {
    pub fn new(slbc: &[u8], from: &[u8]) -> Self {
        let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).unwrap();
        let system = circuit.word_system().unrolled();
        let io = circuit.pub_io_words().to_vec();
        assert_eq!(from.len(), 4 * system.word_count, "one map entry per blocked word");
        let (mut place, mut unread) = (Vec::new(), Vec::new());
        for (k, c) in from.chunks_exact(4).enumerate() {
            match u32::from_le_bytes(c.try_into().unwrap()) {
                u32::MAX => unread.push(k),
                i => {
                    let i = i as usize;
                    if place.len() <= i {
                        place.resize(i + 1, usize::MAX);
                    }
                    assert_eq!(place[i], usize::MAX, "written-out word {i} placed twice");
                    place[i] = k;
                }
            }
        }
        Self { system, io, place, unread, compiled: None }
    }

    /// Every word of the blocked circuit from the values of written-out words `index`, every row
    /// checked.
    pub fn solve(&mut self, index: &[usize], values: &[u64]) -> Vec<u64> {
        let known: Vec<usize> = self
            .unread
            .iter()
            .copied()
            .chain(index.iter().map(|&i| {
                let k = self.place.get(i).copied().unwrap_or(usize::MAX);
                assert_ne!(k, usize::MAX, "written-out word {i} has no blocked word");
                k
            }))
            .collect();
        if self.compiled.as_ref().is_none_or(|(k, _)| *k != known) {
            let solver = CompiledWordWitness::compile(&self.system, &known).unwrap();
            self.compiled = Some((known.clone(), solver));
        }
        let (_, solver) = self.compiled.as_ref().unwrap();
        let inputs: Vec<u64> = std::iter::repeat_n(0, self.unread.len()).chain(values.iter().copied()).collect();
        let mut witness = solver.eval_1_vec(&inputs);
        witness.truncate(self.system.word_count);
        for (&k, &v) in known.iter().zip(&inputs) {
            assert_eq!(witness[k], v, "input word {k}");
        }
        assert!(self.system.eval_check(&witness), "a row does not hold");
        witness
    }
}
