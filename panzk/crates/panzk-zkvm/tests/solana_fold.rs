//! Captured Solana banks folded by the fold's fixed Step and Join programs.
//!
//! The programs are `PanZk.Solana.FoldStep.stepCircuit` (`descriptors/solana_fold_step.wprg`)
//! and `PanZk.Solana.FoldJoin.joinCircuit` (`descriptors/solana_fold_join.wprg`).
//! `FoldStep.stepCircuit_acts` says every Step application performs a sequence of `Fold.Act`s
//! (open a change, absorb a chunk, merge, finish an image, close, begin a chain of banks) and
//! `FoldJoin.joinCircuit_jact` that every Join application performs a `Fold.JAct` (concatenate two
//! runs of changes, close a bank on a chain, chain two chains), on the registers `Fold.dec` reads.
//!
//! A script (`SolanaLift.Consensus.Fold`, written by `solana-consensus-emit`) lists the
//! applications of a fold: for each, its kind, the applications whose output states it starts
//! from (the registered start state of zero words for a line's first Step), and a vector of the
//! words no row determines. The tests solve every other word from the rows, check every row, and
//! carry each output state to the application that consumes it. The script ends with the root
//! state's registers as the bank says they are; an accumulator word is compared on its low 16
//! bits, the coordinate `Fold.dec` reads.
//!
//! * `light_fold_of_two_captured_changes` (committed script): the smallest change of the bank
//!   `fill.json` of a private Agave 4.5.0 chain and its smallest change with an image of more than
//!   two chunks, each a line of Steps, joined by one Join into a run of two changes whose number,
//!   addresses and lattice contribution are the bank's.
//! * `captured_bank_folds_into_one_receipt` (ignored, reads `solana_fold_1.script`, written by
//!   `solana-consensus-emit DIR CHANGES_JSON fold rollback.json`): the capture's smallest bank,
//!   `rollback.json` (479 Step and 8 Join applications), folded through `Cycle::register_tree`
//!   into one receipt that a fresh receiver accepts as a chain of one bank from its parent bank
//!   hash to the bank hash Agave froze.
//! * `captured_banks_fold_into_one_receipt` (ignored, reads `solana_fold_2.script`, written by
//!   `... fold rollback.json fill.json`): the same for `rollback.json` and the bank after it,
//!   `fill.json`, a chain of two banks (963 Step and 20 Join applications).
//!
//! Both read the script from the first directory of `$SOLANA_FOLD_DIR` (`:`-separated) that holds
//! it.
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test solana_fold light -- --nocapture
//! SOLANA_FOLD_DIR=... cargo test --locked -p panzk-zkvm --test solana_fold captured_bank_ -- --ignored --nocapture
//! ```
use dsig_sheetpan::transition::join::prefix::{Count, Cycle, Program, Start};
use dsig_slab::word_ops::WordCircuitBundle;
use panzk_zkvm::simd_jit::CompiledWordWitness;
use std::time::{Duration, Instant};

mod solana_vector;
use solana_vector::placed;

const STEP_WPRG: &[u8] = include_bytes!("../descriptors/solana_fold_step.wprg");
const JOIN_WPRG: &[u8] = include_bytes!("../descriptors/solana_fold_join.wprg");
const LIGHT: &[u8] = include_bytes!("../descriptors/solana_fold_light.script");
/// `Fold.stateWords`.
const STATE: usize = 1294;
/// `Fold.accAt`: the 1024 accumulator words.
const ACC_AT: usize = 270;
/// `"SOLFOLD1"`.
const MAGIC: u64 = u64::from_le_bytes(*b"SOLFOLD1");
/// The input index of the registered start state.
const LEAF: u64 = u64::MAX;

/// One application of a script.
struct Record<'a> {
    join: bool,
    left: u64,
    right: u64,
    vector: &'a [u8],
}

/// The records of a script and the root's expected state words.
fn script(bytes: &[u8]) -> (Vec<Record<'_>>, &[u8]) {
    let word = |at: usize| u64::from_le_bytes(bytes[at..at + 8].try_into().unwrap());
    assert_eq!(word(0), MAGIC, "not a fold script");
    assert_eq!(word(8) as usize, STATE);
    let (mut records, mut at) = (Vec::new(), 16);
    loop {
        let (kind, left, right, len) = (
            word(at),
            word(at + 8),
            word(at + 16),
            word(at + 24) as usize,
        );
        let vector = &bytes[at + 32..at + 32 + len];
        at += 32 + len;
        match kind {
            0 => {
                assert_eq!(at, bytes.len(), "bytes after the expected state");
                return (records, vector);
            }
            1 | 2 => records.push(Record {
                join: kind == 2,
                left,
                right,
                vector,
            }),
            _ => panic!("record kind {kind}"),
        }
    }
}

/// A program, and its solver for the words every vector of the script places.
struct Solver {
    bundle: WordCircuitBundle,
    /// The declared input words: one state for a Step, two for a Join.
    inputs: usize,
    compiled: Option<(Vec<usize>, CompiledWordWitness)>,
}

impl Solver {
    fn new(wprg: &[u8], states: usize) -> Self {
        let bundle = WordCircuitBundle::from_lean_wprg_bytes(wprg).unwrap();
        assert_eq!(bundle.input_words, states * STATE);
        assert_eq!(bundle.output_offset, states * STATE);
        assert_eq!(bundle.output_words, STATE);
        assert!(bundle.mul_rows.is_empty());
        Self {
            bundle,
            inputs: states * STATE,
            compiled: None,
        }
    }

    /// Every word of an application from its input states and its vector, every row checked.
    fn solve(&mut self, states: &[&[u64]], vector: &[u8]) -> Vec<u64> {
        let (placed_words, placed_values, trailer) = placed(vector);
        assert!(trailer.is_empty());
        let index: Vec<usize> = (0..self.inputs).chain(placed_words).collect();
        if self
            .compiled
            .as_ref()
            .is_none_or(|(known, _)| *known != index)
        {
            let solver = CompiledWordWitness::compile(&self.bundle.and_system, &index).unwrap();
            self.compiled = Some((index, solver));
        }
        let (_, solver) = self.compiled.as_ref().unwrap();
        let values: Vec<u64> = states
            .iter()
            .flat_map(|s| s.iter().copied())
            .chain(placed_values)
            .collect();
        let mut witness = solver.eval_1_vec(&values);
        witness.truncate(self.bundle.and_system.word_count);
        assert!(
            self.bundle.and_system.eval_check(&witness),
            "a row does not hold"
        );
        witness
    }

    fn output(&self, witness: &[u64]) -> Vec<u64> {
        witness[self.inputs..self.inputs + STATE].to_vec()
    }
}

/// The root's state against the words the bank fixes.
fn compare(state: &[u64], expected: &[u8]) {
    let (index, values, trailer) = placed(expected);
    assert!(trailer.is_empty());
    for (i, v) in index.into_iter().zip(values) {
        let mask = if (ACC_AT..ACC_AT + 1024).contains(&i) {
            0xffff
        } else {
            u64::MAX
        };
        assert_eq!(state[i] & mask, v, "state word {i}");
    }
}

#[test]
fn light_fold_of_two_captured_changes() {
    let (records, expected) = script(LIGHT);
    let mut step = Solver::new(STEP_WPRG, 1);
    let mut join = Solver::new(JOIN_WPRG, 2);
    let step_program = Program::from_lean_wprg(STEP_WPRG).unwrap();
    let join_program = Program::join_from_lean_wprg(JOIN_WPRG).unwrap();
    let start = vec![0u64; STATE];
    let mut outputs: Vec<Option<Vec<u64>>> = Vec::with_capacity(records.len());
    let take = |outputs: &mut Vec<Option<Vec<u64>>>, i: u64| {
        if i == LEAF {
            start.clone()
        } else {
            outputs[i as usize]
                .take()
                .expect("an output consumed twice")
        }
    };
    let (mut steps, mut joins) = (0, 0);
    for r in &records {
        let out = if r.join {
            let (l, rt) = (take(&mut outputs, r.left), take(&mut outputs, r.right));
            let witness = join.solve(&[&l, &rt], r.vector);
            let old: Vec<u64> = l.iter().chain(&rt).copied().collect();
            join_program.check(&old, &witness).unwrap();
            joins += 1;
            join.output(&witness)
        } else {
            assert_eq!(r.right, 0);
            let input = take(&mut outputs, r.left);
            let witness = step.solve(&[&input], r.vector);
            step_program.check(&input, &witness).unwrap();
            steps += 1;
            step.output(&witness)
        };
        outputs.push(Some(out));
    }
    let root = outputs.pop().unwrap().unwrap();
    assert!(
        outputs.iter().all(Option::is_none),
        "an application's output is not consumed"
    );
    compare(&root, expected);
    println!(
        "light fold: {steps} Step and {joins} Join applications, every row holds; the run is the bank's"
    );
}

/// A node of the fold: its count, receipt and state.
struct Node {
    count: Count,
    receipt: Vec<u8>,
    state: Vec<u64>,
}

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

/// The script `name` from the first directory of `$SOLANA_FOLD_DIR` (`:`-separated, so one
/// registration names each build box's lane directory) that holds it.
fn script_file(name: &str) -> Vec<u8> {
    let dirs = std::env::var("SOLANA_FOLD_DIR")
        .expect("SOLANA_FOLD_DIR names the directories that may hold the fold scripts");
    let path = dirs
        .split(':')
        .map(|d| std::path::Path::new(d).join(name))
        .find(|p| p.is_file())
        .unwrap_or_else(|| panic!("no directory of SOLANA_FOLD_DIR={dirs} holds {name}"));
    std::fs::read(path).unwrap()
}

#[test]
#[ignore = "proves the 487 applications of one bank's fold; reads solana_fold_1.script from $SOLANA_FOLD_DIR"]
fn captured_bank_folds_into_one_receipt() {
    fold_into_one_receipt(&script_file("solana_fold_1.script"));
}

#[test]
#[ignore = "proves the 983 applications of the two-bank fold; reads solana_fold_2.script from $SOLANA_FOLD_DIR"]
fn captured_banks_fold_into_one_receipt() {
    fold_into_one_receipt(&script_file("solana_fold_2.script"));
}

/// Prove every application of a script, then have a fresh receiver accept the root.
fn fold_into_one_receipt(bytes: &[u8]) {
    let (records, expected) = script(bytes);
    let mut step = Solver::new(STEP_WPRG, 1);
    let mut join = Solver::new(JOIN_WPRG, 2);
    let register = || {
        Cycle::register_tree(
            Program::from_lean_wprg(STEP_WPRG).unwrap(),
            Program::join_from_lean_wprg(JOIN_WPRG).unwrap(),
            Start::Constant(vec![0; STATE]),
        )
        .unwrap()
    };
    let started = Instant::now();
    let tree = register();
    eprintln!("registered in {:?}", started.elapsed());
    let leaf = Node {
        count: count(0),
        receipt: tree.leaf([0; 32]).unwrap(),
        state: vec![0; STATE],
    };
    let mut nodes: Vec<Option<Node>> = Vec::with_capacity(records.len());
    let take = |nodes: &mut Vec<Option<Node>>, i: u64| -> Node {
        if i == LEAF {
            Node {
                count: leaf.count,
                receipt: leaf.receipt.clone(),
                state: leaf.state.clone(),
            }
        } else {
            nodes[i as usize].take().expect("an output consumed twice")
        }
    };
    let (mut step_time, mut join_time, mut steps, mut joins) =
        (Duration::ZERO, Duration::ZERO, 0u32, 0u32);
    for (i, r) in records.iter().enumerate() {
        let seed = {
            let mut s = [0u8; 32];
            s[..8].copy_from_slice(&(i as u64 + 1).to_le_bytes());
            s
        };
        let node = if r.join {
            let (l, rt) = (take(&mut nodes, r.left), take(&mut nodes, r.right));
            let witness = join.solve(&[&l.state, &rt.state], r.vector);
            let t = Instant::now();
            let receipt = tree
                .join(
                    (l.count, &l.receipt),
                    (rt.count, &rt.receipt),
                    &witness,
                    seed,
                )
                .unwrap();
            join_time += t.elapsed();
            joins += 1;
            Node {
                count: count(l.count[0] + rt.count[0] + 1),
                receipt,
                state: join.output(&witness),
            }
        } else {
            let input = take(&mut nodes, r.left);
            let witness = step.solve(&[&input.state], r.vector);
            let t = Instant::now();
            let receipt = tree
                .advance(input.count, &input.receipt, &witness, seed)
                .unwrap();
            step_time += t.elapsed();
            steps += 1;
            Node {
                count: count(input.count[0] + 1),
                receipt,
                state: step.output(&witness),
            }
        };
        nodes.push(Some(node));
    }
    let root = nodes.pop().unwrap().unwrap();
    assert!(
        nodes.iter().all(Option::is_none),
        "an application's output is not consumed"
    );
    compare(&root.state, expected);
    let digests = (tree.key_digests(), tree.join_key_digest());
    drop(tree);

    let receiver = register();
    assert_eq!(
        (receiver.key_digests(), receiver.join_key_digest()),
        digests
    );
    let t = Instant::now();
    let accepted = receiver.verify(root.count, &root.receipt).unwrap();
    eprintln!("root verified in {:?}", t.elapsed());
    assert_eq!(accepted.state, root.state);
    compare(&accepted.state, expected);
    println!(
        "{} applications ({steps} Step, {joins} Join): {:?} per Step, {:?} per Join; receipt {} bytes; total {:?}",
        records.len(),
        step_time / steps.max(1),
        join_time / joins.max(1),
        root.receipt.len(),
        started.elapsed()
    );
}
