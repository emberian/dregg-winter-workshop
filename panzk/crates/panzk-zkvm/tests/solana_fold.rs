//! Captured Solana banks folded by the fold's fixed Step and Join programs.
//!
//! The programs are `PanZk.Solana.FoldStep.stepCircuit` and `PanZk.Solana.FoldJoin.joinCircuit`
//! with their hash compressions as one uniform block each (`FoldStep.stepBlocked`,
//! `FoldJoin.joinBlocked`; `descriptors/solana_fold_{step,join}.slbc` and their word maps `.from`,
//! written by `solana-fold-blocks`), registered by `Program::from_lean_slbc` and
//! `join_from_lean_slbc` (`FoldBlocksCycle` states what a key registering them performs). A script
//! names words of the programs written out; `solana_blocked` places them in the blocked layout.
//! `FoldStep.stepCircuit_acts` says every Step application performs a sequence of `Fold.Act`s
//! (open a change, absorb a chunk, merge, finish an image, close, begin a chain of banks) and
//! `FoldJoin.joinCircuit_jact` that every Join application performs a `Fold.JAct` (concatenate two
//! runs of changes, close a bank on a chain, chain two chains), on the registers `Fold.dec` reads.
//!
//! A Step node of the recursion applies the Step program [`COPIES`] times (`Program::repeated`), a
//! Join node the Join program once. `FoldBlocksCycle.stepBlocked_node_acts` says a Step node of any
//! number of copies takes its child's state to its own by a sequence of `Fold.Act`s. A sequence may
//! be empty, and a Step in which no part acts (`solana_fold_step_idle.vec`) returns the registers
//! it was given, so the last node of a line of Steps is filled with idle ones.
//!
//! A script (`SolanaLift.Consensus.Fold`, written by `solana-consensus-emit`) lists the
//! applications of a fold: for each, its kind, the applications whose output states it starts
//! from (the registered start state of zero words for a line's first Step), and a vector of the
//! words no row determines. The tests solve every other word from the rows, check every row
//! (`Program::check`, which the provers run on each witness before they spend a proof), and
//! carry each output state to the application that consumes it. The script ends with the root
//! state's registers as the bank says they are; an accumulator word is compared on its low 16
//! bits, the coordinate `Fold.dec` reads.
//!
//! * `light_fold_of_two_captured_changes`: the smallest change of the bank
//!   `fill.json` of a private Agave 4.5.0 chain and its smallest change with an image of more than
//!   two chunks, each a line of Steps, joined by one Join into a run of two changes whose number,
//!   addresses and lattice contribution are the bank's. Every node is checked as the prover checks
//!   it, and an idle Step is checked from every state a Step leaves.
//! * `light_fold_into_one_receipt` (ignored): the same script (12 Step and 1 Join applications)
//!   folded through `Cycle::register_tree` into one receipt that a fresh receiver accepts. The
//!   small run to time a change to the fold's prover with.
//! * `light_line_priced_with_several_steps_to_a_node` (ignored): the measurement [`COPIES`] rests
//!   on.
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
//! The proving tests prove a script's lines side by side ([`fold_into_one_receipt`]): the lines of
//! Steps from the start are tasks of the worker pool, then the lines that start at a Join of two
//! proved ends.
//!
//! ```sh
//! cargo test --locked -p panzk-zkvm --test solana_fold light_fold_of -- --nocapture
//! cargo test --locked --profile measure -p panzk-zkvm --test solana_fold light_fold_into -- --ignored --nocapture
//! SOLANA_FOLD_DIR=... cargo test --locked -p panzk-zkvm --test solana_fold captured_bank_ -- --ignored --nocapture
//! ```
use dsig_field::par;
use dsig_sheetpan::transition::prefix::{Count, Cycle, Program, Start};
use std::time::{Duration, Instant};

// The provers' tables on huge pages (`dsig_field::huge_alloc`): a node of the fold touches about
// 2 GiB of fresh tables.
dsig_field::huge_pages_allocator!();

mod solana_blocked;
mod solana_vector;
use solana_blocked::Blocked;
use solana_vector::placed;

const STEP_SLBC: &[u8] = include_bytes!("../descriptors/solana_fold_step.slbc");
const JOIN_SLBC: &[u8] = include_bytes!("../descriptors/solana_fold_join.slbc");
const STEP_FROM: &[u8] = include_bytes!("../descriptors/solana_fold_step.from");
const JOIN_FROM: &[u8] = include_bytes!("../descriptors/solana_fold_join.from");
const LIGHT: &[u8] = include_bytes!("../descriptors/solana_fold_light.script");
/// The vector of a Step in which no part acts (`SolanaLift.Consensus.emitFoldIdle`).
const STEP_IDLE: &[u8] = include_bytes!("../descriptors/solana_fold_step_idle.vec");
/// Step applications to a node, a parameter of the fold's registration. A node's table is mostly
/// its child's verifier, which it holds once however many applications it makes: at 1, 2, 4 and 8 to
/// a node `light_line_priced_with_several_steps_to_a_node` took 1,099, 576, 290 and 152 ms an
/// application (Zen 5, 8 threads). 8 is the most `Program::repeated` takes of this program: 2^19
/// words, 2^16 to an application.
const COPIES: usize = 8;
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

/// The lines of a script, in the order they start, and the line each application is on. A line
/// starts at a Step from the registered start or at a Join, and runs through the Steps that consume
/// its last output. Every output is consumed at most once.
fn lines(records: &[Record]) -> (Vec<Vec<usize>>, Vec<usize>) {
    let mut consumer = vec![usize::MAX; records.len()];
    for (i, r) in records.iter().enumerate() {
        let ins = if r.join { vec![r.left, r.right] } else { vec![r.left] };
        for j in ins.into_iter().filter(|&j| j != LEAF) {
            assert_eq!(consumer[j as usize], usize::MAX, "an output consumed twice");
            consumer[j as usize] = i;
        }
        assert!(r.join || r.right == 0);
    }
    let (mut lines, mut line_of) = (Vec::<Vec<usize>>::new(), vec![usize::MAX; records.len()]);
    for (i, r) in records.iter().enumerate() {
        if !(r.join || r.left == LEAF) {
            continue;
        }
        let mut line = vec![i];
        while let Some(&next) = consumer.get(*line.last().unwrap()).filter(|&&c| c != usize::MAX && !records[c].join) {
            line.push(next);
        }
        for &j in &line {
            line_of[j] = lines.len();
        }
        lines.push(line);
    }
    assert!(line_of.iter().all(|&l| l != usize::MAX), "an application on no line");
    (lines, line_of)
}

/// The nodes of a line: its Join alone, then its Steps, [`COPIES`] to a node.
fn nodes<'l>(records: &[Record], line: &'l [usize]) -> Vec<&'l [usize]> {
    let (join, steps) = line.split_at(usize::from(records[line[0]].join));
    join.chunks(1).chain(steps.chunks(COPIES)).collect()
}

/// The fold's programs, as its keys register them.
fn programs() -> (Program, Program) {
    (
        Program::from_lean_slbc(STEP_SLBC, STATE).unwrap().repeated(COPIES).unwrap(),
        Program::join_from_lean_slbc(JOIN_SLBC, STATE).unwrap(),
    )
}

/// A program, and its solver for the words every vector of the script places.
struct Solver {
    blocked: Blocked,
    /// The declared input words: one state for a Step, two for a Join.
    inputs: usize,
}

impl Solver {
    fn new(slbc: &[u8], from: &[u8], states: usize) -> Self {
        let blocked = Blocked::new(slbc, from);
        assert_eq!(blocked.io, (0..(states + 1) * STATE).collect::<Vec<_>>());
        Self {
            blocked,
            inputs: states * STATE,
        }
    }

    /// Every word of an application from its input states and its vector.
    fn solve(&self, states: &[&[u64]], vector: &[u8]) -> Vec<u64> {
        let (placed_words, placed_values, trailer) = placed(vector);
        assert!(trailer.is_empty());
        let index: Vec<usize> = (0..self.inputs).chain(placed_words).collect();
        let values: Vec<u64> = states
            .iter()
            .flat_map(|s| s.iter().copied())
            .chain(placed_values)
            .collect();
        self.blocked.solve(&index, &values)
    }

    fn output(&self, witness: &[u64]) -> Vec<u64> {
        witness[self.inputs..self.inputs + STATE].to_vec()
    }

    /// A Step node of `copies` applications from `state`: those `vectors` name in order, then idle
    /// ones. The trace of every application, and the state after the last.
    fn step_node<'v>(
        &self,
        state: &[u64],
        vectors: impl Iterator<Item = &'v [u8]>,
        copies: usize,
    ) -> (Vec<u64>, Vec<u64>) {
        let (mut witness, mut state) = (Vec::new(), state.to_vec());
        for vector in vectors.chain(std::iter::repeat(STEP_IDLE)).take(copies) {
            let trace = self.solve(&[&state], vector);
            state = self.output(&trace);
            witness.extend(trace);
        }
        (witness, state)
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
    let step = Solver::new(STEP_SLBC, STEP_FROM, 1);
    let join = Solver::new(JOIN_SLBC, JOIN_FROM, 2);
    let (step_program, join_program) = programs();
    let idle_program = Program::from_lean_slbc(STEP_SLBC, STATE).unwrap();
    // An idle Step from `state` satisfies every row and returns the registers `Fold.dec` reads.
    let idles = |state: &[u64]| {
        let trace = step.solve(&[state], STEP_IDLE);
        idle_program.check(state, &trace).unwrap();
        let low = |s: &[u64]| -> Vec<u64> {
            s.iter().enumerate().map(|(i, w)| if i < ACC_AT { *w } else { w & 0xffff }).collect()
        };
        assert_eq!(low(&step.output(&trace)), low(state), "an idle Step changed a register");
    };
    let start = vec![0u64; STATE];
    idles(&start);
    let (lines, line_of) = lines(&records);
    let mut ends: Vec<Option<Vec<u64>>> = lines.iter().map(|_| None).collect();
    let (mut steps, mut step_nodes, mut joins) = (0, 0, 0);
    for (l, line) in lines.iter().enumerate() {
        let mut state = start.clone();
        for node in nodes(&records, line) {
            let r = &records[node[0]];
            if r.join {
                let [a, b] = [r.left, r.right].map(|j| ends[line_of[j as usize]].take().expect("a line joined twice"));
                let witness = join.solve(&[&a, &b], r.vector);
                join_program.check(&[a, b].concat(), &witness).unwrap();
                state = join.output(&witness);
                joins += 1;
            } else {
                let (witness, end) = step.step_node(&state, node.iter().map(|&i| records[i].vector), COPIES);
                step_program.check(&state, &witness).unwrap();
                for copy in 0..node.len() {
                    idles(&step.output(step_program.trace(&witness, copy)));
                }
                state = end;
                steps += node.len();
                step_nodes += 1;
            }
        }
        ends[l] = Some(state);
    }
    let root = ends[line_of[records.len() - 1]].take().unwrap();
    assert!(ends.iter().all(Option::is_none), "a line's output is not consumed");
    compare(&root, expected);
    println!(
        "light fold: {steps} Steps on {step_nodes} nodes of {COPIES} and {joins} Join, every row holds; the run is the bank's"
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
#[ignore = "proves the 13 applications of the committed light script"]
fn light_fold_into_one_receipt() {
    fold_into_one_receipt(LIGHT, None);
}

/// What a node costs when it applies the Step program several times
/// (`Program::repeated`): the first Steps of the light script's long line, `$SOLANA_FOLD_COPIES`
/// (default 8) to a node, from the registered start. A node's table is mostly its child's
/// verifier, which a node pays once however many applications it holds; this prints the time of
/// a node and of an application at that many to a node, the measurement [`COPIES`] rests on. The
/// state after the nodes is the script's after the same applications.
#[test]
#[ignore = "measurement: proves the light script's first line with several applications to a node"]
fn light_line_priced_with_several_steps_to_a_node() {
    let copies: usize = std::env::var("SOLANA_FOLD_COPIES").map_or(8, |v| v.parse().unwrap());
    let (records, _) = script(LIGHT);
    let line: Vec<&Record> = records.iter().take_while(|r| !r.join).enumerate().take_while(|(i, r)| {
        r.left == if *i == 0 { LEAF } else { *i as u64 - 1 }
    }).map(|(_, r)| r).collect();
    let nodes = line.len() / copies;
    assert!(nodes > 0, "the line has {} Steps, fewer than {copies}", line.len());
    let step = Solver::new(STEP_SLBC, STEP_FROM, 1);
    let started = Instant::now();
    let tree = Cycle::register_tree(
        Program::from_lean_slbc(STEP_SLBC, STATE).unwrap().repeated(copies).unwrap(),
        Program::join_from_lean_slbc(JOIN_SLBC, STATE).unwrap(),
        Start::Constant(vec![0; STATE]),
    )
    .unwrap();
    eprintln!("registered in {:?}", started.elapsed());
    let (mut size, mut receipt, mut state) = (count(0), tree.leaf([0; 32]).unwrap(), vec![0u64; STATE]);
    let mut proving = Duration::ZERO;
    for (n, group) in line.chunks_exact(copies).enumerate() {
        let (witness, end) = step.step_node(&state, group.iter().map(|r| r.vector), copies);
        state = end;
        let mut seed = [0u8; 32];
        seed[..8].copy_from_slice(&(n as u64 + 1).to_le_bytes());
        let t = Instant::now();
        receipt = tree.advance(size, &receipt, &witness, seed).unwrap();
        proving += t.elapsed();
        size = count(size[0] + 1);
    }
    let t = Instant::now();
    let accepted = tree.verify(size, &receipt).unwrap();
    eprintln!("verified in {:?}", t.elapsed());
    assert_eq!(accepted.state, state);
    println!(
        "{nodes} nodes of {copies} applications: {:?} per node, {:?} per application; receipt {} bytes",
        proving / nodes as u32,
        proving / (nodes * copies) as u32,
        receipt.len()
    );
}

#[test]
#[ignore = "proves the 487 applications of one bank's fold; reads solana_fold_1.script from $SOLANA_FOLD_DIR"]
fn captured_bank_folds_into_one_receipt() {
    fold_into_one_receipt(&script_file("solana_fold_1.script"), None);
}

/// The first `$SOLANA_FOLD_NODES` (default 1) nodes of every line of the one-bank fold. A short run
/// that has the bank's lines side by side, to time the fold's prover with; it ends before any Join,
/// so nothing is received.
#[test]
#[ignore = "measurement: proves the first nodes of each line of one bank's fold; reads solana_fold_1.script from $SOLANA_FOLD_DIR"]
fn captured_bank_fold_first_nodes() {
    let nodes = std::env::var("SOLANA_FOLD_NODES").map_or(1, |v| v.parse().unwrap());
    fold_into_one_receipt(&script_file("solana_fold_1.script"), Some(nodes));
}

#[test]
#[ignore = "proves the 983 applications of the two-bank fold; reads solana_fold_2.script from $SOLANA_FOLD_DIR"]
fn captured_banks_fold_into_one_receipt() {
    fold_into_one_receipt(&script_file("solana_fold_2.script"), None);
}

/// A 64-bit FNV-1a digest, to compare two runs' receipts by.
fn fnv(bytes: &[u8]) -> u64 {
    bytes.iter().fold(0xcbf2_9ce4_8422_2325, |h, &b| (h ^ u64::from(b)).wrapping_mul(0x0000_0100_0000_01b3))
}

/// Prove every application of a script, then have a fresh receiver accept the root.
///
/// A script is lines: a line starts at a Step from the registered start or at a Join, and runs
/// through the Steps that each consume the one before. A line depends on no other line unless it
/// starts at a Join, which takes the ends of two. A node holds a Join or [`COPIES`] of a line's
/// Steps, idle ones after the line's last. So the lines are proved by levels (the lines
/// from the start, then the lines whose Join takes two proved ends, and so on), and the lines of
/// a level are tasks of the worker pool: each solves and proves its nodes in order, and
/// the provers inside take whatever workers are idle. A bank's fold is a few long lines of Steps
/// joined at the end. The seed of a node is its first application's place in the script, so the receipts are
/// the ones a pass in script order makes. `$SOLANA_FOLD_SERIAL` proves the lines of a level one
/// after another instead, each with the whole pool: the run to price the levels against.
///
/// With `first` the run proves that many nodes of every line from the start and prints
/// their times; nothing is received.
fn fold_into_one_receipt(bytes: &[u8], first: Option<usize>) {
    let (records, expected) = script(bytes);
    let step = Solver::new(STEP_SLBC, STEP_FROM, 1);
    let join = Solver::new(JOIN_SLBC, JOIN_FROM, 2);
    let register = || {
        let (step, join) = programs();
        Cycle::register_tree(step, join, Start::Constant(vec![0; STATE])).unwrap()
    };
    let started = Instant::now();
    let tree = register();
    eprintln!("registered in {:?}", started.elapsed());
    let leaf = Node {
        count: count(0),
        receipt: tree.leaf([0; 32]).unwrap(),
        state: vec![0; STATE],
    };
    let (lines, line_of) = lines(&records);
    // A line that starts at a Join is one level above the later of the two lines it joins.
    let mut level = vec![0usize; lines.len()];
    for (l, line) in lines.iter().enumerate() {
        let r = &records[line[0]];
        if r.join {
            level[l] = 1 + level[line_of[r.left as usize]].max(level[line_of[r.right as usize]]);
        }
    }
    let mut levels = vec![vec![]; level.iter().max().map_or(0, |d| d + 1)];
    for (l, &at) in level.iter().enumerate() {
        levels[at].push(l);
    }
    // Each line's last node, until the Join that takes it.
    let mut ends: Vec<Option<Node>> = lines.iter().map(|_| None).collect();
    struct Times {
        solve: Duration,
        step: Duration,
        join: Duration,
        steps: u32,
        step_nodes: u32,
        joins: u32,
    }
    let mut times = Times { solve: Duration::ZERO, step: Duration::ZERO, join: Duration::ZERO, steps: 0, step_nodes: 0, joins: 0 };
    let serial = std::env::var_os("SOLANA_FOLD_SERIAL").is_some();
    let proved_levels = if first.is_some() { 1 } else { levels.len() };
    let proving = Instant::now();
    for wave in &levels[..proved_levels] {
        let heads: Vec<Vec<Node>> = wave
            .iter()
            .map(|&l| {
                let r = &records[lines[l][0]];
                if !r.join {
                    return vec![Node { count: leaf.count, receipt: leaf.receipt.clone(), state: leaf.state.clone() }];
                }
                [r.left, r.right]
                    .map(|j| ends[line_of[j as usize]].take().expect("a line joined twice"))
                    .into()
            })
            .collect();
        let prove = |k: usize| {
            let nodes = nodes(&records, &lines[wave[k]]);
            let mut t = Times { solve: Duration::ZERO, step: Duration::ZERO, join: Duration::ZERO, steps: 0, step_nodes: 0, joins: 0 };
            let mut node: Option<Node> = None;
            for &applied in &nodes[..first.map_or(nodes.len(), |n| n.min(nodes.len()))] {
                let r = &records[applied[0]];
                let seed = {
                    let mut s = [0u8; 32];
                    s[..8].copy_from_slice(&(applied[0] as u64 + 1).to_le_bytes());
                    s
                };
                let start = Instant::now();
                node = Some(if r.join {
                    let [l, rt] = &heads[k][..] else { unreachable!() };
                    let witness = join.solve(&[&l.state, &rt.state], r.vector);
                    let solved = start.elapsed();
                    let receipt = tree
                        .join((l.count, &l.receipt), (rt.count, &rt.receipt), &witness, seed)
                        .unwrap();
                    t.solve += solved;
                    t.join += start.elapsed() - solved;
                    t.joins += 1;
                    Node { count: count(l.count[0] + rt.count[0] + 1), receipt, state: join.output(&witness) }
                } else {
                    let input = node.as_ref().unwrap_or_else(|| &heads[k][0]);
                    let (witness, state) =
                        step.step_node(&input.state, applied.iter().map(|&i| records[i].vector), COPIES);
                    let solved = start.elapsed();
                    let receipt = tree.advance(input.count, &input.receipt, &witness, seed).unwrap();
                    t.solve += solved;
                    t.step += start.elapsed() - solved;
                    t.steps += applied.len() as u32;
                    t.step_nodes += 1;
                    Node { count: count(input.count[0] + 1), receipt, state }
                });
            }
            (node.unwrap(), t)
        };
        let proved: Vec<(Node, Times)> = if serial {
            (0..wave.len()).map(prove).collect()
        } else {
            par::map_range(wave.len(), 1, prove)
        };
        for (&l, (node, t)) in wave.iter().zip(proved) {
            times.solve += t.solve;
            times.step += t.step;
            times.join += t.join;
            times.steps += t.steps;
            times.step_nodes += t.step_nodes;
            times.joins += t.joins;
            ends[l] = Some(node);
        }
    }
    let proving = proving.elapsed();
    let times = format!(
        "{} Steps on {} nodes of {COPIES} and {} Joins, {} lines in {proved_levels} levels proved in {proving:?} on {} threads{}; \
         as each ran: {:?} per Step node, {:?} per Join, {:?} per witness",
        times.steps,
        times.step_nodes,
        times.joins,
        lines.len(),
        par::threads(),
        if serial { ", one line at a time" } else { ", a level's lines side by side" },
        times.step / times.step_nodes.max(1),
        times.join / times.joins.max(1),
        times.solve / (times.step_nodes + times.joins).max(1),
    );
    if first.is_some() {
        println!("{times}; total {:?}", started.elapsed());
        return;
    }
    let root = ends[line_of[records.len() - 1]].take().expect("the script's last application is its root");
    assert!(ends.iter().all(Option::is_none), "a line's output is not consumed");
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
        "{times}; receipt {} bytes, digest {:016x}; total {:?}",
        root.receipt.len(),
        fnv(&root.receipt),
        started.elapsed()
    );
}
