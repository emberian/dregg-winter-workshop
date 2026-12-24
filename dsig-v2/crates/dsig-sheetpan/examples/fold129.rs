// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fold129 [leaves] [chain] [verifications]`: hash-work proofs folded into one receipt by the
//! recursive cycle, with the cost of every level (defaults `129 512 25`).
//!
//! A hash-work proof is a Step of a tree registration whose step program is the journal append
//! of `PanZk.Zkvm.CycleJournal.journalStep` over `chain` lanes: a chain of `chain` one-block
//! TurboSHAKE12 hashes from the registered head, each over the head so far and a four-word
//! request, with the count of appends in the state. The Join is
//! `PanZk.Zkvm.CycleHashWork.workJoin`: the joined head is the hash of the two heads and the
//! joined count the sum of the two counts, so the receipt at the top states how many hashes lie
//! below it (`CycleHashWork.hash_work_tree`).
//!
//! The tree is the one of the comparison in `docs/notes/binary-recursion-129-benchmark.md`:
//! the Steps are joined four at a time by the fourth key of the registration under one opening
//! of their four tables (`Cycle::join_shared`), and from there two at a time by the Join key
//! (`Cycle::join`), a node without a sibling going up as it is: 129 -> 33 -> 17 -> 9 -> 5 -> 3
//! -> 2 -> 1. Every key opens its table under `Cycle::opening_params`, the shape of Lean's
//! `Dsig.ConcreteSecurity.BinPcsPlan.cycleRows`. A receiver that registers from the same emitted
//! bytes decides the top receipt, and its state is compared with the heads and count computed
//! here without the proof system.
//!
//! Wall time is per level; user instructions and cycles are the calling thread's
//! (`dsig_field::traffic`), so they are the whole count only with one thread:
//!
//! ```sh
//! DSIG_THREADS=1 RAYON_NUM_THREADS=1 cargo run --locked --profile measure -p dsig-sheetpan --example fold129
//! ```
use dsig_field::{keccak::keccak_p12, traffic};
use dsig_sheetpan::transition::prefix::{Count, Cycle, Program, Start};
use std::time::{Duration, Instant};

// Every node commits a fresh table of 2^28 bits and its code: the pooled allocator gives a node
// the pages of the one before it (measured in the note).
dsig_field::huge_pages_allocator!();

const JOURNAL: &[u8] = include_bytes!("../descriptors/cycle_journal.wprg");
const JOURNAL_PORTS: &[u8] = include_bytes!("../descriptors/cycle_journal.ports");
const JOIN: &[u8] = include_bytes!("../descriptors/cycle_hashwork_join.wprg");
const JOIN_PORTS: &[u8] = include_bytes!("../descriptors/cycle_hashwork_join.ports");
/// The registered start: a head and a count of zero.
const GENESIS: State = [0x6873_6168, 0x6b72_6f77, 0x0039_3231, 0, 0];
/// Children of the fourth key.
const FAN: usize = 4;

type State = [u64; 5];

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

/// A hash port's function, evaluated here apart from the crate's port code: twelve Keccak rounds
/// on eight words padded with domain byte 0x1f at a 136-byte rate, first four words out.
fn hash(left: &[u64], right: &[u64]) -> [u64; 4] {
    let mut s = [0u64; 25];
    s[..4].copy_from_slice(left);
    s[4..8].copy_from_slice(right);
    s[8] = 0x1f;
    s[16] = 1 << 63;
    keccak_p12(&mut s);
    s[..4].try_into().unwrap()
}

/// The fifteen words of one application of `journalStep`, and the state it leaves.
fn append(state: State, request: [u64; 4], out: &mut Vec<u64>) -> State {
    let head = hash(&state[..4], &request);
    let next = [head[0], head[1], head[2], head[3], state[4] + 1];
    out.extend(state);
    out.extend(request);
    out.push(1);
    out.extend(next);
    next
}

/// The fifteen words of one application of `workJoin`, and the state it leaves.
fn join(left: State, right: State, out: &mut Vec<u64>) -> State {
    let head = hash(&left[..4], &right[..4]);
    let next = [head[0], head[1], head[2], head[3], left[4] + right[4]];
    out.extend(left);
    out.extend(right);
    out.extend(next);
    next
}

fn seed(level: usize, index: usize) -> [u8; 32] {
    let mut s = [level as u8 + 1; 32];
    s[..8].copy_from_slice(&(index as u64).to_le_bytes());
    s
}

/// What the nodes of one level cost.
#[derive(Clone, Copy, Default)]
struct Cost {
    nodes: usize,
    wall: Duration,
    longest: Duration,
    instructions: u64,
    cycles: u64,
    /// The shortest and the longest receipt.
    bytes: [usize; 2],
}

impl Cost {
    fn run<T>(&mut self, f: impl FnOnce() -> T) -> T {
        let (t, i, c) = (Instant::now(), traffic::instructions(), traffic::cycles());
        let out = f();
        let wall = t.elapsed();
        self.nodes += 1;
        self.wall += wall;
        self.longest = self.longest.max(wall);
        self.instructions += traffic::instructions() - i;
        self.cycles += traffic::cycles() - c;
        out
    }
    fn receipt(&mut self, bytes: usize) {
        self.bytes = if self.bytes[1] == 0 { [bytes; 2] } else { [self.bytes[0].min(bytes), self.bytes[1].max(bytes)] };
    }
    fn add(&mut self, other: &Cost) {
        self.nodes += other.nodes;
        self.wall += other.wall;
        self.instructions += other.instructions;
        self.cycles += other.cycles;
    }
    fn line(&self, name: &str) {
        let s = self.wall.as_secs_f64();
        print!(
            "fold129 level={name} nodes={} wall_s={s:.3} mean_s={:.3} instructions={} cycles={}",
            self.nodes,
            s / self.nodes.max(1) as f64,
            self.instructions,
            self.cycles
        );
        // A sum of levels has no longest node and no receipts of its own.
        if self.bytes[1] != 0 {
            print!(" longest_s={:.3} receipt_bytes={}..{}", self.longest.as_secs_f64(), self.bytes[0], self.bytes[1]);
        }
        println!();
    }
}

/// A receipt with the size and the state it states.
struct Node {
    receipt: Vec<u8>,
    size: u64,
    state: State,
}

fn main() {
    let mut args = std::env::args().skip(1).map(|a| a.parse::<usize>().expect("a number"));
    let leaves = args.next().unwrap_or(129);
    let chain = args.next().unwrap_or(512);
    let verifications = args.next().unwrap_or(25);
    fold(leaves, chain, verifications);
}

/// Fold `leaves` Steps of `chain` hashes each into one receipt, have a fresh receiver decide it
/// `verifications` times, and print each level's cost. Returns the size the top receipt states
/// (its Step and Join nodes) and the hashes it counts.
fn fold(leaves: usize, chain: usize, verifications: usize) -> (u64, u64) {
    assert!(leaves >= 1 && chain >= 1 && verifications >= 1);
    let started = Instant::now();

    let programs = || {
        let step = Program::from_lean_wprg_hashed(JOURNAL, JOURNAL_PORTS).unwrap().repeated(chain).unwrap();
        let join = Program::join_from_lean_wprg_hashed(JOIN, JOIN_PORTS).unwrap();
        (step, join)
    };
    let register = || {
        let (step, join) = programs();
        Cycle::register_tree_with(step, join, Start::Constant(GENESIS.to_vec()), FAN).unwrap()
    };
    let t = Instant::now();
    let tree = register();
    let registered = t.elapsed();
    let p = tree.opening_params();
    println!(
        "fold129 leaves={leaves} chain={chain} threads={} registered_s={:.3}",
        std::env::var("DSIG_THREADS").unwrap_or_else(|_| "default".into()),
        registered.as_secs_f64()
    );
    println!(
        "fold129 opening vars={} log_inv_rate={} folds={:?} final_vars={} queries={} pow_bits={} target={:?} theta={} m={} D={} rbr_bits={:.2} classical_bits={:.2}",
        p.bit_vars, p.log_inv_rate, p.fold_schedule, p.final_vars, p.queries, p.pow_bits, p.target, p.agreement, p.mca_m, p.mca_d, p.rbr_bits, p.classical_bits
    );
    let c = tree.program().capacity();
    println!(
        "fold129 step program: {} applications, {} hash rows and {} digest rows to a Step; free table bits {}",
        c.copies,
        c.hashes,
        c.digest_blocks,
        tree.free_table_bits()
    );
    for (name, kind) in [("leaf", 0), ("step", 1), ("join", 2), ("fourth", 3)] {
        println!("fold129 {name} key Keccak rows [all, paths, transcript, program] {:?}", tree.hash_rows(kind).unwrap());
    }

    // The one leaf every Step starts from.
    let mut base = Cost::default();
    let leaf = base.run(|| tree.leaf(seed(0, 0)).unwrap());
    base.receipt(leaf.len());

    // A Step: `chain` appends from the registered start, with requests of its own.
    let work = |i: usize| {
        let mut witness = Vec::with_capacity(15 * chain);
        let mut state = GENESIS;
        for j in 0..chain {
            let (i, j) = (i as u64, j as u64);
            state = append(state, [i, j, (i << 32) ^ j.wrapping_mul(0x9e37_79b9_7f4a_7c15), 0x6b72_6f77], &mut witness);
        }
        (witness, state)
    };

    let mut steps = Cost::default();
    let mut levels = vec![Cost::default()];
    let mut nodes = vec![];
    let groups = leaves / FAN;
    for g in 0..groups {
        let mut held = vec![];
        let mut states = vec![];
        for i in g * FAN..(g + 1) * FAN {
            let (witness, state) = work(i);
            held.push(steps.run(|| tree.advance_held(count(0), &leaf, &witness, seed(1, i)).unwrap()));
            states.push(state);
        }
        // The left comb of the fourth key: the first with the second, the result with each next.
        let mut trace = Vec::with_capacity(15 * (FAN - 1));
        let (mut state, mut size) = (states[0], 1);
        for right in &states[1..] {
            state = join(state, *right, &mut trace);
            size += 2;
        }
        let receipt = levels[0].run(|| tree.join_shared(held, &trace, seed(2, g)).unwrap());
        levels[0].receipt(receipt.len());
        nodes.push(Node { receipt, size, state });
    }
    for i in groups * FAN..leaves {
        let (witness, state) = work(i);
        let receipt = steps.run(|| tree.advance(count(0), &leaf, &witness, seed(1, i)).unwrap());
        steps.receipt(receipt.len());
        nodes.push(Node { receipt, size: 1, state });
    }
    let mut shape = vec![leaves, nodes.len()];

    while nodes.len() > 1 {
        let level = levels.len();
        let mut cost = Cost::default();
        let mut next = Vec::with_capacity(nodes.len().div_ceil(2));
        let mut pending = nodes.into_iter();
        while let Some(left) = pending.next() {
            let Some(right) = pending.next() else {
                next.push(left);
                break;
            };
            let mut trace = Vec::with_capacity(15);
            let state = join(left.state, right.state, &mut trace);
            let receipt = cost.run(|| {
                tree.join((count(left.size), &left.receipt), (count(right.size), &right.receipt), &trace, seed(2 + level, next.len()))
                    .unwrap()
            });
            cost.receipt(receipt.len());
            next.push(Node { receipt, size: left.size + right.size + 1, state });
        }
        nodes = next;
        shape.push(nodes.len());
        levels.push(cost);
    }
    let top = nodes.pop().unwrap();
    let proved = started.elapsed();
    drop(tree);

    // A receiver that holds the emitted programs and the start.
    let t = Instant::now();
    let receiver = register();
    let receiver_registered = t.elapsed();
    let mut times = vec![];
    let mut verify = Cost::default();
    for _ in 0..verifications {
        let t = Instant::now();
        let accepted = verify.run(|| receiver.verify(count(top.size), &top.receipt).unwrap());
        times.push(t.elapsed());
        assert_eq!(accepted.state, top.state, "the receipt states the heads' tree and the count");
    }
    assert_eq!(top.state[4], (leaves * chain) as u64, "every append is counted");
    // The receipt writes its state after its size and kind: the count is the fifth state word.
    // A receipt that states another count than was proved is refused.
    let state: Vec<u8> = top.state.iter().flat_map(|w| w.to_le_bytes()).collect();
    let at = top.receipt.windows(state.len()).position(|w| w == state).expect("the receipt's state words") + 32;
    assert!(at < 128, "the state is in the receipt's head");
    let mut other = top.receipt.clone();
    other[at] ^= 1;
    assert!(receiver.verify(count(top.size), &other).is_err(), "a changed count is refused");
    times.sort();

    println!("fold129 tree {}", shape.iter().map(usize::to_string).collect::<Vec<_>>().join(" -> "));
    base.line("base-leaf");
    steps.line("hash-work-steps");
    let mut fold = Cost::default();
    for (i, level) in levels.iter().enumerate() {
        level.line(&format!("{}:{}->{}", i + 1, shape[i], shape[i + 1]));
        fold.add(level);
    }
    fold.line("fold-total");
    let mut all = fold;
    all.add(&steps);
    all.add(&base);
    all.line("steps-and-fold-total");
    println!(
        "fold129 top receipt_bytes={} size={} hashes={} verify_ms min={:.3} median={:.3} instructions={} cycles={} (of {verifications}); receiver_registered_s={:.3}",
        top.receipt.len(),
        top.size,
        top.state[4],
        times[0].as_secs_f64() * 1e3,
        times[times.len() / 2].as_secs_f64() * 1e3,
        verify.instructions / verifications as u64,
        verify.cycles / verifications as u64,
        receiver_registered.as_secs_f64()
    );
    println!(
        "fold129 proved_wall_s={:.3} total_wall_s={:.3} peak_rss_mib={} minor_faults={}",
        proved.as_secs_f64(),
        started.elapsed().as_secs_f64(),
        traffic::resident()[1] >> 20,
        traffic::minor_faults()
    );
    (top.size, top.state[4])
}

#[cfg(test)]
mod tests {
    /// Five Steps of sixteen hashes: one node of four, the fifth Step closed alone, one Join.
    /// `fold` compares the accepted state with the heads and the count computed apart from the
    /// proof system and has the receiver refuse a receipt that states one more hash.
    #[test]
    fn five_steps_fold_into_one_receipt_that_counts_their_hashes() {
        assert_eq!(super::fold(5, 16, 1), (9, 80));
    }
}
