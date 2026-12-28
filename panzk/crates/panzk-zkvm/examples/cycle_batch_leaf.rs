// SPDX-License-Identifier: AGPL-3.0-or-later
//! `cycle_batch_leaf SHAPES PROGRAMS ROOM [SEM_VM]`: the proof of a full batch of the room as a leaf of the cycle, timed, and what a
//! wrong one gives. With the artifacts' `sem_vm`, the VM's root of the same batch first.
//!
//! `SHAPES/ROOM` has the files of `record_cycle_leaf` and `cycle-leaf-emit`, and `PROGRAMS` those of `cycle-leaf-emit --programs`.
use dsig_sheetpan::transition::prefix::{Cycle, Program, Recorded, Start, Streams};
use panzk_zkvm::solana_squared::step::cycle_span::{join_trace, span};
use panzk_zkvm::solana_squared::step::{Batch, fold, l1::Opening1};
use std::path::Path;
use std::time::Instant;

/// CPU seconds of the process so far, and its peak resident set in MiB.
fn usage() -> (f64, u64) {
    let stat = std::fs::read_to_string("/proc/self/stat").unwrap();
    let f: Vec<&str> = stat.rsplit(')').next().unwrap().split_whitespace().collect();
    let ticks: u64 = f[11].parse::<u64>().unwrap() + f[12].parse::<u64>().unwrap();
    let status = std::fs::read_to_string("/proc/self/status").unwrap();
    let peak = status.lines().find_map(|l| l.strip_prefix("VmHWM:")).unwrap();
    (ticks as f64 / 100.0, peak.trim().trim_end_matches(" kB").trim().parse::<u64>().unwrap() / 1024)
}

fn timed<T>(what: &str, f: impl FnOnce() -> T) -> T {
    let (cpu, now) = (usage().0, Instant::now());
    let x = f();
    let (after, peak) = usage();
    eprintln!("{what}: {:.2?}, {:.2} CPU s, peak {peak} MiB so far", now.elapsed(), after - cpu);
    x
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match args.iter().map(String::as_str).collect::<Vec<_>>()[..] {
        [shapes, programs, room] => run(shapes, programs, room, None),
        [shapes, programs, room, sem_vm] => run(shapes, programs, room, Some(sem_vm)),
        _ => panic!("SHAPES PROGRAMS ROOM [SEM_VM]"),
    }
}

#[test]
fn a_batch_is_a_leaf_and_two_are_one_span() {
    let emitted = concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/sem_vm/cycle_leaf");
    run(emitted, emitted, "small", None);
}

fn run(shapes: &str, programs: &str, name: &str, sem_vm: Option<&str>) {
    let read = |dir: &str, f: &str| std::fs::read(Path::new(dir).join(f)).unwrap();
    let dir = format!("{shapes}/{name}");
    let room = fold::room(name).expect("a room of a fold");

    if let Some(sem_vm) = sem_vm {
        let sem_vm = Path::new(sem_vm);
        let keys = fold::Keys::read(&sem_vm.join("verifier")).unwrap();
        let root = fold::FoldBook::read_root(sem_vm, &keys).unwrap();
        let batch = room.full().unwrap();
        let (child, _) = timed("VM: the batch's proof as a child, GF(2^192)", || batch.prove_child(name, [1; 32]).unwrap());
        let p = timed("VM: ROOT", || root.prove_l1(&[1; 4], &keys, &child, Opening1::EVERYDAY, [4; 32]).unwrap());
        timed("VM: receiver", || p.verify().unwrap());
        eprintln!("VM: root {} B", p.proof.to_bytes().len());
    }

    // A batch that fills the room, and the batch after it.
    let counts = room.counts().unwrap();
    let batch = room.full().unwrap();
    let (first, ledger) = timed("batch proof over GF(2^320)", || batch.prove_span(&counts, [1; 32]).unwrap());
    let mut next = Batch::new([1; 4], &ledger);
    next.tick();
    next.deposit([1, 0, 0, 0], 5).unwrap();
    let (second, _) = timed("the next batch's proof", || next.prove_span(&counts, [2; 32]).unwrap());
    let proof = &first.proof;
    timed("native check", || proof.verify().unwrap());
    let streams: Streams = timed("streams", || proof.streams().unwrap());
    eprintln!("{} B; {:?}; streams {:?}", proof.proof.to_bytes().len(), proof.permutations().unwrap(), streams.each_ref().map(Vec::len));
    let start = span(&proof.statement);

    let keep = Program::from_lean_wprg(&read(programs, "cycle_span_keep.wprg")).unwrap();
    let join = Program::join_from_lean_wprg_hashed(&read(programs, "cycle_span_join.wprg"), &read(programs, "cycle_span_join.ports")).unwrap();
    let rec = Recorded::proof(read(&dir, "leaf.spg"), &read(&dir, "leaf.sps")).unwrap();
    let tree = timed("registration", || Cycle::register_tree_deferred(keep, join, Start::Verified(rec), 2, vec![]).unwrap());
    eprintln!("free bits of the table {}; segments {:?}", tree.free_table_bits(), tree.segments());
    for (kind, name) in ["leaf", "step", "join", "fourth"].iter().enumerate() {
        eprintln!("{name}: weight [steps, products, registers, calls] {:?}, Keccak rows [all, paths, transcript, program] {:?}",
            tree.key_weight_work(kind as usize).unwrap(), tree.hash_rows(kind as u64).unwrap());
    }

    let leaf = |start: &[u64], streams: &Streams| tree.leaf_proof_held(start, streams, [7; 32]).and_then(|h| tree.close(h));
    let receipt = timed("LEAF", || leaf(&start, &streams).unwrap());
    let got = timed("receiver", || tree.verify([0; 5], &receipt).unwrap());
    assert_eq!(got.state, start);
    eprintln!("leaf receipt {} B", receipt.len());

    let after = span(&second.proof.statement);
    let other = timed("LEAF of the next batch", || leaf(&after, &second.proof.streams().unwrap()).unwrap());
    let trace = join_trace(&start, &after, &second.lists).unwrap();
    let zero = [0; 5];
    let joined = timed("JOIN", || tree.join((zero, &receipt), (zero, &other), &trace, [9; 32]).unwrap());
    let got = timed("receiver of the join", || tree.verify([1, 0, 0, 0, 0], &joined).unwrap());
    assert_eq!((&got.state[..8], &got.state[8..12], got.state[12]), (&start[..8], &after[8..12], start[12] + after[12]));
    eprintln!("join receipt {} B; a span of {} actions", joined.len(), got.state[12]);
    // The spans the other way round do not meet.
    let back = join_trace(&after, &start, &first.lists).map(|t| tree.join((zero, &other), (zero, &receipt), &t, [9; 32]));
    match back {
        Err(e) => eprintln!("the other way round: no trace: {e:?}"),
        Ok(Err(e)) => eprintln!("the other way round: not made: {}", format!("{e:?}").chars().take(160).collect::<String>()),
        Ok(Ok(r)) => assert!(tree.verify([1, 0, 0, 0, 0], &r).is_err(), "spans that do not meet were joined"),
    }

    for (what, word) in [("another root after", 8), ("another count of actions", 12)] {
        let mut wrong = start.clone();
        wrong[word] ^= 1;
        let r = leaf(&wrong, &streams).and_then(|r| tree.verify([0; 5], &r));
        eprintln!("{what}: {}", format!("{:?}", r.expect_err("a leaf of another statement")).chars().take(120).collect::<String>());
    }
    timed("faults", || faults(&tree, &start, &streams));
}

/// What a wrong word does. Of the proof's streams: the table is the honest one, word for word, for a word that no verifier reads or
/// that the leaf computes itself, or a constraint fails. Of the table: a constraint fails. Never another table on which all of
/// them hold. `FAULTS` of each kind are tried, 12 if it does not say.
fn faults(tree: &Cycle, start: &[u64], streams: &Streams) {
    let each: usize = std::env::var("FAULTS").map_or(12, |n| n.parse().unwrap());
    let honest = tree.leaf_table(start, streams).unwrap();
    honest.holds(honest.words()).unwrap();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut below = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed % n as u64) as usize
    };
    for stream in 0..4 {
        let tried: Vec<(usize, u64)> = (0..each).map(|_| (below(streams[stream].len()), 1 << below(64))).collect();
        let broken = tried_in_threads(&tried, |&(at, bit)| {
            let mut wrong = streams.clone();
            wrong[stream][at] ^= bit;
            let t = tree.leaf_table(start, &wrong).unwrap();
            let same = t.words() == honest.words();
            assert!(same || t.holds(t.words()).is_err(), "word {at} of stream {stream} makes another leaf");
            !same
        });
        let n = broken.iter().filter(|b| **b).count();
        eprintln!("  stream {stream}: of {each} words changed, {n} break a constraint and {} change nothing in the table", each - n);
    }
    for name in ["leafrows", "leafmore", "tree"] {
        let Some(range) = honest.segment(name) else { continue };
        let used: Vec<usize> = range.clone().filter(|&i| honest.words()[i] != 0).collect();
        let tried: Vec<(usize, u64)> = (0..each).map(|_| (used[below(used.len())], 1 << below(64))).collect();
        let held = tried_in_threads(&tried, |&(at, bit)| {
            let mut words = honest.words().to_vec();
            words[at] ^= bit;
            honest.holds(&words).is_err()
        });
        let free: Vec<usize> = tried.iter().zip(held).filter(|(_, h)| !h).map(|(t, _)| t.0 - range.start).collect();
        eprintln!("  {name}: of {each} of its {} words that are not zero, changed, these break no constraint: {free:?}", used.len());
        assert!(free.is_empty(), "committed words of {name} that nothing holds");
    }
}

fn tried_in_threads<T: Sync>(tried: &[T], f: impl Fn(&T) -> bool + Sync) -> Vec<bool> {
    let f = &f;
    std::thread::scope(|s| {
        let parts: Vec<_> = tried.chunks(tried.len().div_ceil(8)).map(|part| s.spawn(move || part.iter().map(f).collect::<Vec<_>>())).collect();
        parts.into_iter().flat_map(|p| p.join().unwrap()).collect()
    })
}
