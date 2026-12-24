// SPDX-License-Identifier: AGPL-3.0-or-later
//! A private child's transactions as its runtime sees them, and how much of each tier they take.
#![cfg(feature = "full")]

mod private_kit;

use std::time::Instant;

use dsig_binfield::BinZkProfile;
use panzk_zkvm::sbpf_zk_exec::host::pinned_sbpf_host_program;
use panzk_zkvm::sbpf_zk_exec::pinned_sbpf_zk_exec_sparse_program;
use panzk_zkvm::sem_vm::{ArenaShape, CondSClkEnvelope, EnvelopeBucket, SemExecution, SemVmProgram};
use panzk_zkvm::solana_squared::evidence::StepChain;
use panzk_zkvm::solana_squared::private_l3::tier::{TIERS, Tier};
use panzk_zkvm::solana_squared::private_l3::{self, world::Performed};
use panzk_zkvm::solana_squared::shielded_amm::Opening;
use panzk_zkvm::solana_squared::solana_key;
use panzk_zkvm::solana_squared::step::{Batch, Ledger, Root, step_book};
use private_kit::Kit;

const INST: Root = [1, 2, 3, 4];

fn roomy() -> Tier {
    let room = |n: usize| CondSClkEnvelope::new(vec![22; n], Some(ArenaShape { log_k: 24 }), Some(22)).with_fuel_bucket(EnvelopeBucket::new(1 << 30));
    let sparse = pinned_sbpf_zk_exec_sparse_program().unwrap().regions().len();
    Tier {
        name: "roomy",
        actions: 1 << 20,
        runs: 8,
        transcript: 1 << 24,
        batch: room(step_book().regions().len()),
        run: room(sparse),
        runtime: room(sparse),
        host: room(pinned_sbpf_host_program().unwrap().regions().len()),
    }
}

fn log(n: usize) -> usize {
    n.max(1).next_power_of_two().trailing_zeros() as usize
}

/// What an execution takes of a room, by region: `log2` of its lanes, its arena's cells and its hashes; and the words of its lanes, as they are and as they are padded.
fn takes(book: &SemVmProgram, e: &SemExecution) -> String {
    let logs: Vec<usize> = e.activation_counts.iter().map(|n| log(*n)).collect();
    // The cells that are read, but for the last record's.
    let arena = e.arena_queries.iter().map(|q| 2 * (q.0 as usize + 1)).filter(|c| c + 4 <= e.arena_words.len()).max().unwrap_or(0);
    let words = |n: &dyn Fn(usize) -> usize| book.regions().iter().enumerate().map(|(k, r)| n(k) * r.system.word_count).sum::<usize>();
    format!(
        "lanes {:?} logs {logs:?} arena {} hashes {} words {} padded {}",
        e.activation_counts,
        log(arena),
        log(e.hash_ops.len()),
        words(&|k| e.activation_counts[k]),
        words(&|k| 1 << logs[k])
    )
}

fn bought(len: usize, lamports: u64, rounds: u8) -> (Kit, Performed) {
    let k = Kit::new(len);
    let p = k.perform(k.message(1, lamports, rounds, &[]), k.cost(lamports, &[])).unwrap();
    (k, p)
}

/// The room that a transaction of two programs takes, by the size of the account it changes, and that a batch of the ledger takes with it.
#[test]
fn census() {
    let (t, sparse, step) = (roomy(), pinned_sbpf_zk_exec_sparse_program().unwrap(), step_book());
    for b in [sparse, pinned_sbpf_host_program().unwrap(), step] {
        println!("{}: {:?}", b.name(), b.regions().iter().map(|r| (&r.name[..], r.system.word_count)).collect::<Vec<_>>());
    }
    for (len, rounds) in [(64, 1), (64, 200), (4_096, 20), (65_536, 20)] {
        let (mut k, p) = bought(len, 1_000, rounds);
        assert_eq!(p.runs.len(), 2);
        let l = Ledger::genesis(k.genesis(), &[]).unwrap();
        let mut b = Batch::new(INST, &l);
        b.deposit(k.user, k.cost(1_000, &[])).unwrap();
        let m = k.message(1, 1_000, rounds, &[]);
        k.enter(&mut b, &m, &p);
        b.pad(16).unwrap();
        let ledger = b.execute_in(&t.batch).unwrap();
        let e = private_l3::execute(&t, &INST, 5, &[p], &[1; 32]).unwrap();
        println!("{len} bytes, {rounds} rounds: transcript {} words, runtime {} instructions", e.transcript, e.instructions);
        e.runs.iter().take(2).for_each(|r| println!("  run {}", takes(sparse, r)));
        println!("  runtime {}\n  host {}\n  batch {}", takes(sparse, &e.runtime), takes(pinned_sbpf_host_program().unwrap(), &e.host), takes(step, &ledger));
    }
}

/// Each tier holds what it says it does, and of what it holds, a transaction or none, long or short, its statements are the same but for the roots.
#[test]
fn a_tier_holds_its_transactions_and_its_statements_tell_no_length() {
    let of = |e: &SemExecution, room: &CondSClkEnvelope, book: &SemVmProgram| {
        let mut s = room.quantize_statement(book, &e.statement);
        s.settled_root = [0; 4];
        s
    };
    let (sparse, host) = (pinned_sbpf_zk_exec_sparse_program().unwrap(), pinned_sbpf_host_program().unwrap());
    for (t, len, n) in [(&TIERS[0], 512, 2), (&TIERS[1], 4_096, 2), (&TIERS[2], 65_536, 1)] {
        let mut seen = Vec::new();
        for rounds in [None, Some(1), Some(250)] {
            let mut k = Kit::new(len);
            let l = Ledger::genesis(k.genesis(), &[]).unwrap();
            let mut b = Batch::new(INST, &l);
            b.deposit(k.user, 2_000_000).unwrap();
            let mut performed = Vec::new();
            for i in 0..rounds.map_or(0, |_| n) {
                let m = k.message(i, 1_000 + i, rounds.unwrap(), &[]);
                let p = k.perform(m.clone(), k.cost(1_000 + i, &[])).unwrap();
                k.enter(&mut b, &m, &p);
                performed.push(p);
            }
            b.pad(t.actions).unwrap();
            let batch = b.execute_in(&t.batch).unwrap();
            let e = private_l3::execute(t, &INST, 5, &performed, &[1; 32]).unwrap_or_else(|e| panic!("{} with {len} bytes: {e}", t.name));
            assert_eq!(e.runs.len(), t.runs);
            println!("{} with {rounds:?}: runtime {}\n  host {}\n  batch {}", t.name, takes(sparse, &e.runtime), takes(host, &e.host), takes(step_book(), &batch));
            let mut batch = of(&batch, &t.batch, step_book());
            // What the parent is told: the state before, and the digests of the claims and the flows.
            (batch.pre_root, batch.args) = ([0; 4], vec![]);
            batch.outs[1..].fill(0);
            let mut all: Vec<_> = e.runs.iter().map(|r| of(r, &t.run, sparse)).collect();
            all.extend([of(&e.runtime, &t.runtime, sparse), of(&e.host, &t.host, host), batch]);
            seen.push(format!("{all:?}"));
        }
        assert!(seen[0] == seen[1] && seen[1] == seen[2], "{}", t.name);
    }
}

/// What a batch of each tier costs, which is what the tier costs and no matter what is in it. `PRIVATE_TIERS` says which, by their numbers; the large ones need a large machine.
#[test]
#[ignore = "a measurement"]
fn what_a_tier_costs() {
    let child = StepChain { id: solana_key(&[7; 32]), profile: BinZkProfile::Everyday80, solana: None, floors: None };
    let which = std::env::var("PRIVATE_TIERS").unwrap_or("0".into());
    for n in which.split(',').map(|x| x.parse::<u8>().unwrap()) {
        let l = Ledger::genesis(Kit::new(64).genesis(), &[]).unwrap();
        let b = Batch::new(child.instance(), &l);
        let t = Instant::now();
        let (leg, _) = private_l3::prove(&child, n, b, 0, &[], vec![], vec![], 1, Opening { exits: vec![], keys: vec![] }, [n + 1; 32]).unwrap();
        let took = t.elapsed();
        let peak = std::fs::read_to_string("/proc/self/status").unwrap_or_default().lines().find(|l| l.starts_with("VmHWM")).unwrap_or("").to_string();
        let bytes = leg.proof_bytes();
        println!("{}: proved in {took:.2?} on {} threads, peak so far {peak}; {} bytes: batch, runs, runtime, host {bytes:?}", TIERS[n as usize].name, std::thread::available_parallelism().map_or(0, |n| n.get()), bytes.iter().sum::<usize>());
    }
}
