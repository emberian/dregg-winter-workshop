//! Recorded mainnet light-client updates folded into one receipt by the recursive cycle: every
//! update of a recording, from its bootstrap's store to the last update's.
//!
//! The program is `Dreggference.Finality.EthStep.stepBlocked dom 411392` (mainnet's
//! sync-committee domain from the Fulu fork), emitted by `eth-step-emit` (dreggference/lean,
//! `Dreggference.Finality.EthStepEmit`) as `eth_step.slbc`: the rows of one update, its 196 SHA-256
//! compressions as one uniform block of `Sha256Slab.compressRows` in 1024-word slots.
//! `Program::from_lean_slbc(bytes, 34)` reads its public words as ports: the store it starts from
//! (words 0..33), the aggregate claim it publishes (34..57: the signing committee's root, the 512
//! participation bits, the signing root), the store it ends in (58..91). `stepBlocked_sound` says
//! a satisfying witness, read through `place`, is an `EthereumChain.Step` between those stores
//! once the claim holds.
//!
//! The registered initial state is the store the bootstrap circuit `EthStep.bootCircuit` opens
//! from the recording's checkpoint: the public store words of the emitted `NAME.boot.vec` (proved
//! in `eth_light_step.rs` for the six-period recording; `EthStep.receipt_of_traces` joins that
//! trace and the Step traces into a `Receipt`). Each Step's witness is the emitter's
//! `NAME.k.blocked.vec`: every word of the program (the update's words at `place j = j`, each
//! compression's 936 words at `slotBase + 1024 k`), checked against every row by the emitter. The
//! updates are the emitted ones, `k = 1, 2, ...` while `NAME.k.blocked.vec` exists; a recording
//! named `mainnet-periods-A-B` (as `eth-record` names them) must have one per period. A fresh
//! receiver registered from the descriptor and the initial store decides the receipt for exactly
//! that many applications and reads the last store and the last update's claim from it.
//!
//! The recordings:
//! * `consensus/research/eth/mainnet-periods-1934-1939.json`, six periods, emitted with its BLS
//!   witnesses by `scripts/emit-all panzk/eth-light` into `descriptors/eth_light/`;
//! * `consensus/research/eth/mainnet-periods-1619-1939.json`, 321 periods (from the earliest whose
//!   bootstrap the public node still served, 2025-12 to 2026-12), emitted by `eth-step-emit --fold` with
//!   `scripts/emit-all panzk/eth-light-long` into `descriptors/eth_light_long/`.
//!
//! ```sh
//! DSIG_THREADS=8 RAYON_NUM_THREADS=8 cargo test --locked -p panzk-zkvm --test eth_light_cycle -- --ignored --nocapture
//! ```
use dsig_sheetpan::transition::prefix::{Count, Cycle, Program};
use std::time::{Duration, Instant};

mod solana_vector;
use solana_vector::placed;

const STATE: usize = 34;

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

/// The prover seed of node `k` (0 the leaf).
fn seed(k: u64) -> [u8; 32] {
    let mut s = [0xE7; 32];
    s[..8].copy_from_slice(&k.to_le_bytes());
    s
}

fn words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

/// The program's witness from a blocked vector, and the 92 public words of its trailer.
fn witness(program: &Program, vec: &[u8]) -> (Vec<u64>, Vec<u64>) {
    let (index, values, trailer) = placed(vec);
    let mut w = vec![0u64; program.witness_words()];
    for (i, v) in index.into_iter().zip(values) {
        w[i] = v;
    }
    let public = words(trailer);
    assert_eq!(public.len(), 92);
    for (k, &p) in public.iter().enumerate() {
        assert_eq!(w[k], p, "public word {k} sits at its own index");
    }
    (w, public)
}

/// Fold every emitted update of the recording `stem` in `descriptors/<dir>/` into one receipt and
/// decide it with a fresh receiver.
fn fold(dir: &str, stem: &str) {
    let dir = format!("{}/descriptors/{dir}", env!("CARGO_MANIFEST_DIR"));
    let read = |name: &str| {
        std::fs::read(format!("{dir}/{name}"))
            .unwrap_or_else(|e| panic!("{dir}/{name}: {e} (run scripts/emit-all; scripts/artifacts.tsv)"))
    };
    let path = |k: usize| format!("{dir}/{stem}.{k}.blocked.vec");
    let updates = (1..).take_while(|&k| std::path::Path::new(&path(k)).exists()).count();
    assert!(updates > 0, "{}: not emitted", path(1));
    if let Some((a, b)) = stem.strip_prefix("mainnet-periods-").and_then(|r| r.split_once('-')) {
        let (a, b): (usize, usize) = (a.parse().unwrap(), b.parse().unwrap());
        assert_eq!(updates, b - a + 1, "{stem}: one emitted update per period");
    }

    let slbc = read("eth_step.slbc");
    let program = Program::from_lean_slbc(&slbc, STATE).unwrap();
    let boot = read(&format!("{stem}.boot.vec"));
    let (_, _, opened) = placed(&boot);
    let opened = words(opened);
    assert_eq!(opened.len(), 8 + STATE, "the trusted root, then the opened store");
    let initial: Vec<u64> = opened[8..].to_vec();

    let t = Instant::now();
    let cycle = Cycle::register(program, initial.clone()).unwrap();
    println!("{stem}: {updates} updates; registered in {:?}: {} witness words", t.elapsed(), cycle.program().witness_words());
    let t = Instant::now();
    let mut receipt = cycle.leaf(seed(0)).unwrap();
    println!("leaf in {:?}: {} bytes", t.elapsed(), receipt.len());
    let started = Instant::now();
    let (mut fastest, mut slowest) = (Duration::MAX, Duration::ZERO);
    let (mut smallest, mut largest) = (usize::MAX, 0);
    let mut store = initial.clone();
    let mut last = vec![];
    // What the receiver retains of each update, in run order: its claim and the store after it.
    let mut retained: Vec<(Vec<u64>, Vec<u64>)> = Vec::with_capacity(updates);
    for k in 1..=updates {
        let (w, public) = witness(cycle.program(), &read(&format!("{stem}.{k}.blocked.vec")));
        assert_eq!(public[..STATE], store[..], "update {k} starts from the store before it");
        let t = Instant::now();
        receipt = cycle.advance(count(k as u64 - 1), &receipt, &w, seed(k as u64)).unwrap();
        let took = t.elapsed();
        (fastest, slowest) = (fastest.min(took), slowest.max(took));
        (smallest, largest) = (smallest.min(receipt.len()), largest.max(receipt.len()));
        println!(
            "update {k} (slot {} -> {}): proved in {took:?}, receipt {} bytes",
            public[8],
            public[58 + 8],
            receipt.len()
        );
        store = public[58..].to_vec();
        retained.push((public[STATE..58].to_vec(), store.clone()));
        last = public;
    }
    let total = started.elapsed();
    println!(
        "{updates} updates in {total:?} (per update {:?} mean, {fastest:?} to {slowest:?}); receipts {smallest} to {largest} bytes",
        total / updates as u32
    );
    let n = count(updates as u64);
    let digests = cycle.key_digests();
    drop(cycle);

    // A receiver holding the descriptor and the initial store.
    let receiver = Cycle::register(Program::from_lean_slbc(&slbc, STATE).unwrap(), initial.clone()).unwrap();
    assert_eq!(receiver.key_digests(), digests);
    let t = Instant::now();
    let accepted = receiver.verify(n, &receipt).unwrap();
    println!("verified in {:?}: receipt {} bytes", t.elapsed(), receipt.len());
    assert_eq!(accepted.state, last[58..], "the last store");
    assert_eq!(accepted.public, last[STATE..58], "the last update's claim");

    // Every update's claim, not only the last: the receipt's digest is the chain of each
    // update's claim and the store after it from the leaf digest of the initial store, which is
    // what `Finality.EthCycle.decided` takes as `len` and `pinned`.
    let history = |retained: &[(Vec<u64>, Vec<u64>)]| {
        let program = receiver.program();
        retained.iter().fold(program.leaf_digest(&initial).unwrap(), |old, (claim, after)| {
            program.digest(old, claim, after).unwrap()
        })
    };
    assert_eq!(history(&retained), accepted.digest, "the retained claims and stores are the receipt's history");
    let mut other = retained.clone();
    other[0].0[8] ^= 1;
    assert_ne!(history(&other), accepted.digest, "a participation bit of update 1's claim changed");
    // The receipt states this many applications, no other count.
    assert!(receiver.verify(count(updates as u64 - 1), &receipt).is_err());
    assert!(receiver.verify(count(updates as u64 + 1), &receipt).is_err());
    let mut bytes = receipt.clone();
    *bytes.last_mut().unwrap() ^= 1;
    assert!(receiver.verify(n, &bytes).is_err());
}

#[test]
#[ignore = "six proofs and their fold: minutes and gigabytes"]
fn six_mainnet_periods_fold_into_one_receipt() {
    fold("eth_light", "mainnet-periods-1934-1939");
}

#[test]
#[ignore = "321 proofs and their fold: about 20 minutes"]
fn mainnet_periods_1619_to_1939_fold_into_one_receipt() {
    fold("eth_light_long", "mainnet-periods-1619-1939");
}
