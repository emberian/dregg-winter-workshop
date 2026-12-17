//! Six recorded mainnet light-client updates folded into one receipt by the recursive cycle.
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
//! from checkpoint 0x4e6d8cc8...7b17ce (slot 15843328), the bootstrap of
//! `consensus/research/eth/mainnet-periods-1934-1939.json`: the public store words of the committed
//! bootstrap vector `descriptors/eth_light/mainnet-periods-1934-1939.boot.vec` (proved in
//! `eth_light_step.rs`; `EthStep.receipt_of_traces` joins that trace and the Step traces into a
//! `Receipt`). Each Step's witness is the emitter's
//! `NAME.k.blocked.vec`: every word of the program (the update's words at `place j = j`, each
//! compression's 936 words at `slotBase + 1024 k`), checked against every row by the emitter. A
//! fresh receiver registered from the descriptor and the initial store decides the receipt and
//! reads the last store and the last update's claim from it.
//!
//! `ETH_STEP_DIR` holds the emitter's output (`.lake/build/bin/eth-step-emit "$ETH_STEP_DIR"
//! ../../consensus/research/eth/mainnet-periods-1934-1939.json`, from dreggference/lean): the blocked
//! program (545 KB) and the six blocked witnesses (1.5 MB each) are not committed.
//!
//! ```sh
//! ETH_STEP_DIR=... DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p panzk-zkvm --test eth_light_cycle -- --ignored --nocapture
//! ```
use dsig_sheetpan::transition::join::prefix::{Count, Cycle, Program};
use std::time::Instant;

mod solana_vector;
use solana_vector::placed;

const STATE: usize = 34;
const STEM: &str = "mainnet-periods-1934-1939";
const UPDATES: usize = 6;

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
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

#[test]
#[ignore = "needs ETH_STEP_DIR holding eth-step-emit's output"]
fn six_mainnet_periods_fold_into_one_receipt() {
    let dir = std::env::var("ETH_STEP_DIR").expect("ETH_STEP_DIR holding eth-step-emit's output");
    let slbc = std::fs::read(format!("{dir}/eth_step.slbc")).unwrap();
    let program = Program::from_lean_slbc(&slbc, STATE).unwrap();
    let steps: Vec<(Vec<u64>, Vec<u64>)> = (1..=UPDATES)
        .map(|k| witness(&program, &std::fs::read(format!("{dir}/{STEM}.{k}.blocked.vec")).unwrap()))
        .collect();
    let boot = std::fs::read(format!(
        "{}/descriptors/eth_light/{STEM}.boot.vec",
        env!("CARGO_MANIFEST_DIR")
    ))
    .unwrap();
    let (_, _, opened) = placed(&boot);
    let opened = words(opened);
    assert_eq!(opened.len(), 8 + STATE, "the trusted root, then the opened store");
    let initial: Vec<u64> = opened[8..].to_vec();
    assert_eq!(steps[0].1[..STATE], initial[..], "update 1 starts from the opened store");
    for k in 1..UPDATES {
        assert_eq!(steps[k - 1].1[58..], steps[k].1[..STATE], "update {k}'s store is update {}'s input", k + 1);
    }

    let t = Instant::now();
    let cycle = Cycle::register(program, initial.clone()).unwrap();
    println!("registered in {:?}: {} witness words", t.elapsed(), cycle.program().witness_words());
    let t = Instant::now();
    let mut receipt = cycle.leaf([1; 32]).unwrap();
    println!("leaf in {:?}: {} bytes", t.elapsed(), receipt.len());
    let started = Instant::now();
    for (k, (w, public)) in steps.iter().enumerate() {
        let t = Instant::now();
        receipt = cycle.advance(count(k as u64), &receipt, w, [k as u8 + 2; 32]).unwrap();
        println!(
            "update {} (slot {} -> {}): proved in {:?}, receipt {} bytes",
            k + 1,
            public[8],
            public[58 + 8],
            t.elapsed(),
            receipt.len()
        );
    }
    println!("six updates in {:?}", started.elapsed());
    let n = count(UPDATES as u64);
    let digests = cycle.key_digests();
    drop(cycle);

    // A receiver holding the descriptor and the initial store.
    let receiver =
        Cycle::register(Program::from_lean_slbc(&slbc, STATE).unwrap(), initial).unwrap();
    assert_eq!(receiver.key_digests(), digests);
    let t = Instant::now();
    let accepted = receiver.verify(n, &receipt).unwrap();
    println!("verified in {:?}: receipt {} bytes", t.elapsed(), receipt.len());
    let last = &steps[UPDATES - 1].1;
    assert_eq!(accepted.state, last[58..], "the last store");
    assert_eq!(accepted.public, last[STATE..58], "the last update's claim");
    // The receipt states six applications, no other count.
    assert!(receiver.verify(count(5), &receipt).is_err());
    assert!(receiver.verify(count(7), &receipt).is_err());
    let mut bytes = receipt.clone();
    *bytes.last_mut().unwrap() ^= 1;
    assert!(receiver.verify(n, &bytes).is_err());
}
