//! A sequence of WETH9 transfers folded into one receipt of the recursive cycle.
//!
//! The step program is `Dreggference.Evm.Weth9Cycle.txStep`: the rows of the transaction
//! circuit `Weth9Tx.txCircuit` (execution lifted from the deployed bytecode, both storage writes
//! at the keys the execution reads, and the token's account update), registered with the
//! Ethereum state root as the cycle's state: a step starts at the root before (words 0-3), ends
//! at the root after (words 4-7) and publishes the transfer's call value, caller, amount and
//! recipient words (8-23) and the gas its call starts with (24-27), the gas `Weth9Tx.tx_root`
//! states the call uses exactly 12,862 of. The circuit names no slot, so one registered program runs every
//! transfer of its storage shape. `Weth9Cycle.transfers` states what a decided receipt means: a
//! chain of that many transfers from the registered first state root to the receipt's state
//! root, each a transfer in the sense of `Weth9Tx.tx_root`, with every transfer's call words
//! under the receipt's rolling digest (conditional on `CycleSound.Residual`).
//!
//! `emit-evm-weth9` writes the program (`weth9_tx_step.wprg`) and the input words of eight
//! transfers of half an ether in sequence from the recorded pre-state (`weth9_tx_chain.in`).
//! The test registers the program with four applications to a step (`Program::repeated`),
//! issues two steps, and a receiver that holds only the program and the first state root
//! decides the last receipt and compares its state root, published words and digest with the
//! sequence.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p dreggference-sdk --test evm_weth9_cycle weth9_transfers_fold -- --nocapture
//! ```
//!
//! The same at mainnet depth (both balances under six full branches, the account under seven;
//! four transfers in one step) reads its two files from `EVM_WETH9_BIG_DIR`, where
//! `emit-evm-weth9 <fixture> <outDir> <bigDir>` writes them (about 24 MB), and is `#[ignore]`.

use dsig_sheetpan::transition::join::prefix::{Count, Cycle, Digest, Ports, Program};
use dsig_slab::word_ops::WordCircuitBundle;
use panzk_zkvm::bundle::{WordBundle, WordBundleSpec};
use std::time::Instant;

fn le_words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes")))
        .collect()
}

fn count(n: u64) -> Count {
    [n, 0, 0, 0, 0]
}

/// State root before, state root after, the sixteen call words (Lean `Weth9Cycle.txPorts`).
fn ports() -> Ports {
    Ports {
        state_in: (0..4).collect(),
        state_out: (4..8).collect(),
        public: (8..28).collect(),
        fixed: vec![],
    }
}

/// Fold `blocks` steps of `copies` transfers each into one receipt and decide it as a receiver.
fn fold(name: &str, wprg: &[u8], chain: &[u8], copies: usize, blocks: usize) {
    let bundle = WordCircuitBundle::from_lean_wprg_bytes(wprg).expect("Lean-emitted WPRG loads");
    let inputs = bundle.input_words;
    let program = Program::from_bundle(bundle, ports(), &[])
        .expect("the transaction circuit registers as a step program")
        .repeated(copies)
        .expect("applications to a step");
    // The same rows compute each application's trace from its input words.
    let rows = WordBundle::from_wprg_bytes(
        WordBundleSpec {
            name: format!("weth9_{name}"),
            pub_input_words: (0..28).collect(),
            sec_input_words: (28..inputs).collect(),
            pub_output_words: vec![],
            muls: vec![],
        },
        wprg,
    )
    .expect("Lean-emitted WPRG loads");

    let all = le_words(chain);
    let txs: Vec<&[u64]> = all.chunks_exact(inputs).collect();
    assert!(txs.len() >= copies * blocks);
    // Each transfer starts at the state root the previous one ends at.
    for pair in txs.windows(2) {
        assert_eq!(pair[0][4..8], pair[1][0..4]);
    }
    let first = txs[0][0..4].to_vec();

    let t = Instant::now();
    let cycle = Cycle::register(program.clone(), first.clone()).expect("register");
    eprintln!(
        "EVM_WETH9_CYCLE {name} | registered in {:?} | program {:?} | step key dimensions {:?} | free hash rows {} | free table bits {}",
        t.elapsed(),
        program.capacity(),
        cycle.dimensions(),
        cycle.free_hash_instances(),
        cycle.free_table_bits(),
    );

    let t = Instant::now();
    let mut receipt = cycle.leaf([1; 32]).expect("leaf");
    eprintln!("EVM_WETH9_CYCLE {name} | leaf in {:?}: {} bytes", t.elapsed(), receipt.len());
    let mut state = first.clone();
    let mut digest: Digest = program.leaf_digest(&first).expect("leaf digest");
    for b in 0..blocks {
        let block = &txs[b * copies..(b + 1) * copies];
        let t = Instant::now();
        let mut witness = Vec::with_capacity(program.witness_words());
        for tx in block {
            let (trace, _) = rows.evaluate(&tx[..28], &tx[28..]).expect("the transfer satisfies the rows");
            witness.extend_from_slice(&trace.words);
            digest = program.digest(digest, &tx[8..28], &tx[4..8]).expect("digest");
        }
        let witness_time = t.elapsed();
        program.check(&state, &witness).expect("the step's traces are in the registered relation");
        let t = Instant::now();
        receipt = cycle
            .advance(count(b as u64), &receipt, &witness, [b as u8 + 2; 32])
            .expect("advance");
        state = block[copies - 1][4..8].to_vec();
        eprintln!(
            "EVM_WETH9_CYCLE {name} | step {} of {copies} transfers: witness {:?}, proved in {:?}, receipt {} bytes, peak RSS {:.0} MiB",
            b + 1,
            witness_time,
            t.elapsed(),
            receipt.len(),
            dreggference_node::dsketch::peak_rss_bytes() as f64 / 1048576.0,
        );
    }
    drop(cycle);

    // A receiver that holds the program and the first state root.
    let receiver = Cycle::register(program.clone(), first).expect("register");
    let t = Instant::now();
    let accepted = receiver.verify(count(blocks as u64), &receipt).expect("the receipt is decided");
    let last = txs[copies * blocks - 1];
    eprintln!(
        "EVM_WETH9_CYCLE {name} | {} transfers in one receipt of {} bytes, decided in {:?}",
        copies * blocks,
        receipt.len(),
        t.elapsed(),
    );
    assert_eq!(accepted.state, last[4..8]);
    assert_eq!(accepted.public, last[8..28]);
    assert_eq!(accepted.digest, digest);
    // The receipt is for this many steps and no other.
    assert!(receiver.verify(count(blocks as u64 + 1), &receipt).is_err());
}

#[test]
fn weth9_transfers_fold_into_one_receipt() {
    fold(
        "fixture",
        include_bytes!("../artifacts/evm/weth9_tx_step.wprg"),
        include_bytes!("../artifacts/evm/weth9_tx_chain.in"),
        4,
        2,
    );
}

#[test]
#[ignore = "reads the mainnet-depth step program (about 24 MB) from EVM_WETH9_BIG_DIR"]
fn weth9_transfers_at_mainnet_depth_fold_into_one_receipt() {
    let dir = std::env::var("EVM_WETH9_BIG_DIR").expect("EVM_WETH9_BIG_DIR");
    let wprg = std::fs::read(format!("{dir}/weth9_deep_step.wprg")).expect("weth9_deep_step.wprg");
    let chain = std::fs::read(format!("{dir}/weth9_deep_chain.in")).expect("weth9_deep_chain.in");
    fold("mainnet_depth", &wprg, &chain, 4, 1);
}
