//! Four consecutive plain value transfers of a recorded mainnet block, each proved between two
//! Ethereum state roots as a receipt of its own. **Nothing is folded:** the receipts are four, and
//! this test compares the root that each ends in with the one that the next begins at.
//!
//! Block 26651203's longest stretch of consecutive transactions that `plainTxCircuit` covers is
//! the twelve transfers 260..271 (`emit-evm-plain` prints every run and what ends it). Each is
//! its own step program, `Dreggference.Evm.TxPlainCycle.plainStep S`, because each has its own
//! shape `S` (the three accounts' trie paths and the byte lengths of their fields): all 59
//! covered transfers of the block have distinct shapes. `emit-evm-plain <recording> <dir> 3 4`
//! writes the first four steps of that run: `plain_run_<j>.wprg` (the step program: the
//! circuit's rows with every Keccak-f[1600] permutation written out as rows, its 48 public and
//! its private inputs declared, the root after at word 4), `plain_run_<j>.in` (the input words)
//! and `plain_run.roots` (the state root before the run and after each step, from Jaune's
//! replay of the block, four little-endian words each). The emitter checked, for every step,
//! the hypotheses `TxCycle.Named` puts on it (the words name the transaction, its signature
//! recovers to the named sender, its gas limit fits the block).
//!
//! `TxPlainCycle.plain_transfers` states what a decided receipt over these steps means: Jaune's
//! fold of the transfers its words name, from every state held at the first root to a state
//! held only at the receipt's root (under `CycleSound.Residual`). That receipt needs one
//! registration with a Step key per shape; `Cycle::register` takes one program (cycle.rs
//! `Form`: a leaf and one Step key, or the four keys of a tree), so this test proves each step
//! as a one-step receipt of its own registration, started at the root the previous step ended
//! in, decides each, and checks the roots chain from the recorded root before the run to the
//! recorded root after its last written step. `TxCycle.receipt_one` states what each decided
//! receipt is (one `Meant` step from its registered root), and `TxCycle.run_chain` at
//! `meant_meaning` what the steps joined at their roots are: Jaune's fold of the transfers they
//! name.
//!
//! ```sh
//! DSIG_THREADS=4 RAYON_NUM_THREADS=4 cargo test --locked -p dreggference-sdk --test evm_plain_cycle plain_run -- --nocapture
//! ```

use dsig_sheetpan::transition::prefix::{Count, Cycle, Ports, Program};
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

fn artifact(name: &str) -> Vec<u8> {
    let path = format!("{}/artifacts/evm/{name}", env!("CARGO_MANIFEST_DIR"));
    std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all dregg/evm-plain)"))
}

/// State root before, state root after, the forty other public words (Lean
/// `TxPlainCycle.plainPorts`).
fn ports() -> Ports {
    Ports {
        state_in: (0..4).collect(),
        state_out: (4..8).collect(),
        public: (8..48).collect(),
        fixed: vec![],
    }
}

#[test]
fn plain_run_steps_are_decided_receipts_chaining_the_recorded_roots() {
    let roots = le_words(&artifact("plain_run.roots"));
    assert!(roots.len() >= 8 && roots.len() % 4 == 0);
    let steps = roots.len() / 4 - 1;
    let mut total_bytes = 0;
    for j in 0..steps {
        let wprg = artifact(&format!("plain_run_{j}.wprg"));
        let words = le_words(&artifact(&format!("plain_run_{j}.in")));
        let before = &roots[4 * j..4 * j + 4];
        let after = &roots[4 * j + 4..4 * j + 8];
        assert_eq!(&words[0..4], before, "step {j} starts at the recorded root");
        assert_eq!(&words[4..8], after, "step {j} ends at the recorded root");

        let bundle = WordCircuitBundle::from_lean_wprg_bytes(&wprg).expect("Lean-emitted WPRG loads");
        let inputs = bundle.input_words;
        assert_eq!(inputs, words.len());
        let program = Program::from_bundle(bundle, ports(), &[])
            .expect("the transfer circuit registers as a step program");
        let rows = WordBundle::from_wprg_bytes(
            WordBundleSpec {
                name: format!("plain_run_{j}"),
                pub_input_words: (0..48).collect(),
                sec_input_words: (48..inputs).collect(),
                pub_output_words: vec![],
                muls: vec![],
            },
            &wprg,
        )
        .expect("Lean-emitted WPRG loads");

        let t = Instant::now();
        let (trace, _) = rows
            .evaluate(&words[..48], &words[48..])
            .expect("the transfer satisfies the rows");
        let witness = trace.words;
        program
            .check(before, &witness)
            .expect("the trace is in the registered relation");
        let witness_time = t.elapsed();

        let t = Instant::now();
        let cycle = Cycle::register(program.clone(), before.to_vec()).expect("register");
        let register_time = t.elapsed();
        let t = Instant::now();
        let leaf = cycle.leaf([1; 32]).expect("leaf");
        let leaf_time = t.elapsed();
        let t = Instant::now();
        let receipt = cycle
            .advance(count(0), &leaf, &witness, [2; 32])
            .expect("advance");
        let prove_time = t.elapsed();

        // The registration is a function of the program and the first root: the receiver's.
        let t = Instant::now();
        let accepted = cycle.verify(count(1), &receipt).expect("the receipt is decided");
        let verify_time = t.elapsed();
        let digest = program
            .digest(program.leaf_digest(before).expect("leaf digest"), &words[8..48], after)
            .expect("digest");
        assert_eq!(accepted.state, after);
        assert_eq!(accepted.public, &words[8..48]);
        assert_eq!(accepted.digest, digest);
        assert!(cycle.verify(count(2), &receipt).is_err());
        total_bytes += receipt.len();
        eprintln!(
            "EVM_PLAIN_CYCLE step {j} | program {:?} | witness {:?} | registered {:?} | leaf {:?} | proved {:?} | receipt {} bytes | decided {:?} | peak RSS {:.0} MiB",
            program.capacity(),
            witness_time,
            register_time,
            leaf_time,
            prove_time,
            receipt.len(),
            verify_time,
            dreggference_node::dsketch::peak_rss_bytes() as f64 / 1048576.0,
        );
    }
    eprintln!("EVM_PLAIN_CYCLE {steps} consecutive transfers, {total_bytes} receipt bytes in all");
}
