//! One Ethereum light-client update per proof, on recorded mainnet data, with the slab prover.
//!
//! The circuit is `Dreggference.Finality.EthStep.stepCircuit dom 411392` for mainnet's
//! sync-committee domain from the Fulu fork, emitted by `eth-step-emit` (dreggference/lean,
//! `Dreggference.Finality.EthStepEmit`) as `eth_step.slcl`: the rows of one update and its 196
//! SHA-256 compressions as instances of `Sha256Arx.prog`. `stepCircuit_sound` says every
//! satisfying trace, with the aggregate claim its public words 34..57 publish, is an
//! `EthereumChain.Step` from the store in public words 0..33 to the store in 58..91.
//!
//! The bootstrap circuit `EthStep.bootCircuit` (`eth_boot.slcl`, `boot_sound`) opens the store a
//! light client starts from: its public words are the trusted block root (words 0..7) and the
//! opened store (58..91). `EthStep.receipt_of_traces` says a bootstrap trace and update traces,
//! each starting from the store the previous one ends in, are an `EthereumChain.Receipt`.
//!
//! The vectors hold every word of a witness, computed by the emitter from the six best updates of
//! mainnet periods 1934 to 1939 (`consensus/research/eth/mainnet-periods-1934-1939.json`) and the
//! rotation and finality updates of `consensus/research/eth/mainnet.json`, with the stores the
//! Lean light client (`EthereumCheck.stepCheck`) passes through; the emitter checked every row and
//! compression before writing. Their trailer is the 92 public words. This test checks the witness
//! here as well (the compressions recomputed by the Rust add-rotate-xor programs), proves and
//! verifies each update under `BinZkProfile::Everyday80` and `Standard128`, checks that each proof
//! binds the public words and its profile, and prints its bytes by part (the arx part is the 196
//! compressions). `DSIG_SLAB_TRACE=1` adds the prover time of each part.
//!
//! The circuits and vectors in `descriptors/eth_light/` are written by
//! `scripts/emit-all panzk/eth-light` (`eth-step-emit` in dreggference/lean over
//! `consensus/research/eth/mainnet-periods-1934-1939.json` and `mainnet.json`), with the blocked
//! program and its witnesses the cycle test (`eth_light_cycle.rs`) reads.
//!
//! ```sh
//! DSIG_THREADS=8 DSIG_SLAB_TRACE=1 cargo test --locked -p panzk-zkvm --test eth_light_step -- --nocapture
//! ```
use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabCircuitProof, prove_slab_circuit, verify_slab_circuit};
use std::time::Instant;

mod solana_vector;
use solana_vector::placed;

const CONTEXT: &[u8] = b"panzk-zkvm/tests/eth_light_step";

/// The recorded updates: the file stem and the number of updates the emitter wrote for it.
const UPDATES: [(&str, usize); 2] = [("mainnet-periods-1934-1939", 6), ("mainnet", 2)];

fn read(name: &str) -> Vec<u8> {
    std::fs::read(format!("{}/descriptors/eth_light/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap()
}

fn words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

/// The proof's bytes by part: the word-operation rows, the arx programs (the SHA-256
/// compressions), the multiplier and lookup coprocessors, other calls, the wiring and the opening
/// of the one committed table. They sum to `proof.byte_len()`.
fn parts(proof: &SlabCircuitProof) -> String {
    let and = proof.and_proof.inner().byte_len() + proof.and_proof.added_bytes();
    let arx: usize = proof.arx_proofs.iter().map(|p| p.inner().to_bytes().len() + p.added_bytes()).sum();
    let mul: usize = proof.mul_proofs.iter().map(|p| p.inner().byte_len() + p.added_bytes()).sum();
    let shout: usize = proof.shout_proofs.iter().map(|p| p.inner().byte_len() + p.added_bytes()).sum();
    let calls: usize = proof.call_proofs.iter().map(|p| p.byte_len()).sum();
    let wiring = proof.wiring_proof.inner().byte_len() + proof.wiring_proof.added_bytes();
    let opening = proof.opening.byte_len();
    assert_eq!(and + arx + mul + shout + calls + wiring + opening, proof.byte_len());
    format!(
        "word rows {and}, arx {arx} ({} programs), mul {mul}, lookup {shout}, calls {calls}, wiring {wiring}, opening {opening}",
        proof.arx_proofs.len()
    )
}

/// Check, prove and verify one circuit on one whole-witness vector under each profile; return its
/// public words.
fn prove(circuit: &LoadedSlabCircuit, name: &str, vec: &[u8], changed: &[usize], seed: u8) -> Vec<u64> {
    let (index, witness, trailer) = placed(vec);
    assert_eq!(index, (0..circuit.num_words()).collect::<Vec<_>>(), "{name}: a whole witness");
    let expected = words(trailer);
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    assert_eq!(io, expected, "{name}: the public words are the trailer");

    // The Rust add-rotate-xor programs compute the same compression outputs as the Lean emitter.
    let mut recomputed = witness.clone();
    circuit.fill_arx(&mut recomputed);
    assert_eq!(recomputed, witness, "{name}: compression outputs");
    circuit.check_witness(&io, &witness).unwrap();

    let plan = circuit.build_plan(&io).unwrap();
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let mut rng = XofRng::from_seed([seed; 32]);
        let t = Instant::now();
        let proof = prove_slab_circuit(circuit, &io, &witness, CONTEXT, profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        let prove_ms = t.elapsed().as_secs_f64() * 1e3;
        let t = Instant::now();
        verify_slab_circuit(circuit, &io, CONTEXT, profile, dsig_binfield::Destination::Offchain, &proof).unwrap();
        let verify_ms = t.elapsed().as_secs_f64() * 1e3;

        // The proof binds the public words and its profile.
        for &word in changed {
            let mut other = io.clone();
            other[word] ^= 1;
            assert!(
                verify_slab_circuit(circuit, &other, CONTEXT, profile, dsig_binfield::Destination::Offchain, &proof).is_err(),
                "{name}: public word {word} changed"
            );
        }
        let other = match profile {
            BinZkProfile::Everyday80 => BinZkProfile::Standard128,
            _ => BinZkProfile::Everyday80,
        };
        assert!(verify_slab_circuit(circuit, &io, CONTEXT, other, dsig_binfield::Destination::Offchain, &proof).is_err(), "{name}: {other:?}");

        println!(
            "{name}: {} words, {} rows, {} compression outputs, table 2^{} bits; {profile:?}: \
             prove {prove_ms:.1} ms, verify {verify_ms:.1} ms, proof {} B ({}; DSIG_THREADS {:?})",
            circuit.num_words(),
            circuit.word_system().num_rows(),
            circuit.arx_output_words().len(),
            plan.layout.bit_vars(),
            proof.byte_len(),
            parts(&proof),
            std::env::var("DSIG_THREADS").ok(),
        );
    }
    io
}

/// Each recording: its bootstrap, then each update from the store the previous one ends in.
#[test]
fn recorded_mainnet_bootstraps_and_updates_prove_one_by_one() {
    let boot = LoadedSlabCircuit::from_slcl_bytes(&read("eth_boot.slcl")).unwrap();
    let step = LoadedSlabCircuit::from_slcl_bytes(&read("eth_step.slcl")).unwrap();
    assert_eq!(boot.pub_io_words().len(), 8 + 34);
    assert_eq!(step.pub_io_words(), (0..92).collect::<Vec<_>>());
    let mut seed = 0xE0;
    for (stem, n) in UPDATES {
        // Changed: a word of the trusted root, the opened store's slot.
        let opened = prove(&boot, &format!("{stem} bootstrap"), &read(&format!("{stem}.boot.vec")), &[3, 8 + 8], seed);
        let mut store = opened[8..].to_vec();
        for k in 1..=n {
            seed += 1;
            // Changed: a word of the input store's finalized root, a participation bit of the
            // claim, the output store's slot.
            let io = prove(&step, &format!("{stem} update {k}"), &read(&format!("{stem}.{k}.vec")), &[3, 42, 58 + 8], seed);
            assert_eq!(io[..34], store[..], "{stem} update {k} starts from the store before it");
            println!("{stem} update {k}: slot {} -> {}", io[8], io[58 + 8]);
            store = io[58..].to_vec();
        }
        seed += 1;
    }
}
