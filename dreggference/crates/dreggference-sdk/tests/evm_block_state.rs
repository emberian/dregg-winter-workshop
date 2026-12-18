//! The state access of recorded mainnet block 26651203 as one circuit, proved between its
//! parent's state root and its own.
//!
//! The circuit is `Dreggference.Evm.BlockState.stateCircuit B` for the block's shape `B`: every
//! touched account's and slot's key computed from its words, every opened Merkle-Patricia node of
//! the state trie and of the touched storage tries before and after the block hashed by a node
//! template (`NodeTmpl.Tmpl`: a branch by its present children, an extension or a leaf by its
//! path's length), each template one uniform row block of its glue rows, and each template's
//! Keccak-f[1600] permutations one call family over all its instances (`keccak-f1600`). The
//! block's own rows tie the instances to each other and to the input words. Its eight public
//! words are the state root before and after.
//!
//! `lake exe emit-evm-block-state consensus/ethcap/mainnet/26651203 <dir>`
//! (`dreggference/lean/Dreggference/Evm/BlockStateEmit.lean`) rebuilds the tries from the
//! recorded nodes, replays the block with Jaune, evaluates `BlockS.ok`, solves the witness lane
//! by lane and checks every row and call, and writes `block_state.slcl`, `.pub` and `.wit`.
//!
//! `BlockState.state_proved` and `block_state` state what an accepted witness means: an access
//! log whose entries are the input words, opened under the public root before and closed with the
//! public root after, so Jaune's `Block.runBody` ends at the public root after (or Keccak-256 has
//! a collision); `BlockStateTable.block_state_table` with the read/write table.
//!
//! The test checks the witness, proves and verifies, checks that the proof is refused for another
//! root after, and prints proof bytes and times.

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit};
use panzk_zkvm::bundle::BinZkProfile;

/// The crate's directory as the run gives it (cargo sets it when it runs a test; a built test
/// binary run on another machine is given its tree's directory), so a binary built in one tree
/// reads the artifacts of the tree it runs in.
fn crate_dir() -> String {
    std::env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR names the dreggference-sdk directory")
}

fn artifact(name: &str) -> Vec<u8> {
    let path = format!("{}/artifacts/evm/{name}", crate_dir());
    std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run scripts/emit-all dregg/evm-block-state)"))
}

fn le_words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes")))
        .collect()
}

/// The state roots of the recorded headers (`block.json`, each header's RLP: the state root is
/// its fourth field, after the parent hash, the ommers hash and the coinbase).
fn header_state_roots() -> Vec<Vec<u64>> {
    let path = format!("{}/../../../consensus/ethcap/mainnet/26651203/block.json", crate_dir());
    let fx: serde_json::Value = serde_json::from_slice(&std::fs::read(&path).expect("recorded block")).expect("json");
    fx["headers"]
        .as_array()
        .expect("headers")
        .iter()
        .map(|h| {
            let b = hex::decode(h.as_str().expect("header hex").trim_start_matches("0x")).expect("hex");
            // list prefix 0xf9 + 2 length bytes; 0xa0 + 32; 0xa0 + 32; 0x94 + 20; 0xa0 + 32.
            assert_eq!((b[0], b[3], b[36], b[69], b[90]), (0xf9, 0xa0, 0xa0, 0x94, 0xa0));
            le_words(&b[91..123])
        })
        .collect()
}

#[test]
fn block_state_proves_and_verifies() {
    let slcl = artifact("block_state.slcl");
    let pub_io = le_words(&artifact("block_state.pub"));
    let witness = le_words(&artifact("block_state.wit"));
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&slcl).expect("Lean-emitted SLCL loads");
    assert_eq!(circuit.pub_io_len(), 8);
    assert_eq!(pub_io.len(), 8);
    assert_eq!(circuit.num_words(), witness.len());
    let roots = header_state_roots();
    assert!(roots.contains(&pub_io[..4].to_vec()), "the root before is a recorded header's state root");
    assert!(roots.contains(&pub_io[4..].to_vec()), "the root after is a recorded header's state root");
    circuit.check_witness(&pub_io, &witness).expect("the emitted witness satisfies the circuit with calls");

    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, &pub_io, &witness, b"evm-block-state", BinZkProfile::Everyday80,
        dsig_binfield::Destination::Offchain,
        &mut XofRng::from_seed([0x5d; 32]))
    .expect("prove");
    let prove_time = t.elapsed();
    let t = Instant::now();
    verify_slab_circuit(&circuit, &pub_io, b"evm-block-state", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).expect("verify");
    let verify_time = t.elapsed();

    // The proof is for these roots: another root after is refused.
    let mut other = pub_io.clone();
    other[4] ^= 1;
    assert!(verify_slab_circuit(&circuit, &other, b"evm-block-state", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).is_err());

    let rss = dreggference_node::dsketch::peak_rss_bytes();
    eprintln!(
        "EVM_BLOCK_STATE block 26651203 | {} words {} rows {} Keccak-f calls, SLCL {} B | proof {} B | prove {:.1} ms | verify {:.1} ms | peak RSS {:.0} MiB",
        circuit.num_words(),
        circuit.word_system().num_rows(),
        circuit.call_instances(),
        slcl.len(),
        proof.byte_len(),
        prove_time.as_secs_f64() * 1e3,
        verify_time.as_secs_f64() * 1e3,
        rss as f64 / 1048576.0,
    );
}
