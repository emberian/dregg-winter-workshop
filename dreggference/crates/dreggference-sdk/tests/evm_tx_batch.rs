//! Every code-running frame of transaction 15 of recorded mainnet block 26651203 (a Uniswap v3
//! swap through a router: 89 frames, 47 path templates) proved as members of one batch, under one
//! commitment and one opening, so the batch's marginal cost per member and per row can be read
//! off batches of growing size.
//!
//! `lake exe emit-evm-tx consensus/ethcap/mainnet/26651203 15 <dir>`
//! (`dreggference/lean/Dreggference/Evm/TxEmitMain.lean`) replays the block with Jaune and writes,
//! for every frame that runs code, its path's row circuit (`lowerPath` of the frame's plan, its
//! Keccak-f permutations as AND rows: a batch member runs no call blocks) as `tx15_f<frame>.slbc`,
//! its public words (`.pub`) and the witness it solved from them and checked against every row
//! (`.wit`). The emitter also checks every call record parent to child and that the root frame,
//! linked through its children's records, ends as Jaune's run does.
//!
//! The test checks every witness, then proves and verifies the batches of the first 1, 2, 4, ...
//! frames and of all of them, and prints for each its members, rows, words, proof bytes (members',
//! wiring and opening) and times: the line `EVM_TX_BATCH`.

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{
    prove_slab_circuit_batch, verify_slab_circuit_batch, LoadedSlabCircuit, SlabBatchItem, SlabBatchMemberProof,
};
use panzk_zkvm::bundle::BinZkProfile;

const TX: usize = 15;

/// The crate's directory as the run gives it (a built test binary run on another machine is
/// given its tree's directory), so the binary reads the artifacts of the tree it runs in.
fn crate_dir() -> String {
    std::env::var("CARGO_MANIFEST_DIR").expect("CARGO_MANIFEST_DIR names the dreggference-sdk directory")
}

fn le_words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes")))
        .collect()
}

struct Frame {
    frame: usize,
    circuit: LoadedSlabCircuit,
    pub_io: Vec<u64>,
    witness: Vec<u64>,
    context: Vec<u8>,
}

/// Every frame the emitter wrote, in frame order.
fn frames() -> Vec<Frame> {
    let dir = format!("{}/artifacts/evm/tx{TX}", crate_dir());
    let read = |path: String| std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (run scripts/emit-all dregg/evm-tx15)"));
    let prefix = format!("tx{TX}_f");
    let mut numbers: Vec<usize> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("{dir}: {e} (run scripts/emit-all dregg/evm-tx15)"))
        .filter_map(|e| {
            let name = e.expect("directory entry").file_name().into_string().ok()?;
            name.strip_prefix(&prefix)?.strip_suffix(".slbc")?.parse().ok()
        })
        .collect();
    numbers.sort_unstable();
    numbers
        .into_iter()
        .map(|frame| {
            let base = format!("{dir}/{prefix}{frame}");
            let circuit = LoadedSlabCircuit::from_slbc_bytes(&read(format!("{base}.slbc"))).expect("Lean-emitted SLBC loads");
            Frame {
                frame,
                circuit,
                pub_io: le_words(&read(format!("{base}.pub"))),
                witness: le_words(&read(format!("{base}.wit"))),
                context: format!("evm-tx-{TX}-frame-{frame}").into_bytes(),
            }
        })
        .collect()
}

#[test]
fn tx15_frames_prove_as_one_batch() {
    let frames = frames();
    assert_eq!(frames.len(), 89, "transaction 15 runs code in 89 frames");
    for f in &frames {
        assert_eq!(f.circuit.pub_io_len(), f.pub_io.len(), "frame {}", f.frame);
        assert_eq!(f.circuit.num_words(), f.witness.len(), "frame {}", f.frame);
        f.circuit.check_witness(&f.pub_io, &f.witness).unwrap_or_else(|e| panic!("frame {}: {e:?}", f.frame));
    }

    let mut sizes: Vec<usize> = (0..).map(|i| 1usize << i).take_while(|&n| n < frames.len()).collect();
    sizes.push(frames.len());
    for n in sizes {
        let members = &frames[..n];
        let items: Vec<SlabBatchItem<'_>> = members
            .iter()
            .map(|f| SlabBatchItem { circuit: &f.circuit, pub_io: &f.pub_io, context: &f.context })
            .collect();
        let witnesses: Vec<&[u64]> = members.iter().map(|f| f.witness.as_slice()).collect();

        let t = Instant::now();
        let proof = prove_slab_circuit_batch(&items, &witnesses, BinZkProfile::Everyday80,
            dsig_binfield::Destination::Offchain,
            &mut XofRng::from_seed([0x5e; 32]))
        .expect("prove");
        let prove_time = t.elapsed();
        let t = Instant::now();
        verify_slab_circuit_batch(&items, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).expect("verify");
        let verify_time = t.elapsed();

        // The proof is for these public words: another first public word of the last member that
        // has public words is refused (a frame may publish none).
        let last = (0..n).rev().find(|&j| !members[j].pub_io.is_empty()).expect("a member with public words");
        let mut other = members[last].pub_io.clone();
        other[0] ^= 1;
        let mut changed = items.clone();
        changed[last].pub_io = &other;
        assert!(verify_slab_circuit_batch(&changed, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).is_err());

        let rows: usize = members.iter().map(|f| f.circuit.word_system().num_rows()).sum();
        let words: usize = members.iter().map(|f| f.circuit.num_words()).sum();
        let pub_words: usize = members.iter().map(|f| f.pub_io.len()).sum();
        let mul_rows: usize = members.iter().map(|f| f.circuit.word_and_mul_rows().map_or(0, <[_]>::len)).sum();
        let member_bytes: usize = proof.members.iter().map(SlabBatchMemberProof::byte_len).sum();
        let opening_bytes = proof.opening.byte_len();
        let rss = dreggference_node::dsketch::peak_rss_bytes();
        eprintln!(
            "EVM_TX_BATCH block 26651203 tx {TX} | {n} members, {rows} rows, {mul_rows} mul rows, {words} words, {pub_words} public words | proof {} B (members {member_bytes}, opening {opening_bytes}, wiring and arx {}) | prove {:.1} ms | verify {:.1} ms | peak RSS {:.0} MiB",
            proof.byte_len(),
            proof.byte_len() - member_bytes - opening_bytes,
            prove_time.as_secs_f64() * 1e3,
            verify_time.as_secs_f64() * 1e3,
            rss as f64 / 1048576.0,
        );
    }
}
