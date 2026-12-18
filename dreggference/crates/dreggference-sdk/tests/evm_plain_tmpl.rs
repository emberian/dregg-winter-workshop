//! Every plain value transfer of a recorded mainnet block as an instance of one fixed template
//! that touches no trie, proved together as one uniform row block.
//!
//! The template is `Dreggference.Evm.TxPlainTmpl.plainTmpl`: a plain transfer's arithmetic on
//! Prague's pricing over its 98 public words (the transaction's and the block's words, the call
//! data's zero and other bytes, and the sender's, recipient's and coinbase's nonce, balance and
//! code hash before and after). `lake exe emit-evm-plain-tmpl consensus/ethcap/mainnet/26651203
//! <dir>` (`dreggference/lean/Dreggference/Evm/TxPlainTmplMain.lean`) replays the block with
//! Jaune, takes every plain transfer in the template's case, writes the block's instances as
//! `TmplBlock.tmplCircuit plainTmpl count` (`artifacts/evm/plain_tmpl.slbc`: one SLBC v2 uniform
//! block of the template's AND rows, each instance's multiplication rows flat), every instance's
//! public words in turn (`.pub`) and the witness (`.wit`), which it solved from the public words
//! and checked against every row.
//!
//! `TmplBlock.tmpl_sat` gives each instance a witness of the template, and
//! `TxPlainTmpl.tmplStmt` / `tmplStmt_legacy` state what an accepted instance means: a
//! `BlockLog.TxStmt` on Jaune's `Transaction.run` whose reads are the published accounts before
//! and whose writes are the published accounts after, for the transaction with the published
//! words whose signature recovers to the published sender.
//!
//! The test checks the witness, proves and verifies the whole block of instances, and prints
//! proof bytes and times.

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit};
use panzk_zkvm::bundle::BinZkProfile;

const SLBC: &[u8] = include_bytes!("../artifacts/evm/plain_tmpl.slbc");
const PUB: &[u8] = include_bytes!("../artifacts/evm/plain_tmpl.pub");
const WIT: &[u8] = include_bytes!("../artifacts/evm/plain_tmpl.wit");

/// Public words per instance (`TxPlainTmpl` module docs).
const INSTANCE_PUB: usize = 98;

fn le_words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes")))
        .collect()
}

#[test]
fn plain_transfers_one_template_prove_and_verify() {
    let circuit = LoadedSlabCircuit::from_slbc_bytes(SLBC).expect("Lean-emitted SLBC loads");
    let pub_io = le_words(PUB);
    let witness = le_words(WIT);
    assert_eq!(circuit.pub_io_len(), pub_io.len());
    assert_eq!(pub_io.len() % INSTANCE_PUB, 0);
    let count = pub_io.len() / INSTANCE_PUB;
    assert_eq!(circuit.num_words(), witness.len());
    // Every instance's gas used is the call data floor, at least 21,000.
    for inst in pub_io.chunks_exact(INSTANCE_PUB) {
        assert!(inst[24] >= 21_000);
        assert_eq!(inst[25..28], [0, 0, 0]);
    }
    circuit.check_witness(&pub_io, &witness).expect("the emitted witness satisfies the circuit");

    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, &pub_io, &witness, b"evm-plain-tmpl", BinZkProfile::Everyday80,
        dsig_binfield::Destination::Offchain,
        &mut XofRng::from_seed([0x5c; 32]))
    .expect("prove");
    let prove_time = t.elapsed();
    let t = Instant::now();
    verify_slab_circuit(&circuit, &pub_io, b"evm-plain-tmpl", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).expect("verify");
    let verify_time = t.elapsed();

    // The proof is for these public words: another value of the first instance, or another
    // balance after of the last, is refused.
    for i in [0usize, pub_io.len() - 8] {
        let mut other = pub_io.clone();
        other[i] ^= 1;
        assert!(verify_slab_circuit(&circuit, &other, b"evm-plain-tmpl", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).is_err());
    }

    let rss = dreggference_node::dsketch::peak_rss_bytes();
    eprintln!(
        "EVM_PLAIN_TMPL block 26651203 | {} plain transfers | {} words {} rows, {} public words, SLBC {} B | proof {} B | prove {:.1} ms | verify {:.1} ms | peak RSS {:.0} MiB",
        count,
        circuit.num_words(),
        circuit.word_system().num_rows(),
        pub_io.len(),
        SLBC.len(),
        proof.byte_len(),
        prove_time.as_secs_f64() * 1e3,
        verify_time.as_secs_f64() * 1e3,
        rss as f64 / 1048576.0,
    );
}
