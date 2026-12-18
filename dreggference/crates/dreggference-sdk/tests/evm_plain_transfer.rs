//! Plain value transfers of a recorded mainnet block, each proved as one circuit between two
//! Ethereum state roots.
//!
//! The circuits are `Dreggference.Evm.TxPlainCircuit.plainTxCircuit`, emitted by
//! `lake exe emit-evm-plain consensus/ethcap/mainnet/26651203 <dir>`
//! (`dreggference/lean/Dreggference/Evm/TxPlainEmit.lean`) as `artifacts/evm/plain_<index>.*`:
//! the circuit with every Keccak permutation a coprocessor call (`.slcl`), its definitions
//! (`.run`), its 48 public words (`.pub`: the state root before and after the transaction, the
//! sender, recipient and coinbase, the value, the fee cap, the priority fee, the base fee, the
//! nonce, the gas limit and the gas used, each as four little-endian limbs) and its private
//! inputs (`.sec`: the roots between the three account updates, the three accounts' fields and
//! the child digests along their paths). The emitter rebuilt the block's state trie from the
//! recording, replayed the block with Jaune, checked that each transfer's three updates give the
//! trie after Jaune's run of it, and that the trie after the block has header N's state root.
//!
//! `TxPlainCircuit.plain_root` (EIP-1559) and `plain_root_legacy` state what an accepted proof
//! means: for every Jaune state held by a trie with the root before and every transaction with
//! the published words whose signature recovers to the published sender, `Transaction.run` succeeds with 21,000 gas and
//! every trie holding the state after it has the root after, or Keccak-256 has a collision.
//!
//! plain_40 pays an account that did not exist (its leaf is inserted under a branch); plain_46 is
//! a legacy transaction. The test proves and verifies each transfer and prints proof bytes, witness, prove and verify
//! time.

use std::time::Instant;

use panzk_zkvm::bundle::BinZkProfile;

fn le_words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes")))
        .collect()
}

struct Plain {
    name: &'static str,
    slcl: &'static [u8],
    run: &'static [u8],
    public: &'static [u8],
    private: &'static [u8],
}

macro_rules! plain {
    ($name:literal) => {
        Plain {
            name: $name,
            slcl: include_bytes!(concat!("../artifacts/evm/", $name, ".slcl")),
            run: include_bytes!(concat!("../artifacts/evm/", $name, ".run")),
            public: include_bytes!(concat!("../artifacts/evm/", $name, ".pub")),
            private: include_bytes!(concat!("../artifacts/evm/", $name, ".sec")),
        }
    };
}

fn prove_one(p: &Plain) -> (usize, f64, f64) {
    use dsig_field::rng::XofRng;
    use dsig_slab::slab_circuit::{prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit};

    let circuit = LoadedSlabCircuit::from_slcl_bytes(p.slcl).expect("Lean-emitted SLCL loads");
    let pub_io = le_words(p.public);
    let sec = le_words(p.private);
    assert_eq!(pub_io.len(), 48);
    assert_eq!(circuit.pub_io_len(), 48);
    // Gas used is 21,000; the gas limit is at least that.
    assert_eq!(pub_io[44..48], [21_000, 0, 0, 0]);
    assert!(pub_io[40] >= 21_000);
    let t = Instant::now();
    let witness = circuit.run(p.run, &[pub_io.as_slice(), sec.as_slice()].concat()).expect("the definitions run");
    let witness_time = t.elapsed();
    circuit.check_witness(&pub_io, &witness).expect("the computed witness satisfies the circuit");

    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, &pub_io, &witness, b"evm-plain", BinZkProfile::Everyday80,
        dsig_binfield::Destination::Offchain,
        &mut XofRng::from_seed([0x5a; 32]))
    .expect("prove");
    let prove_time = t.elapsed();
    let t = Instant::now();
    verify_slab_circuit(&circuit, &pub_io, b"evm-plain", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).expect("verify");
    let verify_time = t.elapsed();

    // Another root after, or another value, is refused by the verifier for this proof.
    for i in [4usize, 20] {
        let mut other = pub_io.clone();
        other[i] ^= 1;
        assert!(verify_slab_circuit(&circuit, &other, b"evm-plain", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).is_err());
    }

    let bytes = proof.byte_len();
    let rss = dreggference_node::dsketch::peak_rss_bytes();
    eprintln!(
        "EVM_PLAIN_TRANSFER {} | {} words {} rows {} Keccak calls, SLCL {} B | witness {:.1} ms | proof {} B | prove {:.1} ms | verify {:.1} ms | peak RSS {:.0} MiB",
        p.name,
        circuit.num_words(),
        circuit.word_system().num_rows(),
        circuit.call_instances(),
        p.slcl.len(),
        witness_time.as_secs_f64() * 1e3,
        bytes,
        prove_time.as_secs_f64() * 1e3,
        verify_time.as_secs_f64() * 1e3,
        rss as f64 / 1048576.0,
    );
    (bytes, prove_time.as_secs_f64() * 1e3, verify_time.as_secs_f64() * 1e3)
}

#[test]
fn mainnet_plain_transfers_prove_and_verify() {
    let all = [plain!("plain_24"), plain!("plain_34"), plain!("plain_35"), plain!("plain_40"), plain!("plain_46")];
    let (mut bytes, mut prove, mut verify) = (0usize, 0f64, 0f64);
    for p in &all {
        let (b, pt, vt) = prove_one(p);
        bytes += b;
        prove += pt;
        verify += vt;
    }
    eprintln!(
        "EVM_PLAIN_TRANSFERS block 26651203 | {} transfers | proofs {} B | prove {:.1} ms | verify {:.1} ms",
        all.len(),
        bytes,
        prove,
        verify,
    );
}
