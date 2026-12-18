//! A Uniswap v3 swap from a recorded mainnet block, proved as one word circuit lowered from the
//! logic lifted out of the pool's deployed bytecode.
//!
//! The circuit is `Dreggference.Evm.Sym.lowerPath (specOf cs t)` for the path the pool
//! 0x88e6A0c2dDD26FEEb64F039a2c41296FcB3f5640 (USDC/WETH 0.05%) took in transaction 15 of block
//! 26651203, lifted along its own run from the frame's first instruction to its end (4,269
//! instructions, 39,833 gas): `lake exe emit-evm-path consensus/ethcap/mainnet/26651203 15
//! 0x88e6a0c2ddd26feeb64f039a2c41296fcb3f5640 <dir>`
//! (`dreggference/lean/Dreggference/Evm/PathEmitMain.lean`) writes its key
//! (`Sym.keyOf`, what `pathKey` is for a plan) as `artifacts/evm/path_15_0x88e6a0c2.slcl`: the
//! Keccak-f permutation as one `keccak-f1600` coprocessor call (`KeccakCall.liftKeccak`), then
//! linear elimination (`Dsig.Compiler.SlabLinElim.elimCompact`: every word a row defines linearly
//! substituted into its readers); `PathEmit.key_path_sat` carries an accepted witness back to the
//! path circuit. With it go its public words (`.pub`: the path's atoms, the
//! storage keys and words it reads at entry, and its outputs, each four little-endian limbs) and
//! its witness (`.wit`), which the emitter computed by evaluating the path's expressions in the
//! recorded run's environment, solving the circuit's words from them (`SlabSolve.solve`, with the
//! quotient and remainder of each division as hints) and checking every row
//! (`SlabSolve.checkB_sat`).
//!
//! `LowerPath.lowerPath_sound` states what an accepted proof means: for every environment whose
//! atoms are the published atom words, whose storage holds the published words at the published
//! keys, and whose guard-defined observations are their definitions' values, every checked
//! condition of the path holds, the published keys are the keys the path reads and the published
//! outputs are the path's writes and returned words.
//!
//! The test checks the witness against the loaded circuit (its rows and its call), proves it with
//! the slab prover (AND rows, 64x64 multiplication rows, the Keccak-f call), verifies the proof,
//! and prints proof bytes and times.

use std::time::Instant;

use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{prove_slab_circuit, verify_slab_circuit, LoadedSlabCircuit};
use panzk_zkvm::bundle::BinZkProfile;

const SLCL: &[u8] = include_bytes!("../artifacts/evm/path_15_0x88e6a0c2.slcl");
const PUB: &[u8] = include_bytes!("../artifacts/evm/path_15_0x88e6a0c2.pub");
const WIT: &[u8] = include_bytes!("../artifacts/evm/path_15_0x88e6a0c2.wit");

fn le_words(bytes: &[u8]) -> Vec<u64> {
    bytes
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().expect("8 bytes")))
        .collect()
}

#[test]
fn uniswap_v3_swap_proves_and_verifies() {
    let circuit = LoadedSlabCircuit::from_slcl_bytes(SLCL).expect("Lean-emitted SLCL loads");
    let pub_io = le_words(PUB);
    let witness = le_words(WIT);
    assert_eq!(circuit.pub_io_len(), pub_io.len());
    assert_eq!(circuit.num_words(), witness.len());
    circuit.check_witness(&pub_io, &witness).expect("the emitted witness satisfies the circuit");

    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, &pub_io, &witness, b"evm-uniswap-v3-swap",
        BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([0x5b; 32]))
    .expect("prove");
    let prove_time = t.elapsed();
    let t = Instant::now();
    verify_slab_circuit(&circuit, &pub_io, b"evm-uniswap-v3-swap", BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof)
        .expect("verify");
    let verify_time = t.elapsed();

    // The proof is for these public words: another atom word or another output word is refused.
    for i in [0usize, pub_io.len() - 1] {
        let mut other = pub_io.clone();
        other[i] ^= 1;
        assert!(verify_slab_circuit(&circuit, &other, b"evm-uniswap-v3-swap", BinZkProfile::Everyday80,
            dsig_binfield::Destination::Offchain,
            &proof).is_err());
    }

    let rss = dreggference_node::dsketch::peak_rss_bytes();
    eprintln!(
        "EVM_UNISWAP_V3_SWAP block 26651203 tx 15 | {} words {} rows, {} public words, SLCL {} B | proof {} B | prove {:.1} ms | verify {:.1} ms | peak RSS {:.0} MiB",
        circuit.num_words(),
        circuit.word_system().num_rows(),
        pub_io.len(),
        SLCL.len(),
        proof.byte_len(),
        prove_time.as_secs_f64() * 1e3,
        verify_time.as_secs_f64() * 1e3,
        rss as f64 / 1048576.0,
    );
}
