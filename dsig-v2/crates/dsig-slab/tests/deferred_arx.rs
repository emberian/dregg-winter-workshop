//! Three steps of the Lean-emitted one-block SHA-256 circuit (`descriptors/sha256_one_block.slcl`,
//! Lean `Dsig.Compiler.SlabArx.sha256OneBlock`) proved with their arx blocks deferred into one
//! table proved once (`dsig_slab::deferred`, Lean `Dsig.Compiler.SlabCallDefer.block_sat`).
//! A fresh receiver accepts; a changed link value, table entry or port word is not accepted.

use dsig_binfield::BinTarget;
use dsig_field::rng::XofRng;
use dsig_slab::deferred::{
    DeferredBlockProof, DeferredError, prove_deferred_block, prove_deferred_block_unchecked, verify_deferred_block,
};
use dsig_slab::slab_circuit::LoadedSlabCircuit;

const SLCL: &[u8] = include_bytes!("../descriptors/sha256_one_block.slcl");
const TARGET: BinTarget = BinTarget::Classical128;
const CONTEXT: &[u8] = b"dsig-slab/tests/deferred_arx";

const IV: [u64; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
const ABC: [u64; 16] = [0x61626380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x18];
/// FIPS 180-2 appendix B.1: `SHA-256("abc")`.
const DIGEST: [u64; 8] = [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad];

fn circuit() -> LoadedSlabCircuit {
    LoadedSlabCircuit::from_slcl_bytes(SLCL).expect("sha256_one_block.slcl loads")
}

/// Step `s`: the chaining value `IV`, a message block that differs per step (the first is "abc"),
/// and the compression written by `fill_arx`. The public words are the outputs, words `24 .. 32`.
fn witness(c: &LoadedSlabCircuit, s: u64) -> Vec<u64> {
    let mut w = vec![0u64; c.num_words()];
    w[..8].copy_from_slice(&IV);
    w[8..24].copy_from_slice(&ABC);
    w[9] = s.wrapping_mul(0x9e37_79b9) & 0xffff_ffff;
    c.fill_arx(&mut w);
    w
}

struct Block {
    circuit: LoadedSlabCircuit,
    witnesses: Vec<Vec<u64>>,
    pub_ios: Vec<Vec<u64>>,
}

fn block() -> Block {
    let circuit = circuit();
    let witnesses: Vec<Vec<u64>> = (0..3).map(|s| witness(&circuit, s)).collect();
    assert_eq!(witnesses[0][24..32], DIGEST);
    let pub_ios: Vec<Vec<u64>> = witnesses.iter().map(|w| w[24..32].to_vec()).collect();
    Block { circuit, witnesses, pub_ios }
}

impl Block {
    fn verify(&self, proof: &DeferredBlockProof) -> Result<(), DeferredError> {
        let steps: Vec<(&LoadedSlabCircuit, &[u64])> = self.pub_ios.iter().map(|io| (&self.circuit, io.as_slice())).collect();
        verify_deferred_block(&steps, CONTEXT, TARGET, proof).map(|_| ())
    }
}

fn steps(b: &Block) -> Vec<(&LoadedSlabCircuit, &[u64], &[u64])> {
    b.pub_ios.iter().zip(&b.witnesses).map(|(io, w)| (&b.circuit, io.as_slice(), w.as_slice())).collect()
}

#[test]
fn deferred_arx_block_of_three_sha256_steps_is_accepted() {
    let b = block();
    let (proof, times) = prove_deferred_block(&steps(&b), CONTEXT, TARGET, &mut XofRng::from_seed([3; 32])).unwrap();
    assert_eq!(proof.mains.len(), 3);
    assert_eq!(proof.table.arx.len(), 1);
    // 24 input and 8 output ports per step, one block each.
    assert!(proof.mains.iter().all(|m| m.link.len() == 32));
    assert_eq!(b.verify(&proof), Ok(()));
    println!(
        "three SHA-256 steps, one deferred table: table commit {:.1} ms, mains {:?} ms, table {:.1} ms; \
         mains {:?} B, table {} B, total {} B",
        times.table_commit_ms,
        times.mains_ms,
        times.table_ms,
        proof.mains.iter().map(|m| m.byte_len()).collect::<Vec<_>>(),
        proof.table.byte_len(),
        proof.byte_len(),
    );

    // Another step's public words are not what the block proves.
    let mut other = Block { circuit: circuit(), witnesses: b.witnesses.clone(), pub_ios: b.pub_ios.clone() };
    other.pub_ios[1][3] ^= 1;
    assert!(other.verify(&proof).is_err());
    // Fewer steps than the proof has.
    let two: Vec<(&LoadedSlabCircuit, &[u64])> = b.pub_ios[..2].iter().map(|io| (&b.circuit, io.as_slice())).collect();
    assert_eq!(verify_deferred_block(&two, CONTEXT, TARGET, &proof), Err(DeferredError::ProofShape));
}

#[test]
fn deferred_arx_changed_link_value_is_not_accepted() {
    let b = block();
    let (proof, _) = prove_deferred_block(&steps(&b), CONTEXT, TARGET, &mut XofRng::from_seed([4; 32])).unwrap();
    for (step, q) in [(0, 0), (1, 30), (2, 31)] {
        let mut changed = proof.clone();
        changed.mains[step].link[q] ^= dsig_binfield::BinExt::ONE;
        assert!(b.verify(&changed).is_err(), "link value {q} of step {step}");
    }
}

/// The table holds an honest run of another input for one entry of step 1: its ports are not the
/// step's, so the link's claims on the table are not true of it.
#[test]
fn deferred_arx_changed_table_entry_is_not_accepted() {
    let b = block();
    let mut seen = false;
    let mut edit = |p: usize, inputs: &mut [Vec<u64>]| {
        assert_eq!(p, 0);
        // Step 1's range: every range here has two entries, placed in step order.
        inputs[2][5] ^= 1 << 7;
        seen = true;
    };
    let proved = prove_deferred_block_unchecked(&steps(&b), CONTEXT, TARGET, &mut XofRng::from_seed([5; 32]), &mut edit);
    assert!(seen);
    if let Ok((proof, _)) = proved {
        assert!(b.verify(&proof).is_err());
    }
}

/// Step 2's output word 26 differs from SHA-256 of its inputs (its public words agree with the
/// changed word, so the circuit's own rows and wiring hold); the table holds the program's run,
/// so the link does not hold.
#[test]
fn deferred_arx_changed_port_word_is_not_accepted() {
    let mut b = block();
    b.witnesses[2][26] ^= 1 << 3;
    b.pub_ios[2] = b.witnesses[2][24..32].to_vec();
    assert!(prove_deferred_block(&steps(&b), CONTEXT, TARGET, &mut XofRng::from_seed([6; 32])).is_err());
    let proved = prove_deferred_block_unchecked(&steps(&b), CONTEXT, TARGET, &mut XofRng::from_seed([6; 32]), &mut |_, _| {});
    if let Ok((proof, _)) = proved {
        assert!(b.verify(&proof).is_err());
    }
}
