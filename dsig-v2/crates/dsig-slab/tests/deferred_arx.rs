//! Steps of the Lean-emitted one-block SHA-256 circuit (`descriptors/sha256_one_block.slcl`,
//! Lean `Dsig.Compiler.SlabArx.sha256OneBlock`), and of a circuit of five such compressions, proved
//! with their arx blocks deferred into one table proved once (`dsig_slab::deferred`, Lean
//! `Dsig.Compiler.SlabCallDefer.sat_of_calls`). A fresh receiver accepts; a changed link value,
//! table entry or port word is not accepted; the table holds exactly the blocks' capacities; the
//! proof's bytes decode to the proof, and a truncated or extended byte string does not decode. A
//! step with a packed (`arx2`) block is refused.
//!
//! The hiding form of the same block: the steps as members of one hiding batch
//! (`prove_slab_circuit_batch`), every member's arx instances in one `ArxCo` per program shared
//! by the batch and tied to the members' port words by wiring inside the one commitment.

use dsig_binfield::{BinExt, BinTarget};
use dsig_field::rng::XofRng;
use dsig_slab::arx::{ArxCo, ArxProgram};
use dsig_slab::deferred::{
    DeferredBlockProof, DeferredError, prove_deferred_block, prove_deferred_block_unchecked, table_instances,
    verify_deferred_block,
};
use dsig_binfield::BinZkProfile;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, SlabBatchItem, SlabBatchProof, prove_slab_circuit_batch, verify_slab_circuit_batch};

const SLCL: &[u8] = include_bytes!("../descriptors/sha256_one_block.slcl");
const SHA256_ARXP: &[u8] = include_bytes!("../descriptors/sha256_compress.arxp");
const TARGET: BinTarget = BinTarget::Everyday80;
const CONTEXT: &[u8] = b"dsig-slab/tests/deferred_arx";

const IV: [u64; 8] = [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19];
const ABC: [u64; 16] = [0x61626380, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x18];
/// FIPS 180-2 appendix B.1: `SHA-256("abc")`.
const DIGEST: [u64; 8] = [0xba7816bf, 0x8f01cfea, 0x414140de, 0x5dae2223, 0xb00361a3, 0x96177a9c, 0xb410ff61, 0xf20015ad];

fn circuit() -> LoadedSlabCircuit {
    LoadedSlabCircuit::from_slcl_bytes(SLCL).expect("sha256_one_block.slcl loads")
}

fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().unwrap())
}

/// `n` SHA-256 compressions in one circuit: the Lean-emitted one-block circuit with `32 n` words
/// and its one arx family of `n` instances at stride 32 (instance `r` reads words
/// `32 r .. 32 r + 24` and writes `32 r + 24 .. 32 r + 32`). Its public words stay instance 0's
/// outputs, words `24 .. 32`.
fn compressions(n: u32) -> LoadedSlabCircuit {
    let mut b = SLCL.to_vec();
    // `SLCL` magic and version, the `SLBC` part's length; in the part, `SLBC` magic, version, words.
    let slbc = u32_at(&b, 8) as usize;
    assert_eq!(u32_at(&b, 20), 32);
    b[20..24].copy_from_slice(&(32 * n).to_le_bytes());
    let mut at = 12 + slbc;
    assert_eq!(u32_at(&b, at), 1, "one call block");
    at += 4;
    at += 4 + u32_at(&b, at) as usize; // tag
    at += 4 + u32_at(&b, at) as usize; // program
    let ports = (u32_at(&b, at) + u32_at(&b, at + 4)) as usize;
    assert_eq!(u32_at(&b, at + 8), 1, "one family");
    at += 12;
    assert_eq!(u32_at(&b, at), 1, "one instance");
    b[at..at + 4].copy_from_slice(&n.to_le_bytes());
    at += 4;
    for q in 0..ports {
        assert_eq!(u32_at(&b, at + 8 * q) as usize, q);
        b[at + 8 * q + 4..at + 8 * q + 8].copy_from_slice(&32u32.to_le_bytes());
    }
    assert_eq!(at + 8 * ports, b.len());
    LoadedSlabCircuit::from_slcl_bytes(&b).expect("the derived circuit loads")
}

/// Step `s` on a circuit of `c.num_words() / 32` compressions: each the chaining value `IV` and a
/// message block that differs per step and instance (step 0's instance 0 is "abc"), written by
/// `fill_arx`. The public words are instance 0's outputs, words `24 .. 32`.
fn witness(c: &LoadedSlabCircuit, s: u64) -> Vec<u64> {
    let mut w = vec![0u64; c.num_words()];
    for r in 0..c.num_words() / 32 {
        let x = &mut w[32 * r..32 * r + 24];
        x[..8].copy_from_slice(&IV);
        x[8..].copy_from_slice(&ABC);
        x[9] = (s * 8 + r as u64).wrapping_mul(0x9e37_79b9) & 0xffff_ffff;
    }
    c.fill_arx(&mut w);
    w
}

struct Block {
    circuits: Vec<LoadedSlabCircuit>,
    witnesses: Vec<Vec<u64>>,
    pub_ios: Vec<Vec<u64>>,
}

/// One step per circuit.
fn block_of(circuits: Vec<LoadedSlabCircuit>) -> Block {
    let witnesses: Vec<Vec<u64>> = circuits.iter().enumerate().map(|(s, c)| witness(c, s as u64)).collect();
    let pub_ios: Vec<Vec<u64>> = witnesses.iter().map(|w| w[24..32].to_vec()).collect();
    Block { circuits, witnesses, pub_ios }
}

/// Three steps of the one-block circuit.
fn block() -> Block {
    let b = block_of((0..3).map(|_| circuit()).collect());
    assert_eq!(b.witnesses[0][24..32], DIGEST);
    b
}

/// Five compressions, one, five: blocks of capacity 6 (ranges 4 and 2), 2 and 6.
fn split_block() -> Block {
    block_of(vec![compressions(5), circuit(), compressions(5)])
}

impl Block {
    fn receiver(&self) -> Vec<(&LoadedSlabCircuit, &[u64])> {
        self.circuits.iter().zip(&self.pub_ios).map(|(c, io)| (c, io.as_slice())).collect()
    }

    fn circuit_refs(&self) -> Vec<&LoadedSlabCircuit> {
        self.circuits.iter().collect()
    }

    fn verify(&self, proof: &DeferredBlockProof) -> Result<(), DeferredError> {
        verify_deferred_block(&self.receiver(), CONTEXT, TARGET, dsig_binfield::Destination::Offchain, proof).map(|_| ())
    }
}

fn steps(b: &Block) -> Vec<(&LoadedSlabCircuit, &[u64], &[u64])> {
    b.circuits.iter().zip(&b.pub_ios).zip(&b.witnesses).map(|((c, io), w)| (c, io.as_slice(), w.as_slice())).collect()
}

#[test]
fn deferred_arx_block_of_three_sha256_steps_is_accepted() {
    let b = block();
    let (proof, times) = prove_deferred_block(&steps(&b), CONTEXT, TARGET, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([3; 32])).unwrap();
    assert_eq!(proof.mains.len(), 3);
    assert_eq!(proof.table.arx.len(), 1);
    // One range of two entries per step: the table is their sum.
    assert_eq!(table_instances(&b.circuit_refs()), vec![6]);
    // 24 input and 8 output ports per step, one range each.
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
    let mut other = block();
    other.pub_ios[1][3] ^= 1;
    assert!(other.verify(&proof).is_err());
    // Fewer steps than the proof has.
    let receiver = b.receiver();
    assert_eq!(verify_deferred_block(&receiver[..2], CONTEXT, TARGET, dsig_binfield::Destination::Offchain, &proof), Err(DeferredError::ProofShape));
}

/// Blocks of five compressions take ranges of 4 and 2 entries (`ArxCo::capacity(5) = 6`), the
/// one-compression block one of 2; the table holds exactly their sum, 14, in three parts
/// (8, 4, 2), and every range's link is checked in the part that holds it.
#[test]
fn deferred_arx_split_blocks_fill_an_exact_table() {
    let prog = ArxProgram::from_bytes(SHA256_ARXP).unwrap();
    assert_eq!(ArxCo::capacity(&prog, 5), 6);
    let b = split_block();
    assert_eq!(table_instances(&b.circuit_refs()), vec![6 + 2 + 6]);
    let (proof, _) = prove_deferred_block(&steps(&b), CONTEXT, TARGET, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([7; 32])).unwrap();
    assert_eq!(proof.mains.iter().map(|m| m.link.len()).collect::<Vec<_>>(), vec![64, 32, 64]);
    assert_eq!(b.verify(&proof), Ok(()));

    // A link value of the second range of step 2.
    let mut changed = proof.clone();
    changed.mains[2].link[40] ^= BinExt::ONE;
    assert!(b.verify(&changed).is_err());

    // Entries: step 0's range of 4 at 0, step 2's at 4, then the ranges of 2: step 0's at 8,
    // step 1's at 10, step 2's at 12 (its instance 4; entry 13 is padding), in the table's third
    // part.
    for entry in [1, 8, 12] {
        let mut edit = |p: usize, inputs: &mut [Vec<u64>]| {
            assert_eq!((p, inputs.len()), (0, 14));
            inputs[entry][3] ^= 1 << 11;
        };
        let proved = prove_deferred_block_unchecked(&steps(&b), CONTEXT, TARGET, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([8; 32]), &mut edit);
        if let Ok((proof, _)) = proved {
            assert!(b.verify(&proof).is_err(), "table entry {entry}");
        }
    }
}

/// The proof's bytes decode, against the steps' circuits, to the proof the receiver accepts; a
/// truncated or extended byte string, another version or another block's circuits do not decode.
#[test]
fn deferred_arx_proof_bytes_decode_to_the_proof() {
    let b = split_block();
    let (proof, _) = prove_deferred_block(&steps(&b), CONTEXT, TARGET, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([9; 32])).unwrap();
    let bytes = proof.to_bytes();
    assert_eq!(bytes.len(), proof.byte_len());
    let circuits = b.circuit_refs();
    let decoded = DeferredBlockProof::from_bytes(&bytes, &circuits).expect("decodes");
    assert_eq!(decoded, proof);
    assert_eq!(b.verify(&decoded), Ok(()));

    assert!(DeferredBlockProof::from_bytes(&bytes[..bytes.len() - 1], &circuits).is_none());
    assert!(DeferredBlockProof::from_bytes(&bytes[..bytes.len() - 8], &circuits).is_none());
    assert!(DeferredBlockProof::from_bytes(&[bytes.as_slice(), &[0]].concat(), &circuits).is_none());
    assert!(DeferredBlockProof::from_bytes(&[bytes.as_slice(), &[0; 8]].concat(), &circuits).is_none());
    let mut version = bytes.clone();
    version[8] ^= 2;
    assert!(DeferredBlockProof::from_bytes(&version, &circuits).is_none());
    // Three one-compression steps: another table and other link counts.
    let other = block();
    assert!(DeferredBlockProof::from_bytes(&bytes, &other.circuit_refs()).is_none());
    assert!(DeferredBlockProof::from_bytes(&bytes, &circuits[..2]).is_none());
}

#[test]
fn deferred_arx_changed_link_value_is_not_accepted() {
    let b = block();
    let (proof, _) = prove_deferred_block(&steps(&b), CONTEXT, TARGET, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([4; 32])).unwrap();
    for (step, q) in [(0, 0), (1, 30), (2, 31)] {
        let mut changed = proof.clone();
        changed.mains[step].link[q] ^= BinExt::ONE;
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
    let proved = prove_deferred_block_unchecked(&steps(&b), CONTEXT, TARGET, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([5; 32]), &mut edit);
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
    assert!(prove_deferred_block(&steps(&b), CONTEXT, TARGET, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([6; 32])).is_err());
    let proved = prove_deferred_block_unchecked(&steps(&b), CONTEXT, TARGET, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([6; 32]), &mut |_, _| {});
    if let Ok((proof, _)) = proved {
        assert!(b.verify(&proof).is_err());
    }
}

/// An `arx2` block (two values a port word, `descriptors/sha256_one_block_packed.slcl`) is proved
/// inline: the deferred link is stated for `arx` ports, so the prover refuses the step (the
/// receiver refuses it at the same check).
#[test]
fn deferred_arx_takes_no_packed_block() {
    let c = LoadedSlabCircuit::from_slcl_bytes(include_bytes!("../descriptors/sha256_one_block_packed.slcl")).unwrap();
    let pack = |v: &[u64]| -> Vec<u64> { v.chunks(2).map(|p| p[0] | (p[1] << 32)).collect() };
    let mut w = vec![0u64; c.num_words()];
    w[..4].copy_from_slice(&pack(&IV));
    w[4..12].copy_from_slice(&pack(&ABC));
    c.fill_arx(&mut w);
    let pub_io = pack(&DIGEST);
    assert_eq!(w[12..16], pub_io);
    let refused = |e: &DeferredError| matches!(e, DeferredError::Step(0, _));
    let proved = prove_deferred_block(&[(&c, &pub_io, &w)], CONTEXT, TARGET, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([5; 32]));
    assert!(proved.is_err_and(|e| refused(&e)));
}

/// The split block (five, one and five SHA-256 compressions) as one hiding batch: one `ArxCo` of
/// eleven instances for the three members, one arx proof; the batch verifies and its bytes decode
/// to it; a changed public word is not accepted; the prover refuses a member whose output word is
/// not the program's output.
#[test]
fn hiding_batch_shares_one_arx_coprocessor_across_steps() {
    let b = split_block();
    let items: Vec<SlabBatchItem<'_>> =
        b.circuits.iter().zip(&b.pub_ios).map(|(c, io)| SlabBatchItem { circuit: c, pub_io: io, context: CONTEXT }).collect();
    let witnesses: Vec<&[u64]> = b.witnesses.iter().map(Vec::as_slice).collect();
    let profile = BinZkProfile::Everyday80;
    let proof = prove_slab_circuit_batch(&items, &witnesses, profile, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([12; 32])).unwrap();
    assert_eq!(proof.arx_proofs.len(), 1);
    assert_eq!(verify_slab_circuit_batch(&items, profile, dsig_binfield::Destination::Offchain, &proof), Ok(()));
    assert_eq!(SlabBatchProof::from_wire_bytes(&proof.to_wire_bytes()), Ok(proof.clone()));
    let mut other = b.pub_ios.clone();
    other[1][0] ^= 1;
    let changed: Vec<SlabBatchItem<'_>> =
        b.circuits.iter().zip(&other).map(|(c, io)| SlabBatchItem { circuit: c, pub_io: io, context: CONTEXT }).collect();
    assert!(verify_slab_circuit_batch(&changed, profile, dsig_binfield::Destination::Offchain, &proof).is_err());

    let mut w = b.witnesses.clone();
    w[2][26] ^= 1 << 3;
    let ios: Vec<Vec<u64>> = w.iter().map(|w| w[24..32].to_vec()).collect();
    let items: Vec<SlabBatchItem<'_>> =
        b.circuits.iter().zip(&ios).map(|(c, io)| SlabBatchItem { circuit: c, pub_io: io, context: CONTEXT }).collect();
    let witnesses: Vec<&[u64]> = w.iter().map(Vec::as_slice).collect();
    assert!(prove_slab_circuit_batch(&items, &witnesses, profile, dsig_binfield::Destination::Offchain, &mut XofRng::from_seed([13; 32])).is_err());
}
