//! The Accounts Lattice Hash of one account image, proved on the slab prover.
//!
//! The circuit is `PanZk.Solana.LatticeSlab.termCircuit 174`, emitted by
//! `solana-consensus-emit` (`solana-lift/lean/SolanaLift/Consensus/Emit.lean`) as `descriptors/solana_lattice_term_174.slcl`:
//! AND rows for the constants, the image mask and the accumulation, and one add-rotate-xor block
//! running its 34 BLAKE3 compressions as instances of `Blake3Arx.prog`. `termCircuit_sound` says
//! that every satisfying trace adds the BLAKE3-XOF lattice hash of the 174-byte image its image
//! words hold to the 1024 public input coordinates, giving the 1024 public output coordinates
//! (low 16 bits of each word).
//!
//! The vector `descriptors/solana_lattice_term_174.vec` comes from a captured bank of a private
//! Agave 4.5.0 chain (`consensus/agave/changes.json.gz`, `fill.json`): the image is the funded
//! order's outcome marker created in that bank (101 data bytes), the input coordinates are the
//! bank's parent lattice vector, and the expected output coordinates were computed by the runtime
//! specification's BLAKE3 (`Svm.Crypto.Blake3.hashXof`). The witness is solved from the vector (`solve`: the rows by
//! `CompiledWordWitness`, the compressions by running their programs), so this test checks that
//! the circuit is satisfiable on real data, that the trace it determines carries the
//! specification's result, and how much the proof costs.
//!
//! The second test proves the bank hash (`PanZk.Solana.BankSlab.bankCircuit`, `bankCircuit_sound`:
//! SHA-256 of the inner hash and the lattice vector, 35 compressions as instances of
//! `Sha256Arx.prog`) of the same bank. Its vector holds the
//! bank's child lattice vector, which the emitter computed from all 20 changed images with the
//! runtime specification's BLAKE3 and accepted only because the bank hash of it equals the
//! bank hash Agave froze; the test checks the circuit's output against that frozen hash.
//!
//! ```sh
//! DSIG_THREADS=4 cargo test --locked -p panzk-zkvm --test solana_lattice_term -- --nocapture
//! ```
use dsig_binfield::BinZkProfile;
use dsig_field::rng::XofRng;
use dsig_slab::slab_circuit::{LoadedSlabCircuit, prove_slab_circuit, verify_slab_circuit};
use panzk_zkvm::simd_jit::CompiledWordWitness;
use std::time::Instant;

const SLCL: &[u8] = include_bytes!("../descriptors/solana_lattice_term_174.slcl");
const VEC: &[u8] = include_bytes!("../descriptors/solana_lattice_term_174.vec");
const BANK_SLCL: &[u8] = include_bytes!("../descriptors/solana_bank_hash.slcl");
const BANK_VEC: &[u8] = include_bytes!("../descriptors/solana_bank_hash.vec");
/// The same words for a block the Svm runtime model replayed: the Firedancer block fixture
/// `rent_sysvar_topup_slot_history_2` (firedancer-io/test-vectors at b69ffda, slot 57,548,256, 27
/// changed accounts), exported by `svm-test bankchange` only because Svm's bank hash is the one
/// Firedancer recorded, and read by `solana-consensus-emit OUT replay FILE`
/// (`SolanaLift.Consensus.Block`), which checked that the 54 account images take the parent
/// lattice hash to Svm's.
const REPLAYED_BANK_VEC: &[u8] = include_bytes!("../descriptors/solana_bank_hash_replayed.vec");
const CONTEXT: &[u8] = b"panzk-zkvm/tests/solana_lattice_term";

mod solana_vector;
use solana_vector::placed;

/// The witness of `circuit` from the words `index` holding `values`. No AND row defines a
/// compression's output words, so the row solver takes them as inputs: a first pass with them at
/// zero fixes every word the compressions read (constants, image and message words; the
/// instances are in dependency order, so a chained input is written before it is read), `fill_arx`
/// runs the compressions, and a second pass solves the rows that read their outputs.
fn solve(circuit: &LoadedSlabCircuit, index: &[usize], values: &[u64]) -> Vec<u64> {
    let arx = circuit.arx_output_words();
    let mut all = index.to_vec();
    all.extend(&arx);
    let mut vals = values.to_vec();
    vals.resize(all.len(), 0);
    let solver = CompiledWordWitness::compile(circuit.word_system(), &all).unwrap();
    let mut witness = solver.eval_1_vec(&vals);
    witness.truncate(circuit.num_words());
    circuit.fill_arx(&mut witness);
    for (k, &i) in arx.iter().enumerate() {
        vals[index.len() + k] = witness[i];
    }
    let mut witness = solver.eval_1_vec(&vals);
    witness.truncate(circuit.num_words());
    witness
}

/// Solve, check, prove and verify one lattice-term circuit on its vector; print the costs.
fn prove_term(name: &str, slcl: &[u8], vec: &[u8], seed: u8) {
    let circuit = LoadedSlabCircuit::from_slcl_bytes(slcl).unwrap();
    let (index, values, coordinates) = placed(vec);
    let coordinates: Vec<u64> =
        coordinates.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect();
    assert_eq!(coordinates.len(), 2048);
    let (before, after) = coordinates.split_at(1024);

    let t = Instant::now();
    let witness = solve(&circuit, &index, &values);
    let solve_ms = t.elapsed().as_secs_f64() * 1e3;

    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    assert_eq!(io.len(), 2048);
    for i in 0..1024 {
        assert_eq!(io[i] & 0xffff, before[i], "input coordinate {i}");
        assert_eq!(io[1024 + i] & 0xffff, after[i], "output coordinate {i}");
    }
    circuit.check_witness(&io, &witness).unwrap();

    let profile = BinZkProfile::Everyday80;
    let mut rng = XofRng::from_seed([seed; 32]);
    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, profile, &mut rng).unwrap();
    let prove_ms = t.elapsed().as_secs_f64() * 1e3;
    let t = Instant::now();
    verify_slab_circuit(&circuit, &io, CONTEXT, profile, &proof).unwrap();
    let verify_ms = t.elapsed().as_secs_f64() * 1e3;

    // The proof binds the public coordinates: the same proof under a different claimed output
    // coordinate does not verify.
    let mut other = io.clone();
    other[1024 + 7] ^= 1;
    assert!(verify_slab_circuit(&circuit, &other, CONTEXT, profile, &proof).is_err());

    let plan = circuit.build_plan(&io).unwrap();
    println!(
        "lattice term, {name}: {} words, {} rows, {} compression outputs, table 2^{} bits; \
         witness {solve_ms:.1} ms, prove {prove_ms:.1} ms, verify {verify_ms:.1} ms, proof {} B \
         (Everyday80, threads {:?}, DSIG_THREADS {:?})",
        circuit.num_words(),
        circuit.word_system().num_rows(),
        circuit.arx_output_words().len(),
        plan.layout.bit_vars(),
        proof.byte_len(),
        std::thread::available_parallelism().map(|n| n.get()).ok(),
        std::env::var("DSIG_THREADS").ok(),
    );
}

#[test]
fn marker_image_lattice_term_proves_on_a_captured_bank() {
    prove_term("174-byte image (34 BLAKE3 compressions)", SLCL, VEC, 0x5A);
}

/// The bank's SlotHistory image, 131,170 bytes: 129 chunks, 2,209 compressions. Its circuit is not
/// committed: `solana-consensus-emit DIR CHANGES_JSON bank` (solana-lift/lean) writes
/// `DIR/solana_lattice_term_131170.{slcl,vec}`.
#[test]
#[ignore = "needs SOLANA_TERM_DIR holding the emitted 131,170-byte term circuit"]
fn slot_history_image_lattice_term_proves() {
    let dir = std::env::var("SOLANA_TERM_DIR").expect("SOLANA_TERM_DIR");
    let slcl = std::fs::read(format!("{dir}/solana_lattice_term_131170.slcl")).unwrap();
    let vec = std::fs::read(format!("{dir}/solana_lattice_term_131170.vec")).unwrap();
    prove_term("131,170-byte SlotHistory image (2,209 BLAKE3 compressions)", &slcl, &vec, 0x5B);
}

/// Solve, check, prove and verify the bank-hash circuit on one bank's vector; its output must be
/// the bank hash the vector's source recorded.
fn prove_bank_hash(name: &str, vec: &[u8], seed: u8) {
    let circuit = LoadedSlabCircuit::from_slcl_bytes(BANK_SLCL).unwrap();
    let (index, values, frozen) = placed(vec);
    let frozen: [u8; 32] = frozen.try_into().unwrap();

    let witness = solve(&circuit, &index, &values);
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    let digest: Vec<u8> = io[io.len() - 8..].iter().flat_map(|&x| (x as u32).to_be_bytes()).collect();
    assert_eq!(digest, frozen, "circuit output is the recorded bank hash");
    circuit.check_witness(&io, &witness).unwrap();

    let profile = BinZkProfile::Everyday80;
    let mut rng = XofRng::from_seed([seed; 32]);
    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, profile, &mut rng).unwrap();
    let prove_ms = t.elapsed().as_secs_f64() * 1e3;
    let t = Instant::now();
    verify_slab_circuit(&circuit, &io, CONTEXT, profile, &proof).unwrap();
    let verify_ms = t.elapsed().as_secs_f64() * 1e3;
    let mut other = io.clone();
    let last = other.len() - 1;
    other[last] ^= 1;
    assert!(verify_slab_circuit(&circuit, &other, CONTEXT, profile, &proof).is_err());
    let plan = circuit.build_plan(&io).unwrap();
    println!(
        "bank hash, {name} (35 SHA-256 compressions, 2048 byte links): {} words, {} rows, table 2^{} bits; \
         prove {prove_ms:.1} ms, verify {verify_ms:.1} ms, proof {} B",
        circuit.num_words(),
        circuit.word_system().num_rows(),
        plan.layout.bit_vars(),
        proof.byte_len(),
    );
}

#[test]
fn bank_hash_proves_agaves_frozen_bank_hash() {
    prove_bank_hash("captured Agave bank", BANK_VEC, 0xB4);
}

#[test]
fn bank_hash_proves_a_block_replayed_by_svm() {
    prove_bank_hash("Firedancer block fixture at slot 57,548,256", REPLAYED_BANK_VEC, 0xB6);
}

/// The whole bank: `PanZk.Solana.BankStep.stepCircuit` of the `fill.json` bank's change table (11
/// changes, 20 images including both 131,170-byte SlotHistory images), whose theorem
/// `Dreggference.Finality.SolanaStep.stepCircuit_step` says every satisfying trace is a
/// `SolanaChain.Step`. The vector holds the image words, the parent coordinates and the bank-hash
/// message words; the circuit's output must be the bank hash Agave froze. The circuit is not
/// committed: `solana-consensus-emit DIR CHANGES_JSON bank` (solana-lift/lean) writes
/// `DIR/solana_bank_step.{slcl,vec}`.
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
fn bank_step_proves_agaves_frozen_bank() {
    let dir = std::env::var("SOLANA_STEP_DIR").expect("SOLANA_STEP_DIR");
    let t = Instant::now();
    let slcl = std::fs::read(format!("{dir}/solana_bank_step.slcl")).unwrap();
    let vec = std::fs::read(format!("{dir}/solana_bank_step.vec")).unwrap();
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap();
    let load_ms = t.elapsed().as_secs_f64() * 1e3;
    let (index, values, frozen) = placed(&vec);
    let frozen: [u8; 32] = frozen.try_into().unwrap();

    let t = Instant::now();
    let witness = solve(&circuit, &index, &values);
    let solve_ms = t.elapsed().as_secs_f64() * 1e3;
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    assert_eq!(io.len(), 18 + 2048 + 8);
    let digest: Vec<u8> = io[io.len() - 8..].iter().flat_map(|&x| (x as u32).to_be_bytes()).collect();
    assert_eq!(digest, frozen, "circuit output is Agave's frozen bank hash");
    circuit.check_witness(&io, &witness).unwrap();

    let profile = BinZkProfile::Everyday80;
    let mut rng = XofRng::from_seed([0xB5; 32]);
    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, profile, &mut rng).unwrap();
    let prove_ms = t.elapsed().as_secs_f64() * 1e3;
    let t = Instant::now();
    verify_slab_circuit(&circuit, &io, CONTEXT, profile, &proof).unwrap();
    let verify_ms = t.elapsed().as_secs_f64() * 1e3;
    let mut other = io.clone();
    let last = other.len() - 1;
    other[last] ^= 1;
    assert!(verify_slab_circuit(&circuit, &other, CONTEXT, profile, &proof).is_err());
    let plan = circuit.build_plan(&io).unwrap();
    println!(
        "bank step (11 changes, 20 images, bank hash): {} words, {} rows, table 2^{} bits; \
         load {load_ms:.0} ms, witness {solve_ms:.0} ms, prove {prove_ms:.1} ms, verify {verify_ms:.1} ms, \
         proof {} B (DSIG_THREADS {:?})",
        circuit.num_words(),
        circuit.word_system().num_rows(),
        plan.layout.bit_vars(),
        proof.byte_len(),
        std::env::var("DSIG_THREADS").ok(),
    );
}
