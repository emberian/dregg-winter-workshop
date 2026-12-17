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
use dsig_binfield::{BinTarget, BinTranscript, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::deferred::{prove_deferred_block, verify_deferred_block};
use dsig_slab::slab_circuit::{
    CallCo, LoadedSlabCircuit, SLAB_CIRCUIT_TRANSCRIPT_TAG, prove_slab_circuit, verify_slab_circuit,
};
use dsig_slab::{SlabProver, SlabVerifier};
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
    // A 64-bit FNV-1a checksum of the proof's wire bytes: the proof is a function of the fixed
    // seed, so a prover change that should keep every byte compares it before and after.
    let checksum = proof.to_bytes().iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
    println!(
        "bank step (11 changes, 20 images, bank hash): {} words, {} rows, table 2^{} bits; \
         load {load_ms:.0} ms, witness {solve_ms:.0} ms, prove {prove_ms:.1} ms, verify {verify_ms:.1} ms, \
         proof {} B, checksum {checksum:016x} (DSIG_THREADS {:?})",
        circuit.num_words(),
        circuit.word_system().num_rows(),
        plan.layout.bit_vars(),
        proof.byte_len(),
        std::env::var("DSIG_THREADS").ok(),
    );
}

/// One circuit proved inline and transparent ([`SlabProver`]: every coprocessor, its arx blocks'
/// `ArxCo`s included, in the circuit's own proof), verified; prove ms, verify ms, bytes. The
/// like-for-like baseline of the deferred block below (the hiding `prove_slab_circuit` adds the
/// mask bank and its products).
fn inline_transparent(circuit: &LoadedSlabCircuit, io: &[u64], witness: &[u64], target: BinTarget) -> (f64, f64, usize) {
    let mut rng = XofRng::from_seed([0xD1; 32]);
    let t0 = Instant::now();
    let plan = circuit.build_plan(io).unwrap();
    let statement = circuit.statement_bytes(io, CONTEXT);
    let data = circuit.fill_table_words(&plan, witness, &statement, &mut rng);
    let mut t = BinTranscript::new(SLAB_CIRCUIT_TRANSCRIPT_TAG);
    let mut p = SlabProver::commit(plan.layout.clone(), data, target, &statement, &mut t).unwrap();
    let word = p.run(&plan.word_co, &mut rng, &mut t).unwrap();
    let muls: Vec<_> = plan.mul_cos.iter().map(|co| p.run(co, &mut rng, &mut t).unwrap()).collect();
    let shouts: Vec<_> = plan.shout_cos.iter().map(|co| p.run(co, &mut rng, &mut t).unwrap()).collect();
    let arx: Vec<_> = plan.arx_cos.iter().map(|co| p.run(co, &mut rng, &mut t).unwrap()).collect();
    let calls: Vec<_> = plan
        .call_cos
        .iter()
        .map(|co| match co {
            CallCo::KeccakF(k) => p.run(k, &mut rng, &mut t).unwrap(),
        })
        .collect();
    let wiring = p.run(&plan.wiring, &mut rng, &mut t).unwrap();
    let opening = p.open(&mut t).unwrap();
    let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
    let bytes = word.byte_len()
        + muls.iter().map(|x| x.byte_len()).sum::<usize>()
        + shouts.iter().map(|x| x.byte_len()).sum::<usize>()
        + arx.iter().map(|x| x.to_bytes().len()).sum::<usize>()
        + calls.iter().map(|x| x.byte_len()).sum::<usize>()
        + wiring.byte_len()
        + opening.byte_len();

    let t0 = Instant::now();
    let plan = circuit.build_plan(io).unwrap();
    let mut t = BinTranscript::new(SLAB_CIRCUIT_TRANSCRIPT_TAG);
    let mut v = SlabVerifier::new(plan.layout.clone(), &opening.commitment, target, &statement, &mut t).unwrap();
    v.run(&plan.word_co, &word, &mut t).unwrap();
    plan.mul_cos.iter().zip(&muls).for_each(|(co, x)| v.run(co, x, &mut t).unwrap());
    plan.shout_cos.iter().zip(&shouts).for_each(|(co, x)| v.run(co, x, &mut t).unwrap());
    plan.arx_cos.iter().zip(&arx).for_each(|(co, x)| v.run(co, x, &mut t).unwrap());
    plan.call_cos.iter().zip(&calls).for_each(|(co, x)| match co {
        CallCo::KeccakF(k) => v.run(k, x, &mut t).unwrap(),
    });
    v.run(&plan.wiring, &wiring, &mut t).unwrap();
    v.finish(&opening, &mut t).unwrap();
    (prove_ms, t0.elapsed().as_secs_f64() * 1e3, bytes)
}

/// The bank step (6,076 BLAKE3 and 35 SHA-256 compressions) and the 174-byte lattice term (34
/// BLAKE3 compressions) as one block whose arx blocks are all deferred into one table proved once
/// (`dsig_slab::deferred`, Lean `Dsig.Compiler.SlabCallDefer.block_sat`), beside each circuit
/// proved inline, both transparent at `Classical128` (the PCS target of `Everyday80`). Prints the
/// main proofs' and the table proof's prove and verify ms and bytes.
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
fn bank_step_and_term_with_deferred_arx_tables() {
    let dir = std::env::var("SOLANA_STEP_DIR").expect("SOLANA_STEP_DIR");
    let step_slcl = std::fs::read(format!("{dir}/solana_bank_step.slcl")).unwrap();
    let step_vec = std::fs::read(format!("{dir}/solana_bank_step.vec")).unwrap();
    let step = LoadedSlabCircuit::from_slcl_bytes(&step_slcl).unwrap();
    let (index, values, _) = placed(&step_vec);
    let step_w = solve(&step, &index, &values);
    let step_io: Vec<u64> = step.pub_io_words().iter().map(|&i| step_w[i]).collect();
    step.check_witness(&step_io, &step_w).unwrap();

    let term = LoadedSlabCircuit::from_slcl_bytes(SLCL).unwrap();
    let (index, values, _) = placed(VEC);
    let term_w = solve(&term, &index, &values);
    let term_io: Vec<u64> = term.pub_io_words().iter().map(|&i| term_w[i]).collect();
    term.check_witness(&term_io, &term_w).unwrap();

    let target = BinTarget::Classical128;
    for (name, c, io, w) in [("bank step", &step, &step_io, &step_w), ("174-byte term", &term, &term_io, &term_w)] {
        let (p, v, b) = inline_transparent(c, io, w, target);
        println!("inline transparent, {name}: prove {p:.1} ms, verify {v:.1} ms, proof {b} B");
    }

    let steps = [(&step, step_io.as_slice(), step_w.as_slice()), (&term, term_io.as_slice(), term_w.as_slice())];
    let mut rng = XofRng::from_seed([0xD2; 32]);
    let t0 = Instant::now();
    let (proof, times) = prove_deferred_block(&steps, CONTEXT, target, &mut rng).unwrap();
    let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
    let receiver = [(&step, step_io.as_slice()), (&term, term_io.as_slice())];
    let t0 = Instant::now();
    let vtimes = verify_deferred_block(&receiver, CONTEXT, target, &proof).unwrap();
    let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
    println!(
        "deferred block (bank step, 174-byte term), {} table programs: prove {prove_ms:.1} ms \
         (table commit {:.1}, mains {:?}, table runs and opening {:.1}), verify {verify_ms:.1} ms \
         (table bind {:.1}, mains {:?}, table {:.1}); main proofs {:?} B, table proof {} B, total {} B \
         (DSIG_THREADS {:?})",
        proof.table.arx.len(),
        times.table_commit_ms,
        times.mains_ms,
        times.table_ms,
        vtimes.table_commit_ms,
        vtimes.mains_ms,
        vtimes.table_ms,
        proof.mains.iter().map(|m| m.byte_len()).collect::<Vec<_>>(),
        proof.table.byte_len(),
        proof.byte_len(),
        std::env::var("DSIG_THREADS").ok(),
    );
    let mut other = step_io.clone();
    let last = other.len() - 1;
    other[last] ^= 1;
    let changed = [(&step, other.as_slice()), (&term, term_io.as_slice())];
    assert!(verify_deferred_block(&changed, CONTEXT, target, &proof).is_err());
}
