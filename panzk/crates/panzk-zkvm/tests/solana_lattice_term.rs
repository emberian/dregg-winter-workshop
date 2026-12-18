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
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::deferred::{prove_deferred_block, table_instances, verify_deferred_block};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabBatchItem, SlabCircuitProof, prove_slab_circuit, prove_slab_circuit_batch,
    prove_slab_circuit_transparent, verify_slab_circuit, verify_slab_circuit_batch, verify_slab_circuit_transparent,
};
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
/// zero fixes every word the tree's compressions read (constants, image and message words; the
/// instances are in dependency order, so a chained input is written before it is read), `fill_arx`
/// runs the compressions, and the next pass solves the rows that read their outputs. The packed
/// root compressions read words that rows compute from the tree's outputs (`LatticeSlab.packRows`),
/// so a second `fill_arx` runs them on those, and a last pass solves the accumulation rows.
fn solve(circuit: &LoadedSlabCircuit, index: &[usize], values: &[u64]) -> Vec<u64> {
    let arx = circuit.arx_output_words();
    let mut all = index.to_vec();
    all.extend(&arx);
    let mut vals = values.to_vec();
    vals.resize(all.len(), 0);
    // The schedule is over flat rows; the circuits carry uniform row blocks (the terms'
    // accumulation, the bank's vector links), expanded here.
    let t = Instant::now();
    let solver = CompiledWordWitness::compile(&circuit.word_system().unrolled(), &all).unwrap();
    let mut laps = vec![t.elapsed().as_secs_f64() * 1e3];
    let mut witness = solver.eval_1_vec(&vals);
    witness.truncate(circuit.num_words());
    laps.push(t.elapsed().as_secs_f64() * 1e3);
    for _ in 0..2 {
        circuit.fill_arx(&mut witness);
        laps.push(t.elapsed().as_secs_f64() * 1e3);
        for (k, &i) in arx.iter().enumerate() {
            vals[index.len() + k] = witness[i];
        }
        witness = solver.eval_1_vec(&vals);
        witness.truncate(circuit.num_words());
        laps.push(t.elapsed().as_secs_f64() * 1e3);
    }
    if std::env::var("DSIG_SLAB_TRACE").is_ok() {
        let d: Vec<String> = laps.windows(2).map(|w| format!("{:.0}", w[1] - w[0])).collect();
        eprintln!("[solve] compile {:.0} ms, then row pass, compressions, row pass, compressions, row pass: {d:?} ms", laps[0]);
    }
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

    // Public words: the 256 input words of the accumulator, then its 256 output words, coordinate
    // `4 r + k` in bits `16 k ..` of word `r` (`LatticePack.coordOf`).
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    assert_eq!(io.len(), 512);
    for i in 0..1024 {
        let lane = |w: u64| (w >> (16 * (i % 4))) & 0xffff;
        assert_eq!(lane(io[i / 4]), before[i], "input coordinate {i}");
        assert_eq!(lane(io[256 + i / 4]), after[i], "output coordinate {i}");
    }
    circuit.check_witness(&io, &witness).unwrap();

    let profile = BinZkProfile::Everyday80;
    let mut rng = XofRng::from_seed([seed; 32]);
    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    let prove_ms = t.elapsed().as_secs_f64() * 1e3;
    let t = Instant::now();
    verify_slab_circuit(&circuit, &io, CONTEXT, profile, dsig_binfield::Destination::Offchain, &proof).unwrap();
    let verify_ms = t.elapsed().as_secs_f64() * 1e3;

    // The proof binds the public coordinates: the same proof under a different claimed output
    // coordinate does not verify.
    let mut other = io.clone();
    other[256 + 7] ^= 1;
    assert!(verify_slab_circuit(&circuit, &other, CONTEXT, profile, dsig_binfield::Destination::Offchain, &proof).is_err());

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
/// `DIR/solana_lattice_term_131170.{slcl,vec}` beside the bank step, read from `$SOLANA_STEP_DIR`.
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding the emitted 131,170-byte term circuit"]
fn slot_history_image_lattice_term_proves() {
    let slcl = step_file("solana_lattice_term_131170.slcl");
    let vec = step_file("solana_lattice_term_131170.vec");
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
    let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    let prove_ms = t.elapsed().as_secs_f64() * 1e3;
    let t = Instant::now();
    verify_slab_circuit(&circuit, &io, CONTEXT, profile, dsig_binfield::Destination::Offchain, &proof).unwrap();
    let verify_ms = t.elapsed().as_secs_f64() * 1e3;
    let mut other = io.clone();
    let last = other.len() - 1;
    other[last] ^= 1;
    assert!(verify_slab_circuit(&circuit, &other, CONTEXT, profile, dsig_binfield::Destination::Offchain, &proof).is_err());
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
/// `Solana.Step.stepCircuit_step` says every satisfying trace is a
/// `Solana.Chain.Step`. The circuit opens the parent's lattice vector from the parent bank hash
/// (`BankStep.openRows`), so its 26 public words are the bank hash's inner message words 0-17
/// (the parent bank hash, the signature count, the last blockhash) and the 8 words of the child
/// bank hash. The vector holds the image words, the parent coordinates, the opening's message words
/// and the bank-hash message words; the circuit's output must be the bank hash Agave froze. The
/// circuit is not committed: `solana-consensus-emit DIR CHANGES_JSON bank` (solana-lift/lean)
/// writes `DIR/solana_bank_step.{slcl,vec}`.
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
fn bank_step_proves_agaves_frozen_bank() {
    prove_bank_step("solana_bank_step", "bank step (11 changes, 20 images, bank hash)");
}

/// The same bank with every image hashed by a BLAKE3 tree opening
/// (`PanZk.Solana.BankOpen.stepCircuit`, whose theorem
/// `Solana.OpenStep.stepCircuit_step` says every satisfying trace is a
/// `Solana.Root.Step`): a change of one length opens only the chunks that differ and the address's,
/// sharing the chaining values of the rest between its two sides. Same public words and the same
/// frozen bank hash; `solana-consensus-emit DIR CHANGES_JSON bank` writes
/// `DIR/solana_bank_step_open.{slcl,vec}` (the vector adds every closed chaining value).
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit with tree openings"]
fn bank_step_with_tree_openings_proves_agaves_frozen_bank() {
    prove_bank_step("solana_bank_step_open", "bank step with tree openings (11 changes, bank hash)");
}

/// The bank step proved on the CPU and then inside a Vulkan scope ([`dsig_slab::gpu`]), where the
/// table's commitment, its opening and the dense sum-checks run on the GPU: every byte of each
/// GPU proof is the CPU proof's. Prints both prove times and what ran on the device
/// (`BANK_GPU_REPS` GPU proofs, default 3; the first includes pipeline creation).
#[cfg(feature = "vulkan")]
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step, and a Vulkan GPU"]
fn bank_step_on_vulkan_has_the_cpu_proof_bytes() {
    use dsig_slab::gpu::{GpuPolicy, GpuService, set_gpu_policy, try_with_gpu};
    set_gpu_policy(GpuPolicy::Off);
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&step_file("solana_bank_step.slcl")).unwrap();
    let (index, values, _) = placed(&step_file("solana_bank_step.vec"));
    let (witness, _) = step_witness("solana_bank_step", &circuit, &index, &values);
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    let profile = BinZkProfile::Everyday80;
    let prove = || {
        let mut rng = XofRng::from_seed([0xB5; 32]);
        let t = Instant::now();
        let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
        (proof, t.elapsed().as_secs_f64() * 1e3)
    };
    let (cpu, cpu_ms) = prove();
    let cpu_bytes = cpu.to_bytes();
    let service = GpuService::start().expect("a Vulkan device with subgroup-32 compute");
    let gpu = service.client();
    println!("bank step on {} ({}): CPU prove {cpu_ms:.1} ms, proof {} B", gpu.info().name, gpu.info().device_type, cpu_bytes.len());
    let reps: usize = std::env::var("BANK_GPU_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(3);
    for rep in 0..reps {
        let transfers = gpu.transfer_stats();
        let ((proof, gpu_ms), stats) = try_with_gpu(&gpu, prove).expect("a GPU scope");
        let moved = gpu.transfer_stats().since(&transfers);
        assert!(proof.to_bytes() == cpu_bytes, "GPU proof bytes differ from the CPU proof's");
        verify_slab_circuit(&circuit, &io, CONTEXT, profile, dsig_binfield::Destination::Offchain, &proof).unwrap();
        println!(
            "  GPU proof {rep}: prove {gpu_ms:.1} ms, bytes identical; device: {} commits, {} opens, pcs kernels {:.1} ms, \
             {} dense sessions ({} rounds, {:.1} ms), {} pow grinds ({:.1} ms), {} rank calls ({:.1} ms), {} CPU fallbacks; \
             {} jobs, {} uploads {} B, {} downloads {} B",
            stats.binpcs_commits,
            stats.binpcs_opens,
            stats.binpcs_gpu_kernel_ms,
            stats.dense_sessions_started,
            stats.dense_gpu_rounds,
            stats.dense_gpu_kernel_ms,
            stats.pow_grinds,
            stats.pow_gpu_kernel_ms,
            stats.gf64_rank_calls,
            stats.gf64_rank_gpu_kernel_ms,
            stats.cpu_fallbacks,
            moved.jobs,
            moved.uploads,
            moved.upload_bytes,
            moved.downloads,
            moved.download_bytes,
        );
    }
}

/// A queue of bank-step proofs shared by CPU and GPU provers: `BANK_QUEUE_PROOFS` proofs (default
/// 8) taken one at a time by `c` threads proving on the CPU alone and `g` threads that share one
/// GPU service ([`dsig_slab::gpu::GpuService`]: commitments, openings and dense sum-checks queued
/// as jobs on one device), for every `c:g` in `BANK_QUEUE_MIX` (default
/// `1:0,2:0,0:1,0:2,1:1,2:1`). All of them share the CPU worker pool. Every proof's bytes are the
/// first CPU proof's. Prints proofs per second and how many proofs each kind of prover took; the
/// service opens its device before the clock starts.
#[cfg(feature = "vulkan")]
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step, and a Vulkan GPU"]
fn bank_step_queue_on_cpu_and_vulkan() {
    use dsig_slab::gpu::{GpuPolicy, GpuService, set_gpu_policy, try_with_gpu};
    use std::sync::Barrier;
    use std::sync::atomic::{AtomicUsize, Ordering};
    set_gpu_policy(GpuPolicy::Off);
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&step_file("solana_bank_step.slcl")).unwrap();
    let (index, values, _) = placed(&step_file("solana_bank_step.vec"));
    let (witness, _) = step_witness("solana_bank_step", &circuit, &index, &values);
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    let profile = BinZkProfile::Everyday80;
    let prove = || {
        let mut rng = XofRng::from_seed([0xB5; 32]);
        prove_slab_circuit(&circuit, &io, &witness, CONTEXT, profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap().to_bytes()
    };
    let reference = prove();
    let service = GpuService::start().expect("a Vulkan device with subgroup-32 compute");
    let total: usize = std::env::var("BANK_QUEUE_PROOFS").ok().and_then(|s| s.parse().ok()).unwrap_or(8);
    let mixes = std::env::var("BANK_QUEUE_MIX").unwrap_or_else(|_| "1:0,2:0,0:1,0:2,1:1,2:1".into());
    for mix in mixes.split(',') {
        let (c, g) = mix.split_once(':').map(|(c, g)| (c.parse::<usize>().unwrap(), g.parse::<usize>().unwrap())).unwrap();
        let next = AtomicUsize::new(0);
        let start = Barrier::new(c + g + 1);
        let (taken, secs) = std::thread::scope(|s| {
            let provers: Vec<_> = (0..c + g)
                .map(|i| {
                    let (next, start, prove, reference) = (&next, &start, &prove, &reference);
                    let gpu = (i >= c).then(|| service.client());
                    s.spawn(move || {
                        start.wait();
                        let mut n = 0;
                        while next.fetch_add(1, Ordering::Relaxed) < total {
                            let bytes = match &gpu {
                                Some(gpu) => try_with_gpu(gpu, prove).expect("a GPU scope").0,
                                None => prove(),
                            };
                            assert!(bytes == *reference, "a queued proof's bytes differ from the CPU proof's");
                            n += 1;
                        }
                        n
                    })
                })
                .collect();
            start.wait();
            let t = Instant::now();
            let taken: Vec<usize> = provers.into_iter().map(|h| h.join().unwrap()).collect();
            (taken, t.elapsed().as_secs_f64())
        });
        println!(
            "bank step queue, {c} CPU + {g} GPU provers: {total} proofs in {secs:.2} s, {:.2} proofs/s, {:.0} ms each; \
             CPU provers took {}, GPU provers took {}, bytes identical (DSIG_THREADS {:?})",
            total as f64 / secs,
            secs * 1e3 / total as f64,
            taken[..c].iter().sum::<usize>(),
            taken[c..].iter().sum::<usize>(),
            std::env::var("DSIG_THREADS").ok(),
        );
    }
}

/// The Solana proofs this test file proves, as one package on the CPU and then on a GPU service
/// ([`dsig_slab::gpu::GpuService`]): the bank step with tree openings, the bank step, the bank
/// hash of the captured bank, the 131,170-byte SlotHistory lattice term, and the banks `rollback`
/// and `fill` of the two-bank receipt when `$SOLANA_STEP_DIR` holds them (Everyday80, fixed seeds).
/// Every GPU proof's bytes are its CPU proof's. Prints per proof the CPU and GPU prove ms, what
/// ran on the device and the host<->device traffic, then the package's totals; run with
/// `DSIG_SLAB_TRACE=1` for every phase. `PACKAGE_GPU_REPS` GPU passes (default 2; the first
/// includes pipeline warm-up).
#[cfg(feature = "vulkan")]
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding the emitted bank steps and lattice term, and a Vulkan GPU"]
fn solana_package_on_vulkan_has_the_cpu_proof_bytes() {
    use dsig_slab::gpu::{GpuPolicy, GpuService, set_gpu_policy, try_with_gpu};
    set_gpu_policy(GpuPolicy::Off);
    let dirs = std::env::var("SOLANA_STEP_DIR").expect("SOLANA_STEP_DIR");
    let optional = |name: &str| dirs.split(':').map(|d| std::path::Path::new(d).join(name)).find(|p| p.is_file()).map(|p| std::fs::read(p).unwrap());
    let mut parts: Vec<(String, LoadedSlabCircuit, Vec<u64>, Vec<u64>, u8)> = Vec::new();
    let mut add = |label: &str, stem: Option<&str>, slcl: &[u8], vec: &[u8], seed: u8| {
        let circuit = LoadedSlabCircuit::from_slcl_bytes(slcl).unwrap();
        let (index, values, _) = placed(vec);
        let witness = match stem {
            Some(stem) => step_witness(stem, &circuit, &index, &values).0,
            None => solve(&circuit, &index, &values),
        };
        let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
        circuit.check_witness(&io, &witness).unwrap();
        parts.push((label.to_string(), circuit, io, witness, seed));
    };
    add("bank step with tree openings", Some("solana_bank_step_open"), &step_file("solana_bank_step_open.slcl"), &step_file("solana_bank_step_open.vec"), 0xB5);
    add("bank step", Some("solana_bank_step"), &step_file("solana_bank_step.slcl"), &step_file("solana_bank_step.vec"), 0xB5);
    add("bank hash", None, BANK_SLCL, BANK_VEC, 0xB4);
    add("SlotHistory lattice term", None, &step_file("solana_lattice_term_131170.slcl"), &step_file("solana_lattice_term_131170.vec"), 0xB3);
    let mut missing = Vec::new();
    for (name, seed) in [("rollback", 0xB7), ("fill", 0xB8)] {
        match (optional(&format!("solana_bank_step_{name}.slcl")), optional(&format!("solana_bank_step_{name}.vec"))) {
            (Some(slcl), Some(vec)) => {
                add(&format!("bank {name}"), Some(&format!("solana_bank_step_{name}")), &slcl, &vec, seed)
            }
            _ => missing.push(name),
        }
    }
    let profile = BinZkProfile::Everyday80;
    let prove = |circuit: &LoadedSlabCircuit, io: &[u64], witness: &[u64], seed: u8| {
        let mut rng = XofRng::from_seed([seed; 32]);
        let t = Instant::now();
        let proof = prove_slab_circuit(circuit, io, witness, CONTEXT, profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap().to_bytes();
        (proof, t.elapsed().as_secs_f64() * 1e3)
    };
    let load = || std::fs::read_to_string("/proc/loadavg").ok().map(|l| l.split_whitespace().take(3).collect::<Vec<_>>().join(" "));
    println!("package load {:?}, DSIG_THREADS {:?}; not in the package (files absent): {missing:?}", load(), std::env::var("DSIG_THREADS").ok());
    let mut cpu = Vec::new();
    let mut cpu_total = 0.0;
    for (label, circuit, io, witness, seed) in &parts {
        let (bytes, ms) = prove(circuit, io, witness, *seed);
        println!("  CPU {label}: prove {ms:.1} ms, proof {} B", bytes.len());
        cpu_total += ms;
        cpu.push(bytes);
    }
    let service = GpuService::start().expect("a Vulkan device with subgroup-32 compute");
    let gpu = service.client();
    let reps: usize = std::env::var("PACKAGE_GPU_REPS").ok().and_then(|s| s.parse().ok()).unwrap_or(2);
    for rep in 0..reps {
        let (mut gpu_total, mut kernels, mut moved_up, mut moved_down) = (0.0, 0.0, 0u64, 0u64);
        for ((label, circuit, io, witness, seed), reference) in parts.iter().zip(&cpu) {
            let before = gpu.transfer_stats();
            let ((bytes, ms), stats) = try_with_gpu(&gpu, || prove(circuit, io, witness, *seed)).expect("a GPU scope");
            let moved = gpu.transfer_stats().since(&before);
            assert!(bytes == *reference, "{label}: GPU proof bytes differ from the CPU proof's");
            let kern = stats.binpcs_gpu_kernel_ms + stats.dense_gpu_kernel_ms + stats.pointer_link_row_gpu_kernel_ms + stats.gf64_rank_gpu_kernel_ms;
            println!(
                "  GPU pass {rep} {label}: prove {ms:.1} ms, bytes identical; pcs {} commits {} opens {:.1} ms, \
                 {} dense sessions {:.1} ms, {} pow grinds, {} CPU fallbacks; {} jobs, up {} B, down {} B",
                stats.binpcs_commits,
                stats.binpcs_opens,
                stats.binpcs_gpu_kernel_ms,
                stats.dense_sessions_started,
                stats.dense_gpu_kernel_ms,
                stats.pow_grinds,
                stats.cpu_fallbacks,
                moved.jobs,
                moved.upload_bytes,
                moved.download_bytes,
            );
            gpu_total += ms;
            kernels += kern;
            moved_up += moved.upload_bytes;
            moved_down += moved.download_bytes;
        }
        println!(
            "package of {} proofs, GPU pass {rep}: CPU {cpu_total:.1} ms, GPU {gpu_total:.1} ms ({:.2}x), GPU kernels of commitments, openings and sum-checks \
             {kernels:.1} ms, up {moved_up} B, down {moved_down} B, bytes identical (load {:?})",
            parts.len(),
            cpu_total / gpu_total,
            load(),
        );
    }
}

/// The file `name` from the first directory of `$SOLANA_STEP_DIR` (`:`-separated, so one
/// registration names each build box's lane directory) that holds it.
fn step_file(name: &str) -> Vec<u8> {
    let dirs = std::env::var("SOLANA_STEP_DIR")
        .expect("SOLANA_STEP_DIR names the directories that may hold the emitted bank step");
    let path = dirs
        .split(':')
        .map(|d| std::path::Path::new(d).join(name))
        .find(|p| p.is_file())
        .unwrap_or_else(|| panic!("no directory of SOLANA_STEP_DIR={dirs} holds {name}"));
    std::fs::read(path).unwrap()
}

/// The file `name` from the first directory of `$SOLANA_STEP_DIR` that holds it, if one does.
fn optional_step_file(name: &str) -> Option<Vec<u8>> {
    let dirs = std::env::var("SOLANA_STEP_DIR").ok()?;
    dirs.split(':').map(|d| std::path::Path::new(d).join(name)).find(|p| p.is_file()).map(|p| std::fs::read(p).unwrap())
}

/// The witness of the bank step `stem`: run from its run order `{stem}.slrn` when the directory
/// holds one (`LoadedSlabCircuit::run`; Lean `BankOpen.stepCircuit_run_eq`: for every satisfying
/// witness whose arx output words are 32-bit values, the run is it), else solved by `solve`. The
/// run is not checked here: the callers check the witness or prove it.
fn step_witness(stem: &str, circuit: &LoadedSlabCircuit, index: &[usize], values: &[u64]) -> (Vec<u64>, &'static str) {
    match optional_step_file(&format!("{stem}.slrn")) {
        Some(slrn) => (circuit.run(&slrn, values).unwrap(), "run order"),
        None => (solve(circuit, index, values), "generic solver"),
    }
}

fn prove_bank_step(stem: &str, label: &str) {
    let t = Instant::now();
    let slcl = step_file(&format!("{stem}.slcl"));
    let vec = step_file(&format!("{stem}.vec"));
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap();
    let load_ms = t.elapsed().as_secs_f64() * 1e3;
    let (index, values, frozen) = placed(&vec);
    let frozen: [u8; 32] = frozen.try_into().unwrap();

    let t = Instant::now();
    let (witness, how) = step_witness(stem, &circuit, &index, &values);
    let solve_ms = t.elapsed().as_secs_f64() * 1e3;
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    assert_eq!(io.len(), 18 + 8);
    let digest: Vec<u8> = io[io.len() - 8..].iter().flat_map(|&x| (x as u32).to_be_bytes()).collect();
    assert_eq!(digest, frozen, "circuit output is Agave's frozen bank hash");
    circuit.check_witness(&io, &witness).unwrap();

    let profile = BinZkProfile::Everyday80;
    let mut rng = XofRng::from_seed([0xB5; 32]);
    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    let prove_ms = t.elapsed().as_secs_f64() * 1e3;
    let t = Instant::now();
    verify_slab_circuit(&circuit, &io, CONTEXT, profile, dsig_binfield::Destination::Offchain, &proof).unwrap();
    let verify_ms = t.elapsed().as_secs_f64() * 1e3;
    let mut other = io.clone();
    let last = other.len() - 1;
    other[last] ^= 1;
    assert!(verify_slab_circuit(&circuit, &other, CONTEXT, profile, dsig_binfield::Destination::Offchain, &proof).is_err());
    let plan = circuit.build_plan(&io).unwrap();
    // A 64-bit FNV-1a checksum of the proof's wire bytes: the proof is a function of the fixed
    // seed, so a prover change that should keep every byte compares it before and after.
    let checksum = proof.to_bytes().iter().fold(0xcbf2_9ce4_8422_2325u64, |h, &b| (h ^ b as u64).wrapping_mul(0x100_0000_01b3));
    println!(
        "{label}: {} words, {} rows, table 2^{} bits; \
         load {load_ms:.0} ms, witness {solve_ms:.0} ms ({how}), prove {prove_ms:.1} ms, verify {verify_ms:.1} ms, \
         proof {} B, checksum {checksum:016x} (DSIG_THREADS {:?})",
        circuit.num_words(),
        circuit.word_system().num_rows(),
        plan.layout.bit_vars(),
        proof.byte_len(),
        std::env::var("DSIG_THREADS").ok(),
    );
}

/// The bank step's whole verify, timed: the hiding proof of `prove_bank_step` (`Everyday80`,
/// off-chain rows, the same seed) verified `$SOLANA_VERIFY_RUNS` times (default 5), each wall time
/// printed with the least. `$SOLANA_STEP_PROOF` names a file that holds the proof's wire bytes
/// (read when it exists, written after proving when it does not), so a run under `perf stat` can
/// leave the prover out: the instructions of one verify are the difference between two runs'
/// counts over their difference in runs. Under `DSIG_SLAB_TRACE=1` each verify prints its stages
/// (`verify: plan`, `bind`, `word rows`, each `multiplier`, `shout`, `arx program`, `call`,
/// `wiring`, `claim batch`, `bank fold`), and under `DSIG_PCS_TRACE=1` the opening's parts.
/// `$SOLANA_STEP_STEM` picks the step (default `solana_bank_step`). `$SOLANA_STEP_WITNESS` names a
/// file the witness words are written to (little-endian), for a test binary of an older commit
/// that cannot run the step's run order to prove the same trace.
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
fn bank_step_verify_timed() {
    let stem = std::env::var("SOLANA_STEP_STEM").unwrap_or_else(|_| "solana_bank_step".into());
    let runs: usize = std::env::var("SOLANA_VERIFY_RUNS").map_or(5, |v| v.parse().expect("SOLANA_VERIFY_RUNS"));
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&step_file(&format!("{stem}.slcl"))).unwrap();
    let vec = step_file(&format!("{stem}.vec"));
    let (index, values, frozen) = placed(&vec);
    let (witness, _) = step_witness(&stem, &circuit, &index, &values);
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    let digest: Vec<u8> = io[io.len() - 8..].iter().flat_map(|&x| (x as u32).to_be_bytes()).collect();
    assert_eq!(digest, frozen[..], "circuit output is Agave's frozen bank hash");
    if let Ok(path) = std::env::var("SOLANA_STEP_WITNESS") {
        std::fs::write(path, witness.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<u8>>()).unwrap();
    }
    let profile = BinZkProfile::Everyday80;
    let dest = dsig_binfield::Destination::Offchain;
    let saved = std::env::var("SOLANA_STEP_PROOF").ok();
    let proof = match saved.as_deref().map(std::fs::read) {
        Some(Ok(bytes)) => SlabCircuitProof::from_bytes(&bytes).expect("the saved file holds a proof"),
        _ => {
            circuit.check_witness(&io, &witness).unwrap();
            let mut rng = XofRng::from_seed([0xB5; 32]);
            let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, profile, dest, &mut rng).unwrap();
            if let Some(path) = &saved {
                std::fs::write(path, proof.to_bytes()).unwrap();
            }
            proof
        }
    };
    let mut ms = Vec::with_capacity(runs);
    for k in 0..runs {
        eprintln!("[verify {k}]");
        let t = Instant::now();
        verify_slab_circuit(&circuit, &io, CONTEXT, profile, dest, &proof).unwrap();
        ms.push(t.elapsed().as_secs_f64() * 1e3);
    }
    let least = ms.iter().copied().fold(f64::INFINITY, f64::min);
    let each: Vec<String> = ms.iter().map(|m| format!("{m:.2}")).collect();
    println!(
        "{stem} verify: least {least:.2} ms of {runs} [{}] ms, proof {} B (DSIG_THREADS {:?})",
        each.join(", "),
        proof.byte_len(),
        std::env::var("DSIG_THREADS").ok(),
    );
}

/// The bank steps named in `$SOLANA_STEP_STEMS` (comma-separated stems in `$SOLANA_STEP_DIR`,
/// default the tree-opened step) proved transparent at `Everyday80` on the off-chain rows (rate
/// 1/2: a bank step is chain data and is only folded, never posted), beside the same circuit's
/// hiding proof on the default rows. Prints both with the circuit's compressions and words.
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding emitted bank steps"]
fn bank_step_transparent_offchain_and_hiding() {
    let stems = std::env::var("SOLANA_STEP_STEMS").unwrap_or_else(|_| "solana_bank_step_open".into());
    for stem in stems.split(',') {
        let slcl = step_file(&format!("{stem}.slcl"));
        let vec = step_file(&format!("{stem}.vec"));
        let circuit = LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap();
        let (index, values, frozen) = placed(&vec);
        let t = Instant::now();
        let (witness, how) = step_witness(stem, &circuit, &index, &values);
        let solve_ms = t.elapsed().as_secs_f64() * 1e3;
        let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
        let digest: Vec<u8> = io[io.len() - 8..].iter().flat_map(|&x| (x as u32).to_be_bytes()).collect();
        assert_eq!(digest, frozen, "circuit output is the recorded bank hash");
        let t = Instant::now();
        circuit.check_witness(&io, &witness).unwrap();
        let check_ms = t.elapsed().as_secs_f64() * 1e3;
        let plan = circuit.build_plan(&io).unwrap();
        println!(
            "{stem}: {} words, {} rows, {:?} arx instances, table 2^{} logical, 2^{} committed; witness {solve_ms:.0} ms ({how}), check {check_ms:.0} ms",
            circuit.num_words(),
            circuit.word_system().num_rows(),
            circuit.arx_instances(),
            plan.layout.bit_vars(),
            plan.layout.committed_vars(),
        );
        drop(plan);
        let (p, v, b) = inline_transparent(&circuit, &io, &witness, BinTarget::Everyday80, Destination::Offchain);
        println!("{stem} transparent Everyday80 off-chain rows: prove {p:.1} ms, verify {v:.1} ms, proof {b} B");
        if std::env::var("SOLANA_STEP_HIDING").is_ok() {
            let mut rng = XofRng::from_seed([0xB6; 32]);
            let t = Instant::now();
            let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
            let p = t.elapsed().as_secs_f64() * 1e3;
            let t = Instant::now();
            verify_slab_circuit(&circuit, &io, CONTEXT, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof).unwrap();
            println!(
                "{stem} hiding Everyday80 default rows: prove {p:.1} ms, verify {:.1} ms, proof {} B",
                t.elapsed().as_secs_f64() * 1e3,
                proof.byte_len()
            );
        }
    }
}

/// One circuit proved inline and transparent (`prove_slab_circuit_transparent`: every
/// coprocessor, its arx programs' `ArxCo`s included, in the circuit's own proof, claims opened
/// directly) at `target` with `dest`'s rows, verified, and a changed public word not accepted;
/// prove ms, verify ms, bytes.
fn inline_transparent(circuit: &LoadedSlabCircuit, io: &[u64], witness: &[u64], target: BinTarget, dest: Destination) -> (f64, f64, usize) {
    let mut rng = XofRng::from_seed([0xD1; 32]);
    let t0 = Instant::now();
    let proof = prove_slab_circuit_transparent(circuit, io, witness, CONTEXT, target, dest, &mut rng).unwrap();
    let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
    let t0 = Instant::now();
    verify_slab_circuit_transparent(circuit, io, CONTEXT, target, dest, &proof).unwrap();
    let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
    let mut other = io.to_vec();
    other[0] ^= 1;
    assert!(verify_slab_circuit_transparent(circuit, &other, CONTEXT, target, dest, &proof).is_err());
    (prove_ms, verify_ms, proof.byte_len())
}

/// The bank step (6,041 BLAKE3 and 68 SHA-256 compressions) and the 174-byte lattice term (34
/// BLAKE3 compressions) as one block whose arx blocks are all deferred into one table proved once
/// (`dsig_slab::deferred`, Lean `Dsig.Compiler.SlabCallDefer.block_sat`), beside each circuit
/// proved inline, both transparent at `Everyday80` (chain rows). Prints the
/// main proofs' and the table proof's prove and verify ms and bytes. Then the same block hiding
/// (`Everyday80`) as one batch: both circuits under one commitment with one `ArxCo` per program
/// for the two of them, linked by wiring inside the commitment; its prove and verify ms and bytes.
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding the emitted bank step circuit"]
fn bank_step_and_term_with_deferred_arx_tables() {
    let dir = std::env::var("SOLANA_STEP_DIR").expect("SOLANA_STEP_DIR");
    let step_slcl = std::fs::read(format!("{dir}/solana_bank_step.slcl")).unwrap();
    let step_vec = std::fs::read(format!("{dir}/solana_bank_step.vec")).unwrap();
    let step = LoadedSlabCircuit::from_slcl_bytes(&step_slcl).unwrap();
    let (index, values, _) = placed(&step_vec);
    let (step_w, _) = step_witness("solana_bank_step", &step, &index, &values);
    let step_io: Vec<u64> = step.pub_io_words().iter().map(|&i| step_w[i]).collect();
    step.check_witness(&step_io, &step_w).unwrap();

    let term = LoadedSlabCircuit::from_slcl_bytes(SLCL).unwrap();
    let (index, values, _) = placed(VEC);
    let term_w = solve(&term, &index, &values);
    let term_io: Vec<u64> = term.pub_io_words().iter().map(|&i| term_w[i]).collect();
    term.check_witness(&term_io, &term_w).unwrap();

    let target = BinTarget::Everyday80;
    for (name, c, io, w) in [("bank step", &step, &step_io, &step_w), ("174-byte term", &term, &term_io, &term_w)] {
        let (p, v, b) = inline_transparent(c, io, w, target, Destination::Chain);
        println!("inline transparent, {name}: prove {p:.1} ms, verify {v:.1} ms, proof {b} B");
    }

    let steps = [(&step, step_io.as_slice(), step_w.as_slice()), (&term, term_io.as_slice(), term_w.as_slice())];
    let mut rng = XofRng::from_seed([0xD2; 32]);
    let t0 = Instant::now();
    let (proof, times) = prove_deferred_block(&steps, CONTEXT, target, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
    let receiver = [(&step, step_io.as_slice()), (&term, term_io.as_slice())];
    let t0 = Instant::now();
    let vtimes = verify_deferred_block(&receiver, CONTEXT, target, dsig_binfield::Destination::Offchain, &proof).unwrap();
    let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
    println!(
        "deferred block (bank step, 174-byte term), {} table programs of {:?} instances: prove {prove_ms:.1} ms \
         (table commit {:.1}, mains {:?}, table runs and opening {:.1}), verify {verify_ms:.1} ms \
         (table bind {:.1}, mains {:?}, table {:.1}); main proofs {:?} B, table proof {} B, total {} B \
         (DSIG_THREADS {:?})",
        proof.table.arx.len(),
        table_instances(&[&step, &term]),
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
    assert!(verify_deferred_block(&changed, CONTEXT, target, dsig_binfield::Destination::Offchain, &proof).is_err());

    let items = [
        SlabBatchItem { circuit: &step, pub_io: &step_io, context: CONTEXT },
        SlabBatchItem { circuit: &term, pub_io: &term_io, context: CONTEXT },
    ];
    let profile = BinZkProfile::Everyday80;
    let mut rng = XofRng::from_seed([0xD3; 32]);
    let t0 = Instant::now();
    let batch = prove_slab_circuit_batch(&items, &[&step_w, &term_w], profile, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
    let t0 = Instant::now();
    verify_slab_circuit_batch(&items, profile, dsig_binfield::Destination::Offchain, &batch).unwrap();
    let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
    println!(
        "hiding batch (bank step, 174-byte term), {} arx programs: prove {prove_ms:.1} ms, verify {verify_ms:.1} ms, \
         proof {} B (DSIG_THREADS {:?})",
        batch.arx_proofs.len(),
        batch.to_wire_bytes().len(),
        std::env::var("DSIG_THREADS").ok(),
    );
    let changed = [SlabBatchItem { circuit: &step, pub_io: &other, context: CONTEXT }, items[1]];
    assert!(verify_slab_circuit_batch(&changed, profile, dsig_binfield::Destination::Offchain, &batch).is_err());
}

/// What a receiver is given for one bank: the shape of its change table (as
/// `solana-consensus-emit` writes `.shape`: a little-endian `u64` count, then per change the old
/// image length, the new image length, 0 when absent, and the differing word, each a `u64`), the
/// claim's 26 public words and the proof's bytes.
struct BankClaim {
    shape: Vec<u8>,
    io: Vec<u64>,
    proof: Vec<u8>,
}

/// The changes of a shape and its images (old and new images present).
fn shape_counts(shape: &[u8]) -> (usize, usize) {
    let word = |at: usize| u64::from_le_bytes(shape[at..at + 8].try_into().unwrap());
    let n = word(0) as usize;
    assert_eq!(shape.len(), 8 + 24 * n);
    let images = (0..n).map(|k| (word(8 + 24 * k) != 0) as usize + (word(16 + 24 * k) != 0) as usize).sum();
    (n, images)
}

/// Eight public words of 32-bit values as the 32 bytes of a bank hash.
fn hash_bytes(words: &[u64]) -> Vec<u8> {
    words.iter().flat_map(|&x| (x as u32).to_be_bytes()).collect()
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// The proving side for bank `name`: the circuit, vector and shape that
/// `solana-consensus-emit DIR CHANGES_JSON bank <name>.json` wrote, the witness solved, its output
/// checked against the bank hash Agave froze, proved. Prints the circuit's size and the prover's
/// costs; returns the claim with the prove ms.
fn prove_named_bank(dir: &str, name: &str, seed: u8) -> (BankClaim, f64) {
    let read = |ext: &str| std::fs::read(format!("{dir}/solana_bank_step_{name}.{ext}")).unwrap();
    let (shape, slcl, vec) = (read("shape"), read("slcl"), read("vec"));
    let circuit = LoadedSlabCircuit::from_slcl_bytes(&slcl).unwrap();
    let (index, values, frozen) = placed(&vec);

    let t = Instant::now();
    let witness = solve(&circuit, &index, &values);
    let solve_ms = t.elapsed().as_secs_f64() * 1e3;
    let io: Vec<u64> = circuit.pub_io_words().iter().map(|&i| witness[i]).collect();
    assert_eq!(io.len(), 18 + 8);
    assert_eq!(hash_bytes(&io[18..26]), frozen, "{name}: circuit output is Agave's frozen bank hash");
    circuit.check_witness(&io, &witness).unwrap();

    let mut rng = XofRng::from_seed([seed; 32]);
    let t = Instant::now();
    let proof = prove_slab_circuit(&circuit, &io, &witness, CONTEXT, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &mut rng).unwrap();
    let prove_ms = t.elapsed().as_secs_f64() * 1e3;

    // `BankStep.stepCircuit` has two arx blocks: every lattice term's BLAKE3 compressions, then the
    // bank hash's and the parent opening's SHA-256 compressions.
    let plan = circuit.build_plan(&io).unwrap();
    let compressions = circuit.arx_instances();
    assert_eq!(compressions.len(), 2);
    let (changes, images) = shape_counts(&shape);
    let proof = proof.to_bytes();
    println!(
        "bank {name}, proving: {changes} changes, {images} images; {} words, {} rows, {} BLAKE3 and {} SHA-256 \
         compressions, table 2^{} bits, key {} B; witness {solve_ms:.0} ms, prove {prove_ms:.1} ms, proof {} B",
        circuit.num_words(),
        circuit.word_system().num_rows(),
        compressions[0],
        compressions[1],
        plan.layout.bit_vars(),
        slcl.len(),
        proof.len(),
    );
    (BankClaim { shape, io, proof }, prove_ms)
}

/// What a receiver holds after checking a chain of bank claims, and its cost per bank: key bytes,
/// ms to load the key and build its plan, verify ms.
struct ReceivedChain {
    first_parent: Vec<u8>,
    last_child: Vec<u8>,
    banks: usize,
    costs: Vec<(usize, f64, f64)>,
}

/// The receiving side, given only each bank's shape, public words and proof bytes, and `key`: the
/// circuit a receiver computes from a shape (`Solana.BankKey.bankKey`; here
/// the file `solana-consensus-emit FILE key SHAPE` wrote from that shape). It verifies each proof
/// under the key of its own shape, so by `bankCanon` each accepted claim is `Bank s.length` of its
/// 26 words, and checks every seam: a bank's child hash (public words 18-25) is the next bank's
/// parent hash (words 0-7), word by word as 32-bit values, which by `banks_fold` makes the claims
/// one chain from the first parent hash to the last child hash.
fn receive(claims: &[BankClaim], key: &dyn Fn(&[u8]) -> Vec<u8>) -> Result<ReceivedChain, String> {
    let (Some(first), Some(last)) = (claims.first(), claims.last()) else {
        return Err("no bank".into());
    };
    let mut costs = Vec::new();
    for (k, c) in claims.iter().enumerate() {
        if c.io.len() != 26 || c.io.iter().any(|&x| x >> 32 != 0) {
            return Err(format!("bank {k}: the public words are not 26 values of 32 bits"));
        }
        let t = Instant::now();
        let slcl = key(&c.shape);
        let circuit = LoadedSlabCircuit::from_slcl_bytes(&slcl).map_err(|e| format!("bank {k}: key: {e:?}"))?;
        circuit.build_plan(&c.io).map_err(|e| format!("bank {k}: plan: {e:?}"))?;
        let key_ms = t.elapsed().as_secs_f64() * 1e3;
        let proof = SlabCircuitProof::from_bytes(&c.proof).ok_or(format!("bank {k}: the proof bytes do not decode"))?;
        let t = Instant::now();
        verify_slab_circuit(&circuit, &c.io, CONTEXT, BinZkProfile::Everyday80, dsig_binfield::Destination::Offchain, &proof)
            .map_err(|e| format!("bank {k}: {e:?}"))?;
        costs.push((slcl.len(), key_ms, t.elapsed().as_secs_f64() * 1e3));
        if let Some(next) = claims.get(k + 1) {
            if c.io[18..26] != next.io[0..8] {
                return Err(format!("seam {k}: the child hash is not the next bank's parent hash"));
            }
        }
    }
    Ok(ReceivedChain {
        first_parent: hash_bytes(&first.io[0..8]),
        last_child: hash_bytes(&last.io[18..26]),
        banks: claims.len(),
        costs,
    })
}

/// The Step and Join applications of a fold script (`SolanaLift.Consensus.Fold`; `solana_fold.rs`
/// proves them).
fn fold_applications(script: &[u8]) -> (usize, usize) {
    let word = |at: usize| u64::from_le_bytes(script[at..at + 8].try_into().unwrap());
    assert_eq!(word(0), u64::from_le_bytes(*b"SOLFOLD1"));
    let (mut steps, mut joins, mut at) = (0, 0, 16);
    loop {
        let (kind, len) = (word(at), word(at + 24) as usize);
        at += 32 + len;
        match kind {
            0 => return (steps, joins),
            1 => steps += 1,
            2 => joins += 1,
            _ => panic!("record kind {kind}"),
        }
    }
}

/// Two consecutive banks of the capture whose change tables have different shapes (`rollback`: 8
/// changes, `fill`: 11), each proved under the key of its own shape, linked into one receipt by
/// the seam of their bank hashes, beside the fold of the same two banks. `SOLANA_STEP_DIR` holds
/// what `solana-consensus-emit` (solana-lift/lean) writes there:
///
/// ```sh
/// gzip -dc consensus/agave/changes.json.gz > "$TMP/changes.json"
/// E=solana-lift/lean/.lake/build/bin/solana-consensus-emit
/// $E "$DIR" "$TMP/changes.json" bank rollback.json fill.json   # solana_bank_step_<name>.{shape,slcl,vec}
/// $E "$DIR" "$TMP/changes.json" fold                           # solana_fold_2.script
/// for n in rollback fill; do $E "$DIR/solana_bank_key_$n.slcl" key "$DIR/solana_bank_step_$n.shape"; done
/// ```
///
/// The receiver gets keys only through the shapes: each `solana_bank_key_<name>.slcl` is the
/// circuit `key` mode computed from `solana_bank_step_<name>.shape` alone.
#[test]
#[ignore = "needs SOLANA_STEP_DIR holding the emitted banks rollback and fill, their keys and the two-bank fold script"]
fn two_banks_of_different_shapes_link_into_one_receipt() {
    let dir = std::env::var("SOLANA_STEP_DIR").expect("SOLANA_STEP_DIR");
    let names = ["rollback", "fill"];
    let keys: Vec<(Vec<u8>, Vec<u8>)> = names
        .iter()
        .map(|n| {
            (
                std::fs::read(format!("{dir}/solana_bank_step_{n}.shape")).unwrap(),
                std::fs::read(format!("{dir}/solana_bank_key_{n}.slcl")).unwrap(),
            )
        })
        .collect();
    let key = |shape: &[u8]| -> Vec<u8> {
        keys.iter().find(|(s, _)| s == shape).map(|(_, k)| k.clone()).expect("a key computed from this shape")
    };

    let (rollback, rollback_ms) = prove_named_bank(&dir, "rollback", 0xB7);
    let (fill, fill_ms) = prove_named_bank(&dir, "fill", 0xB8);
    let frozen = placed(&std::fs::read(format!("{dir}/solana_bank_step_fill.vec")).unwrap()).2.to_vec();
    let claims = [rollback, fill];

    let chain = receive(&claims, &key).unwrap();
    assert_eq!(chain.banks, 2);
    assert_eq!(chain.last_child, frozen, "the receipt ends at fill's frozen bank hash");

    // The second bank's proof under the first bank's key.
    let mut under_first = BankClaim { shape: claims[0].shape.clone(), io: claims[1].io.clone(), proof: claims[1].proof.clone() };
    assert!(receive(std::slice::from_ref(&under_first), &key).is_err());
    under_first.shape = claims[1].shape.clone();
    assert!(receive(std::slice::from_ref(&under_first), &key).is_ok());
    // A changed public word of either claim (the signature count of the first, the last blockhash
    // of the second).
    for (k, w) in [(0, 8), (1, 17)] {
        let mut changed: Vec<BankClaim> =
            claims.iter().map(|c| BankClaim { shape: c.shape.clone(), io: c.io.clone(), proof: c.proof.clone() }).collect();
        changed[k].io[w] ^= 1;
        assert!(receive(&changed, &key).is_err(), "bank {k}, public word {w} changed");
    }
    // The same two claims in the other order do not link.
    let swapped: Vec<BankClaim> =
        claims.iter().rev().map(|c| BankClaim { shape: c.shape.clone(), io: c.io.clone(), proof: c.proof.clone() }).collect();
    assert!(receive(&swapped, &key).is_err());

    for (name, (key_bytes, key_ms, verify_ms)) in names.iter().zip(&chain.costs) {
        println!("bank {name}, receiving: key {key_bytes} B, load key and build plan {key_ms:.0} ms, verify {verify_ms:.1} ms");
    }
    let (steps, joins) = fold_applications(&std::fs::read(format!("{dir}/solana_fold_2.script")).unwrap());
    println!(
        "receipt of {} banks, {} -> {}: prove {:.1} ms, verify {:.1} ms, proofs {} B, keys {} B \
         (Everyday80, DSIG_THREADS {:?}); the fold of the same two banks (solana_fold_2.script): \
         {steps} Step and {joins} Join applications",
        chain.banks,
        hex(&chain.first_parent),
        hex(&chain.last_child),
        rollback_ms + fill_ms,
        chain.costs.iter().map(|c| c.2).sum::<f64>(),
        claims.iter().map(|c| c.proof.len()).sum::<usize>(),
        chain.costs.iter().map(|c| c.0).sum::<usize>(),
        std::env::var("DSIG_THREADS").ok(),
    );
}
