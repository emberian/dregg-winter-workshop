//! Where the bytes and the milliseconds of a small proof go.
//!
//! `floor <circuit> <reps> [modes]`: proves one Lean-emitted slab circuit in each mode and prints
//! every part of the proof's wire bytes, the opening's shape (table size, rate, folds, final
//! size, queries, grinding, digest width), the table's make-up (data words, mask slots, uniform
//! rows, pad blocks) and the median prove and verify times over `reps` warm runs.
//!
//! Circuits: `buyer` / `seller` (the blinded-port legs, `crate::blinded_port`), or
//! `file:<slbc>:<pub>:<wit>` (little-endian `u64` words, as the EVM template artifacts are).
//! Modes (comma list, default all): `h80` / `h80c` (hiding Everyday80, off chain / chain),
//! `h128` (hiding Standard128), `t80` / `t80c` (transparent Everyday80), `t128` / `t128c`
//! (transparent Common128), `mv` (MicroVoleith Fast128, word-AND circuits only), `w` (the witness
//! as the proof, checked by the compiled Lean check of `dsig_slab::witness_proof`), `b<N>` (`N`
//! instances in one hiding batch).
//!
//! `DSIG_SLAB_TRACE=1 DSIG_PCS_TRACE=1` print each phase's wall time on stderr.
//!
//! `cargo run --profile measure -p dsig-slab --example floor -- buyer 5`

use std::time::Instant;

use dsig_binfield::pcs::{BinPcsParams, BinPcsProof};
use dsig_binfield::pcs_plan::Destination;
use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_field::rng::XofRng;
use dsig_slab::blinded_port::{
    BLIND_PORT_DOMAIN_BYTE, BUYER_LEG_SLBC, SELLER_LEG_SLBC, compute_blinded_port_anchor, digest50_pub_words,
    encode_blinded_port_preimage, salt_words, turboshake12_commit_trace,
};
use dsig_slab::micro_voleith::{MicroVoleithProfile, MicroVoleithProver};
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, SlabBatchItem, SlabCircuitProof, SlabCircuitTransparentProof, prove_slab_circuit, prove_slab_circuit_batch,
    prove_slab_circuit_transparent, verify_slab_circuit, verify_slab_circuit_batch, verify_slab_circuit_transparent,
};
use dsig_slab::witness_proof::{
    SlabWitnessProof, prove_slab_witness, transparent_bytes_floor, verify_slab_witness, witness_is_smaller,
};
use dsig_slab::zk::{PlanChoice, ZkSlabOpening, resolve_uniform_plan, uniform_target};

const CONTEXT: &[u8] = b"floor";

fn le_words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
}

/// A blinded-port leg's circuit, public words and witness (`blinded_port` tests' fixture).
fn leg(slbc: &[u8], inner: Vec<u64>, port: [usize; 3]) -> (LoadedSlabCircuit, Vec<u64>, Vec<u64>) {
    let circuit = LoadedSlabCircuit::from_slbc_bytes(slbc).expect("leg loads");
    let salt = [0x5au8; 32];
    let y: Vec<u64> = port.iter().map(|&i| inner[i]).collect();
    let anchor = compute_blinded_port_anchor(&y, &salt);
    let trace = turboshake12_commit_trace(&encode_blinded_port_preimage(&y, &salt), BLIND_PORT_DOMAIN_BYTE).unwrap();
    let witness = [inner.as_slice(), &salt_words(&salt), &trace].concat();
    (circuit, digest50_pub_words(&anchor).to_vec(), witness)
}

fn load(spec: &str) -> (LoadedSlabCircuit, Vec<u64>, Vec<u64>) {
    let y = [0xA55E_0042u64, 12_500, 4200];
    match spec {
        "buyer" => leg(BUYER_LEG_SLBC, vec![900_000, 900_000 - y[1], 50_000 - y[1], y[0], y[1], y[2], 50_000], [3, 4, 5]),
        "seller" => leg(SELLER_LEG_SLBC, vec![y[0], y[1], y[2], 3_000_000, 3_000_000 + y[1], 0], [0, 1, 2]),
        s => {
            let parts: Vec<&str> = s.strip_prefix("file:").expect("buyer, seller or file:<slbc>:<pub>:<wit>").split(':').collect();
            let read = |p: &str| std::fs::read(p).unwrap_or_else(|e| panic!("{p}: {e}"));
            let circuit = LoadedSlabCircuit::from_slbc_bytes(&read(parts[0])).expect("circuit loads");
            (circuit, le_words(&read(parts[1])), le_words(&read(parts[2])))
        }
    }
}

fn slbc_bytes(spec: &str) -> Vec<u8> {
    match spec {
        "buyer" => BUYER_LEG_SLBC.to_vec(),
        "seller" => SELLER_LEG_SLBC.to_vec(),
        s => std::fs::read(s.strip_prefix("file:").unwrap().split(':').next().unwrap()).unwrap(),
    }
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

fn part(name: &str, bytes: usize) {
    println!("  {name:<44} {bytes:>9} B");
}

/// Every field of a `BinPcsProof`'s wire form, the count words lumped as framing.
fn pcs_parts(pcs: &BinPcsProof, params: Option<&BinPcsParams>) -> usize {
    let w = pcs.digest_width.bytes();
    let e = 40;
    let lanes = pcs.lane_evals.len() * 64 * e;
    let sumcheck = pcs.sumcheck.len() * 2 * e;
    let fold = pcs.fold_terms.len() * 2 * e;
    let roots = pcs.inner_roots.len() * w;
    let fin = pcs.final_coeffs.len() * e;
    part(&format!("opening: lane evals ({} claims x 64)", pcs.lane_evals.len()), lanes);
    part(&format!("opening: sum-check ({} rounds)", pcs.sumcheck.len()), sumcheck);
    part(&format!("opening: fold terms ({} rounds)", pcs.fold_terms.len()), fold);
    part(&format!("opening: inner roots ({})", pcs.inner_roots.len()), roots);
    part(&format!("opening: final polynomial ({} coeffs)", pcs.final_coeffs.len()), fin);
    let mut sum = lanes + sumcheck + fold + roots + fin + 8;
    for (i, op) in pcs.openings.iter().enumerate() {
        let k = params.map_or(0, |p| p.fold_schedule[i]);
        let fibers = op.base_fibers.len() * 8 + op.ext_fibers.len() * e;
        let nf = if k > 0 { (op.base_fibers.len() + op.ext_fibers.len()) as f64 / (1usize << k) as f64 } else { 0.0 };
        part(&format!("opening: stage {i} fibers ({} base, {} ext; ~{nf:.0} fibers)", op.base_fibers.len(), op.ext_fibers.len()), fibers);
        part(&format!("opening: stage {i} siblings ({} x {w} B)", op.siblings.len()), op.siblings.len() * w);
        sum += fibers + op.siblings.len() * w;
    }
    let canopy: usize = pcs.canopies.iter().map(|c| c.len() * w).sum();
    if canopy > 0 {
        part("opening: canopies", canopy);
    }
    part("opening: pow nonce", 8);
    let wire = pcs.to_bytes().len();
    part("opening: count words", wire - sum - canopy);
    wire
}

fn shape(params: &BinPcsParams) -> String {
    format!(
        "2^{} bits, rate 1/{}, folds {:?}, final 2^{}, {} queries, {} pow bits, {} B digests",
        params.bit_vars,
        1usize << params.log_inv_rate,
        params.fold_schedule,
        params.final_vars,
        params.queries,
        params.pow_bits,
        params.digest_width().bytes()
    )
}

fn hidden_report(circuit: &LoadedSlabCircuit, pub_io: &[u64], profile: BinZkProfile, dest: Destination, proof: &SlabCircuitProof) {
    let plan = circuit.build_plan(pub_io).unwrap();
    let shapes = plan.hidden_shapes();
    let names: Vec<String> = std::iter::once("word rows".to_string())
        .chain(plan.mul_cos.iter().map(|_| "multiplier".to_string()))
        .chain(plan.shout_cos.iter().map(|_| "lookup".to_string()))
        .chain(plan.arx_cos.iter().map(|_| "arx".to_string()))
        .chain(plan.call_cos.iter().map(|_| "keccak call".to_string()))
        .chain(std::iter::once("wiring".to_string()))
        .collect();
    let cop_slots: usize = shapes.iter().map(|s| s.slots().max(1)).sum();
    let (uplan, reserved) =
        resolve_uniform_plan(&plan.layout, cop_slots, uniform_target(profile), &PlanChoice::Table(dest)).unwrap();
    let p = &uplan.params;
    println!("  table: logical 2^{} bits ({} words, {} segments); committed {}", plan.layout.bit_vars(), plan.layout.words(), plan.layout.segments().len(), shape(p));
    let rows = 1usize << p.fold_schedule[0];
    let row_words = 1usize << (p.bit_vars - 6 - p.fold_schedule[0]);
    println!(
        "  make-up: {} rows of {} words; {} uniform rows ({} words), {} pad blocks of {} words ({} words); mask bank {} slots ({} coprocessor + {} claim batch) = {} words; data {} words; pieces {}",
        rows,
        row_words,
        uplan.uniform_rows,
        uplan.uniform_rows * row_words,
        rows - uplan.uniform_rows,
        1usize << uplan.pad_bits,
        (rows - uplan.uniform_rows) << uplan.pad_bits,
        cop_slots + 2 * p.bit_vars,
        cop_slots,
        2 * p.bit_vars,
        5 * (cop_slots + 2 * p.bit_vars),
        circuit.num_words(),
        reserved.pieces()
    );
    for (n, s) in names.iter().zip(&shapes) {
        println!("    {n}: {} sends, {} products -> {} slots", s.sends, s.products, s.slots());
    }
    let and_inner = proof.and_proof.inner();
    part(&format!("word rows: outer zerocheck ({} rounds)", and_inner.outer.len()), 40 * and_inner.outer.iter().map(Vec::len).sum::<usize>());
    part("word rows: finals A B C + segment value", 40 * 4);
    part(&format!("word rows: inner sum-check ({} rounds)", and_inner.inner.len()), 80 * and_inner.inner.len());
    part("word rows: hiding products/cross/opened", proof.and_proof.added_bytes());
    for (i, m) in proof.mul_proofs.iter().enumerate() {
        part(&format!("multiplier {i}"), m.inner().byte_len());
        part(&format!("multiplier {i}: hiding products"), m.added_bytes());
    }
    for (i, m) in proof.shout_proofs.iter().enumerate() {
        part(&format!("lookup {i}"), m.inner().byte_len());
        part(&format!("lookup {i}: hiding products"), m.added_bytes());
    }
    for (i, m) in proof.arx_proofs.iter().enumerate() {
        part(&format!("arx {i}"), m.inner().to_bytes().len());
        part(&format!("arx {i}: hiding products"), m.added_bytes());
    }
    for (i, m) in proof.call_proofs.iter().enumerate() {
        part(&format!("call {i}"), m.byte_len());
    }
    let wiring = proof.wiring_proof.inner();
    part(&format!("wiring ({} parts, {} rounds)", wiring.parts.len(), wiring.parts.iter().map(|p| p.rounds.len()).sum::<usize>()), wiring.byte_len());
    part("wiring: hiding products", proof.wiring_proof.added_bytes());
    let ZkSlabOpening::Uniform(o) = &proof.opening;
    part("opening: header (counts, root)", 3 * 8 + o.pcs.digest_width.bytes());
    part(&format!("claim batch ({} rounds + value)", o.batch.rounds.len()), o.batch.byte_len());
    pcs_parts(&o.pcs, Some(p));
}

fn transparent_report(circuit: &LoadedSlabCircuit, pub_io: &[u64], target: BinTarget, dest: Destination, proof: &SlabCircuitTransparentProof) {
    let plan = circuit.build_plan(pub_io).unwrap();
    let params = BinPcsParams::for_destination(plan.layout.committed_vars(), target, dest).unwrap();
    println!("  table: {} words ({} segments); {}", plan.layout.words(), plan.layout.segments().len(), shape(&params));
    let w = &proof.word_proof;
    part(&format!("word rows: outer zerocheck ({} rounds)", w.outer.len()), 40 * w.outer.iter().map(Vec::len).sum::<usize>());
    part("word rows: finals A B C + segment value", 40 * 4);
    part(&format!("word rows: inner sum-check ({} rounds)", w.inner.len()), 80 * w.inner.len());
    for (i, m) in proof.mul_proofs.iter().enumerate() {
        part(&format!("multiplier {i}"), m.byte_len());
    }
    for (i, m) in proof.shout_proofs.iter().enumerate() {
        part(&format!("lookup {i}"), m.to_bytes().len());
    }
    for (i, m) in proof.arx_proofs.iter().enumerate() {
        part(&format!("arx {i}"), m.to_bytes().len());
    }
    for (i, m) in proof.call_proofs.iter().enumerate() {
        part(&format!("call {i}"), m.byte_len());
    }
    let wiring = &proof.wiring_proof;
    part(&format!("wiring ({} parts, {} rounds)", wiring.parts.len(), wiring.parts.iter().map(|p| p.rounds.len()).sum::<usize>()), wiring.byte_len());
    part("opening: header (counts, root)", 2 * 8 + proof.opening.pcs.digest_width.bytes());
    if let Some(b) = &proof.opening.batch {
        part("claim batch", b.byte_len());
    }
    pcs_parts(&proof.opening.pcs, Some(&params));
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let spec = args.get(1).map_or("buyer", String::as_str);
    let reps: usize = args.get(2).map_or(5, |s| s.parse().unwrap());
    let modes: Vec<String> = args
        .get(3)
        .map_or("h80,h80c,h128,t80,t80c,t128,t128c,mv,w", String::as_str)
        .split(',')
        .map(str::to_string)
        .collect();
    let (circuit, pub_io, witness) = load(spec);
    circuit.check_witness(&pub_io, &witness).expect("witness satisfies the circuit");
    println!(
        "circuit {spec}: {} words, {} public words, word-AND only: {}, profile {}, threads {}",
        circuit.num_words(),
        circuit.pub_io_len(),
        circuit.is_word_and_only(),
        if cfg!(debug_assertions) { "debug assertions ON" } else { "no debug assertions" },
        dsig_field::par::threads()
    );
    for mode in &modes {
        let mut rng = XofRng::from_seed([0x71; 32]);
        let (mut prove_ms, mut verify_ms) = (Vec::new(), Vec::new());
        match mode.as_str() {
            "h80" | "h80c" | "h128" => {
                let profile = if mode == "h128" { BinZkProfile::Standard128 } else { BinZkProfile::Everyday80 };
                let dest = if mode == "h80c" { Destination::Chain } else { Destination::Offchain };
                let mut last = None;
                for _ in 0..reps {
                    let t = Instant::now();
                    let proof = prove_slab_circuit(&circuit, &pub_io, &witness, CONTEXT, profile, dest, &mut rng).unwrap();
                    prove_ms.push(t.elapsed().as_secs_f64() * 1e3);
                    let t = Instant::now();
                    verify_slab_circuit(&circuit, &pub_io, CONTEXT, profile, dest, &proof).unwrap();
                    verify_ms.push(t.elapsed().as_secs_f64() * 1e3);
                    last = Some(proof);
                }
                let proof = last.unwrap();
                println!("MODE {mode}: hiding {profile:?} {dest:?}: {} B, prove {:.2} ms, verify {:.2} ms", proof.byte_len(), median(prove_ms), median(verify_ms));
                hidden_report(&circuit, &pub_io, profile, dest, &proof);
            }
            "t80" | "t80c" | "t128" | "t128c" => {
                let target = if mode.starts_with("t80") { BinTarget::Everyday80 } else { BinTarget::Common128 };
                let dest = if mode.ends_with('c') { Destination::Chain } else { Destination::Offchain };
                let mut last = None;
                for _ in 0..reps {
                    let t = Instant::now();
                    let proof = prove_slab_circuit_transparent(&circuit, &pub_io, &witness, CONTEXT, target, dest, &mut rng).unwrap();
                    prove_ms.push(t.elapsed().as_secs_f64() * 1e3);
                    let t = Instant::now();
                    verify_slab_circuit_transparent(&circuit, &pub_io, CONTEXT, target, dest, &proof).unwrap();
                    verify_ms.push(t.elapsed().as_secs_f64() * 1e3);
                    last = Some(proof);
                }
                let proof = last.unwrap();
                println!("MODE {mode}: transparent {target:?} {dest:?}: {} B, prove {:.2} ms, verify {:.2} ms", proof.byte_len(), median(prove_ms), median(verify_ms));
                transparent_report(&circuit, &pub_io, target, dest, &proof);
            }
            "mv" => {
                if !circuit.is_word_and_only() {
                    println!("MODE mv: skipped (not a word-AND circuit)");
                    continue;
                }
                let sys = circuit.word_system();
                let pairs: Vec<(usize, u64)> = circuit.pub_io_words().iter().copied().zip(pub_io.iter().copied()).collect();
                let mut last = None;
                for _ in 0..reps {
                    let t = Instant::now();
                    let proof = MicroVoleithProver::prove_word_system_with_rng(MicroVoleithProfile::Fast128, sys, &pairs, &witness, CONTEXT, &mut rng).unwrap();
                    prove_ms.push(t.elapsed().as_secs_f64() * 1e3);
                    let t = Instant::now();
                    MicroVoleithProver::verify_word_system(MicroVoleithProfile::Fast128, sys, &pairs, CONTEXT, &proof).unwrap();
                    verify_ms.push(t.elapsed().as_secs_f64() * 1e3);
                    last = Some(proof);
                }
                let p = last.unwrap();
                println!("MODE mv: MicroVoleith Fast128: {} B, prove {:.2} ms, verify {:.2} ms", p.byte_len(), median(prove_ms), median(verify_ms));
                let corr: usize = p.corrections.iter().map(|c| c.len() * 8).sum();
                part(&format!("corrections ({} x {} words)", p.corrections.len(), p.corrections.first().map_or(0, Vec::len)), corr);
                part(&format!("d words ({})", p.d_words.len()), 8 * p.d_words.len());
                part(&format!("u tilde ({})", p.u_tilde.len()), 40 * p.u_tilde.len());
                part("GGM siblings", p.siblings.len());
                part("hidden leaf commitments", p.hidden_coms.len());
                part("chall3, iv, a b tilde, grind, framing", p.byte_len() - corr - 8 * p.d_words.len() - 40 * p.u_tilde.len() - p.siblings.len() - p.hidden_coms.len());
            }
            "w" => {
                // The witness as the proof, checked by the compiled Lean check (`witness_proof`).
                let slbc = slbc_bytes(spec);
                let mut last = None;
                for _ in 0..reps {
                    let t = Instant::now();
                    let proof = prove_slab_witness(&slbc, &pub_io, &witness).unwrap();
                    let bytes = proof.to_bytes();
                    prove_ms.push(t.elapsed().as_secs_f64() * 1e3);
                    let t = Instant::now();
                    let back = SlabWitnessProof::from_bytes(&bytes).unwrap();
                    verify_slab_witness(&slbc, &pub_io, &back).unwrap();
                    verify_ms.push(t.elapsed().as_secs_f64() * 1e3);
                    last = Some(bytes.len());
                }
                println!("MODE w: witness checked by Lean: {} B, prove {:.4} ms, decode and verify {:.4} ms", last.unwrap(), median(prove_ms), median(verify_ms));
                for (target, dest) in [(BinTarget::Everyday80, Destination::Offchain), (BinTarget::Everyday80, Destination::Chain), (BinTarget::Common128, Destination::Offchain)] {
                    println!(
                        "  transparent floor at {target:?} {dest:?}: {} B; witness chosen: {}",
                        transparent_bytes_floor(&circuit, &pub_io, target, dest).unwrap(),
                        witness_is_smaller(&circuit, &slbc, &pub_io, target, dest).unwrap()
                    );
                }
            }
            m if m.starts_with('b') => {
                // `b<N>`: N instances of the circuit in one hiding batch (Everyday80, off chain).
                let n: usize = m[1..].parse().expect("b<N>");
                let contexts: Vec<Vec<u8>> = (0..n).map(|i| format!("floor-{i}").into_bytes()).collect();
                let items: Vec<SlabBatchItem<'_>> =
                    contexts.iter().map(|c| SlabBatchItem { circuit: &circuit, pub_io: &pub_io, context: c }).collect();
                let wits: Vec<&[u64]> = vec![witness.as_slice(); n];
                let (profile, dest) = (BinZkProfile::Everyday80, Destination::Offchain);
                let mut last = None;
                for _ in 0..reps {
                    let t = Instant::now();
                    let proof = prove_slab_circuit_batch(&items, &wits, profile, dest, &mut rng).unwrap();
                    prove_ms.push(t.elapsed().as_secs_f64() * 1e3);
                    let t = Instant::now();
                    verify_slab_circuit_batch(&items, profile, dest, &proof).unwrap();
                    verify_ms.push(t.elapsed().as_secs_f64() * 1e3);
                    last = Some(proof);
                }
                let proof = last.unwrap();
                let ZkSlabOpening::Uniform(o) = &proof.opening;
                let members: usize = proof.members.iter().map(|m| m.byte_len()).sum();
                println!(
                    "MODE {m}: hiding batch of {n}: {} B ({} B a member), prove {:.2} ms, verify {:.2} ms; members {} B, wiring {} B, opening {} B at 2^{} bits",
                    proof.byte_len(),
                    proof.byte_len() / n,
                    median(prove_ms),
                    median(verify_ms),
                    members,
                    proof.wiring_proof.inner().byte_len() + proof.wiring_proof.added_bytes(),
                    proof.opening.byte_len(),
                    o.pcs.sumcheck.len() + 6
                );
            }
            m => panic!("unknown mode {m}"),
        }
    }
}
