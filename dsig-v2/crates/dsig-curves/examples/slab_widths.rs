//! A whole slab-circuit proof at either challenge field, transparent or hiding: an emitted
//! circuit's commitment, word rows (`WordAndCo`), multipliers (`IntMulCo`), wiring and opening,
//! for `Destination::Offchain` at Everyday80 (`BinTarget::Everyday80` transparent, with the direct
//! opening; `BinZkProfile::Everyday80` hiding, with the masks, the padded claim batch and the
//! uniform opening). Prints the prove time per run (the first run, which builds the field's
//! tables, is not timed), the verify time, the proof's bytes by part and its digest, and the
//! carryless-multiply tier that ran (`DSIG_CLMUL`, else the widest the CPU has); with
//! `DSIG_SLAB_TRACE=1` the prover prints its phases.
//!
//! `slab_widths <320|192> <circuit> [runs] [transparent|hiding]`, the circuit an emitted name
//! (`bench_mul_1024`, `bench_mul_4096`, `fieldmul_chain_32`, ...), transparent unless `hiding`. One
//! process per field, circuit and mode, so that `perf stat -e instructions:u,cycles:u` counts one
//! configuration. `SLAB_ARTIFACTS=<dir>` reads the emitted circuits from `<dir>` (a binary run away
//! from the tree it was built in).

use dsig_binfield::{BinExt, BinExt192, BinTarget, BinZkProfile, Destination};
use dsig_curves::{Artifact, Recipe, curve_hints};
use dsig_field::rng::XofRng;
use dsig_slab::intmul::MulField;
use dsig_slab::slab_circuit::{
    LoadedSlabCircuit, prove_slab_circuit_at, prove_slab_circuit_transparent_at, verify_slab_circuit_at,
    verify_slab_circuit_transparent_at,
};

/// The circuit `name` from `SLAB_ARTIFACTS` (a directory holding `<name>.slbc[.gz]` and
/// `<name>.wrec[.gz]`) when it is set, else from the crate's artifact directory.
fn load(name: &str) -> Artifact {
    let Ok(dir) = std::env::var("SLAB_ARTIFACTS") else { return Artifact::load(name).unwrap_or_else(|e| panic!("{name}: {e}")) };
    let read = |ext: &str| -> Vec<u8> {
        let path = format!("{dir}/{name}.{ext}");
        match std::fs::File::open(format!("{path}.gz")) {
            Ok(f) => {
                let mut out = Vec::new();
                std::io::Read::read_to_end(&mut flate2::read::GzDecoder::new(f), &mut out).unwrap();
                out
            }
            Err(_) => std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}")),
        }
    };
    Artifact { slbc: read("slbc"), wrec: read("wrec") }
}

/// The first proof (untimed) and the sorted times in milliseconds of `runs` more, each the same
/// proof.
fn timed<P: PartialEq + core::fmt::Debug>(runs: usize, prove: impl Fn() -> P) -> (P, Vec<f64>) {
    let proof = prove();
    let mut times = Vec::with_capacity(runs);
    for _ in 0..runs {
        let t0 = std::time::Instant::now();
        let p = prove();
        times.push(t0.elapsed().as_secs_f64() * 1e3);
        assert_eq!(p, proof, "the prover is deterministic");
    }
    times.sort_by(f64::total_cmp);
    (proof, times)
}

fn digest(bytes: &[u8]) -> String {
    let mut digest = [0u8; 32];
    dsig_field::keccak::turboshake256(bytes, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

fn run<E: MulField>(name: &str, runs: usize, hiding: bool) {
    let a = load(name);
    let c = LoadedSlabCircuit::from_slbc_bytes(&a.slbc).unwrap();
    let r = Recipe::from_bytes(&a.wrec).unwrap();
    let mut rng = XofRng::from_seed([77; 32]);
    let inputs: Vec<u64> = (0..r.input_words).map(|_| rng.next_u64()).collect();
    let w = r.run(&inputs, &curve_hints).unwrap();
    let io: Vec<u64> = c.pub_io_words().iter().map(|&i| w[i]).collect();
    c.check_witness(&io, &w).unwrap();
    let plan = c.build_plan_at::<E>(&io).unwrap();
    let (table_bits, muls) = (plan.layout.bit_vars(), plan.mul_cos.iter().map(|m| m.rows()).sum::<usize>());
    let (dest, ctx) = (Destination::Offchain, b"slab-widths".as_slice());
    let tier = std::env::var("DSIG_CLMUL").unwrap_or_else(|_| dsig_binfield::clmul::clmul_tiers()[0].to_string());
    let mode = if hiding { "hiding" } else { "transparent" };
    let head = format!("field {} mode {mode} clmul {tier} circuit {name} table 2^{table_bits} bits mul_rows {muls} runs {runs}", E::BITS);
    let line = |times: &[f64], verify_ms: f64, bytes: &[u8], parts: String| {
        println!(
            "{head} prove_ms min {:.3} median {:.3} max {:.3} verify_ms {verify_ms:.3} proof_bytes {} {parts} digest {}",
            times[0],
            times[times.len() / 2],
            times[times.len() - 1],
            bytes.len(),
            digest(bytes),
        )
    };
    if hiding {
        let profile = BinZkProfile::Everyday80;
        let (proof, times) = timed(runs, || prove_slab_circuit_at::<E>(&c, &io, &w, ctx, profile, dest, &mut XofRng::from_seed([7; 32])).unwrap());
        let t0 = std::time::Instant::now();
        verify_slab_circuit_at::<E>(&c, &io, ctx, profile, dest, &proof).unwrap();
        let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
        let parts = format!(
            "word {} mul {} wiring {} opening {} (claim batch {})",
            proof.and_proof.inner().byte_len() + proof.and_proof.added_bytes(),
            proof.mul_proofs.iter().map(|m| m.inner().byte_len() + m.added_bytes()).sum::<usize>(),
            proof.wiring_proof.inner().byte_len() + proof.wiring_proof.added_bytes(),
            proof.opening.byte_len(),
            proof.opening.batch_byte_len(),
        );
        line(&times, verify_ms, &proof.to_bytes(), parts);
    } else {
        let target = BinTarget::Everyday80;
        let (proof, times) = timed(runs, || prove_slab_circuit_transparent_at::<E>(&c, &io, &w, ctx, target, dest, &mut XofRng::from_seed([7; 32])).unwrap());
        let t0 = std::time::Instant::now();
        verify_slab_circuit_transparent_at::<E>(&c, &io, ctx, target, dest, &proof).unwrap();
        let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
        let parts = format!(
            "word {} mul {} wiring {} opening {}",
            proof.word_proof.byte_len(),
            proof.mul_proofs.iter().map(|m| m.byte_len()).sum::<usize>(),
            proof.wiring_proof.byte_len(),
            proof.opening.byte_len(),
        );
        line(&times, verify_ms, &proof.to_bytes(), parts);
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let usage = "usage: slab_widths <320|192> <circuit> [runs] [transparent|hiding]";
    let field: usize = args.get(1).and_then(|s| s.parse().ok()).expect(usage);
    let name = args.get(2).expect(usage);
    let runs: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(5).max(1);
    let hiding = match args.get(4).map(String::as_str) {
        None | Some("transparent") => false,
        Some("hiding") => true,
        Some(_) => panic!("{usage}"),
    };
    match field {
        320 => run::<BinExt>(name, runs, hiding),
        192 => run::<BinExt192>(name, runs, hiding),
        _ => panic!("{usage}"),
    }
}
