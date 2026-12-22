//! A whole slab-circuit proof at either challenge field, transparent or hiding: an emitted
//! circuit's commitment, word rows (`WordAndCo`), multipliers (`IntMulCo`), wiring and opening,
//! at a tier and destination (`Everyday80` and `Destination::Offchain` unless named: the
//! transparent target with the direct opening; the hiding profile with the masks, the padded claim
//! batch and the uniform opening). Prints the prove time per run (the first run, which builds the field's
//! tables, is not timed), the verify time, the proof's bytes by part and its digest, and the
//! carryless-multiply tier that ran (`DSIG_CLMUL`, else the widest the CPU has); with
//! `DSIG_SLAB_TRACE=1` the prover prints its phases.
//!
//! `slab_widths <320|192> <circuit> [runs] [transparent|hiding] [e80|c128|s128] [offchain|chain] [cpu|gpu]`
//! (`s128` is `Qrom128` transparent and `Standard128` hiding, at `GF(2^320)` only), the circuit an emitted name
//! (`bench_mul_1024`, `bench_mul_4096`, `bench_read_4096`, `fieldmul_chain_32`, ...), transparent
//! unless `hiding`. One process per field, circuit and mode, so that
//! `perf stat -e instructions:u,cycles:u` counts one configuration. `SLAB_ARTIFACTS=<dir>` reads the
//! emitted circuits from `<dir>` (a binary run away from the tree it was built in). The inputs are
//! random words, bytes for the byte-lookup circuits (`bench_read_*`, whose inputs are addresses into
//! a 256-entry table, as `unit_costs`' `measure_byte_lookups` draws them).
//!
//! `gpu` (a build with `--features vulkan`) times the same proofs on the CPU and then on the Vulkan
//! device, one line each, requires the device's proof to be the CPU's, and prints the device's
//! sessions and kernel time.
//!
//! `slab_widths rows <path.slcl>` proves nothing: it loads a call circuit (the Solana bank step) and
//! lists its multiplication rows by shape with their counts, whether each is exact at 192 and 320
//! bits and whether its weights fit 192 bits, the coprocessors of its plan at `GF(2^320)`, and what
//! building its plan at `GF(2^192)` gives.

use dsig_binfield::{BinExt, BinExt192, BinTarget, BinZkProfile, Destination};
use dsig_curves::{Artifact, Recipe, curve_hints};
use dsig_field::rng::XofRng;
use dsig_slab::intmul::{MulField, SumShape, WEIGHT_ONE};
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

/// Where the proofs are made.
enum Prover {
    Cpu,
    #[cfg(feature = "vulkan")]
    Gpu(dsig_slab::gpu::GpuService),
}

impl Prover {
    fn new(name: Option<&str>) -> Option<Self> {
        match name {
            None | Some("cpu") => Some(Prover::Cpu),
            #[cfg(feature = "vulkan")]
            Some("gpu") => Some(Prover::Gpu(dsig_slab::gpu::GpuService::start().expect("a Vulkan device"))),
            #[cfg(not(feature = "vulkan"))]
            Some("gpu") => panic!("gpu needs a build with --features vulkan"),
            Some(_) => None,
        }
    }

    /// [`timed`] on the CPU, and then on the device when there is one: the same proof.
    fn timed<P: PartialEq + core::fmt::Debug>(&self, runs: usize, prove: impl Fn() -> P) -> (P, Vec<(&'static str, Vec<f64>)>) {
        #[cfg(feature = "vulkan")]
        dsig_slab::gpu::set_gpu_policy(dsig_slab::gpu::GpuPolicy::Off);
        let (proof, times) = timed(runs, &prove);
        #[cfg_attr(not(feature = "vulkan"), allow(unused_mut))]
        let mut lines = vec![("cpu", times)];
        #[cfg(feature = "vulkan")]
        if let Prover::Gpu(service) = self {
            let client = service.client();
            let on_device = || dsig_slab::gpu::try_with_gpu(&client, &prove).expect("a GPU scope");
            let (made, stats) = on_device();
            assert_eq!(made, proof, "the device's proof is the CPU's");
            assert_eq!(stats.cpu_fallbacks, 0);
            println!("device {}: {stats:?}", client.info().name);
            let (made, times) = timed(runs, || on_device().0);
            assert_eq!(made, proof, "the device's proof is the CPU's");
            lines.push(("gpu", times));
        }
        (proof, lines)
    }
}

fn digest(bytes: &[u8]) -> String {
    let mut digest = [0u8; 32];
    dsig_field::keccak::turboshake256(bytes, dsig_field::keccak::DOMAIN_GATE_TABLE, &mut digest);
    digest.iter().map(|b| format!("{b:02x}")).collect()
}

fn run<E: MulField>(prover: &Prover, name: &str, runs: usize, hiding: bool, (tier_name, target, profile): (&str, BinTarget, BinZkProfile), dest: Destination) {
    let a = load(name);
    let c = LoadedSlabCircuit::from_slbc_bytes(&a.slbc).unwrap();
    let r = Recipe::from_bytes(&a.wrec).unwrap();
    let mut rng = XofRng::from_seed([77; 32]);
    let mask = if name.starts_with("bench_read") { 0xFF } else { u64::MAX };
    let inputs: Vec<u64> = (0..r.input_words).map(|_| rng.next_u64() & mask).collect();
    let w = r.run(&inputs, &curve_hints).unwrap();
    let io: Vec<u64> = c.pub_io_words().iter().map(|&i| w[i]).collect();
    c.check_witness(&io, &w).unwrap();
    let plan = c.build_plan_at::<E>(&io).unwrap();
    let (table_bits, muls) = (plan.layout.bit_vars(), plan.mul_cos.iter().map(|m| m.rows()).sum::<usize>());
    let ctx = b"slab-widths".as_slice();
    let tier = std::env::var("DSIG_CLMUL").unwrap_or_else(|_| dsig_binfield::clmul::clmul_tiers()[0].to_string());
    let mode = if hiding { "hiding" } else { "transparent" };
    let head = format!(
        "field {} tier {tier_name} dest {dest:?} mode {mode} clmul {tier} circuit {name} table 2^{table_bits} bits mul_rows {muls} runs {runs}",
        E::BITS
    );
    let line = |(by, times): &(&str, Vec<f64>), verify_ms: f64, bytes: &[u8], parts: &str| {
        println!(
            "{head} prover {by} prove_ms min {:.3} median {:.3} max {:.3} verify_ms {verify_ms:.3} proof_bytes {} {parts} digest {}",
            times[0],
            times[times.len() / 2],
            times[times.len() - 1],
            bytes.len(),
            digest(bytes),
        )
    };
    if hiding {
        let (proof, times) = prover.timed(runs, || prove_slab_circuit_at::<E>(&c, &io, &w, ctx, profile, dest, &mut XofRng::from_seed([7; 32])).unwrap());
        let t0 = std::time::Instant::now();
        verify_slab_circuit_at::<E>(&c, &io, ctx, profile, dest, &proof).unwrap();
        let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
        let parts = format!(
            "word {} mul {} lookup {} wiring {} opening {} (claim batch {})",
            proof.and_proof.inner().byte_len() + proof.and_proof.added_bytes(),
            proof.mul_proofs.iter().map(|m| m.inner().byte_len() + m.added_bytes()).sum::<usize>(),
            proof.shout_proofs.iter().map(|s| s.inner().byte_len() + s.added_bytes()).sum::<usize>(),
            proof.wiring_proof.inner().byte_len() + proof.wiring_proof.added_bytes(),
            proof.opening.byte_len(),
            proof.opening.batch_byte_len(),
        );
        times.iter().for_each(|t| line(t, verify_ms, &proof.to_bytes(), &parts));
    } else {
        let (proof, times) = prover.timed(runs, || prove_slab_circuit_transparent_at::<E>(&c, &io, &w, ctx, target, dest, &mut XofRng::from_seed([7; 32])).unwrap());
        let t0 = std::time::Instant::now();
        verify_slab_circuit_transparent_at::<E>(&c, &io, ctx, target, dest, &proof).unwrap();
        let verify_ms = t0.elapsed().as_secs_f64() * 1e3;
        let parts = format!(
            "word {} mul {} lookup {} wiring {} opening {}",
            proof.word_proof.byte_len(),
            proof.mul_proofs.iter().map(|m| m.byte_len()).sum::<usize>(),
            proof.shout_proofs.iter().map(|s| s.byte_len()).sum::<usize>(),
            proof.wiring_proof.byte_len(),
            proof.opening.byte_len(),
        );
        times.iter().for_each(|t| line(t, verify_ms, &proof.to_bytes(), &parts));
    }
}

/// A row shape as its terms: `[w*]a x b` per product, `+`-joined, `=`, `[w*]c` per run (`w` the
/// weight in hexadecimal when it is not one).
fn shape_text(s: &SumShape) -> String {
    let w = |w: &[u64; 5]| {
        if *w == WEIGHT_ONE {
            String::new()
        } else {
            let top = w.iter().rposition(|&x| x != 0).unwrap_or(0);
            let hex: String = w[..=top].iter().rev().map(|x| format!("{x:016x}")).collect();
            format!("0x{}*", hex.trim_start_matches('0'))
        }
    };
    let prods: Vec<String> = s.prods.iter().map(|p| format!("{}{}x{}", w(&p.weight), p.a_bits, p.b_bits)).collect();
    let lins: Vec<String> = s.lins.iter().map(|l| format!("{}{}", w(&l.weight), l.bits)).collect();
    format!("{}={}", prods.join("+"), lins.join("+"))
}

/// `slab_widths rows <path.slcl>`: the circuit's multiplication rows by shape and its plan's
/// coprocessors (see the module docs).
fn rows(path: &str) {
    let c = LoadedSlabCircuit::from_slcl_bytes(&std::fs::read(path).unwrap_or_else(|e| panic!("{path}: {e}"))).unwrap();
    // The plan's shape does not depend on the public words' values.
    let io = vec![0u64; c.pub_io_words().len()];
    let plan = c.build_plan(&io).unwrap();
    println!(
        "circuit {path} plan at 320: table 2^{} bits, multipliers {}, lookups {}, arx programs {}, calls {}",
        plan.layout.bit_vars(),
        plan.mul_cos.len(),
        plan.shout_cos.len(),
        plan.arx_cos.len(),
        plan.call_cos.len()
    );
    let (mut total, mut refused) = (0usize, 0usize);
    for (shape, n) in c.mul_shapes() {
        let ok = shape.exact_at(192) && shape.fits(192);
        total += n;
        refused += if ok { 0 } else { n };
        println!(
            "rows {n} shape {} exact_at_192 {} fits_192 {} exact_at_320 {} at_192 {}",
            shape_text(&shape),
            shape.exact_at(192),
            shape.fits(192),
            shape.exact_at(320),
            if ok { "runs" } else { "refused" }
        );
    }
    println!("multiplication rows {total}, refused at 192 {refused}");
    match c.build_plan_at::<BinExt192>(&io) {
        Ok(p) => println!("plan at 192: built, table 2^{} bits", p.layout.bit_vars()),
        Err(e) => println!("plan at 192: {e:?}"),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("rows") {
        return rows(args.get(2).expect("usage: slab_widths rows <path.slcl>"));
    }
    let usage = "usage: slab_widths <320|192> <circuit> [runs] [transparent|hiding] [e80|c128|s128] [offchain|chain] [cpu|gpu]";
    let field: usize = args.get(1).and_then(|s| s.parse().ok()).expect(usage);
    let name = args.get(2).expect(usage);
    let runs: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(5).max(1);
    let hiding = match args.get(4).map(String::as_str) {
        None | Some("transparent") => false,
        Some("hiding") => true,
        Some(_) => panic!("{usage}"),
    };
    let tier = match args.get(5).map(String::as_str) {
        None | Some("e80") => ("e80", BinTarget::Everyday80, BinZkProfile::Everyday80),
        Some("c128") => ("c128", BinTarget::Common128, BinZkProfile::Common128),
        Some("s128") => ("s128", BinTarget::Qrom128, BinZkProfile::Standard128),
        Some(_) => panic!("{usage}"),
    };
    let dest = match args.get(6).map(String::as_str) {
        None | Some("offchain") => Destination::Offchain,
        Some("chain") => Destination::Chain,
        Some(_) => panic!("{usage}"),
    };
    let prover = Prover::new(args.get(7).map(String::as_str)).expect(usage);
    match field {
        320 => run::<BinExt>(&prover, name, runs, hiding, tier, dest),
        192 => run::<BinExt192>(&prover, name, runs, hiding, tier, dest),
        _ => panic!("{usage}"),
    }
}
