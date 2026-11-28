//! Runs every GPU kernel at a few sizes, checks GPU == CPU bit for bit, and prints one JSON
//! document. `--require-gpu` exits non-zero when no Vulkan device can be opened; `--quick` uses
//! the smallest sizes only.
//!
//! Timings: `gpu_ms` is host wall time of the GPU call (uploads, dispatches, downloads, host
//! packing), `gpu_kernel_ms` the device timestamp span of the dispatches alone, `cpu_ms` the
//! multithreaded CPU path (`dsig_field::par`, `DSIG_THREADS` or all cores). Medians.

use std::time::Instant;

use dsig_binfield::BinTranscript;
use dsig_field::fp::{Fp, P};
use dsig_field::keccak::State;
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::Variant;
use dsig_lattice_pcs::params::AkitaParams;
use dsig_vulkan::keccak::TraceOutputs;
use dsig_vulkan::{Device, cpu, gkr};

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

fn time<R>(reps: usize, mut f: impl FnMut() -> R) -> (f64, R) {
    let mut out = f();
    let mut ts = Vec::new();
    for _ in 0..reps {
        let t = Instant::now();
        out = f();
        ts.push(t.elapsed().as_secs_f64() * 1e3);
    }
    (median(ts), out)
}

struct Row {
    kernel: &'static str,
    size_label: &'static str,
    size: usize,
    gpu_ms: f64,
    gpu_kernel_ms: Option<f64>,
    cpu_ms: f64,
    matched: bool,
}

fn states(n: usize, seed: u64) -> Vec<State> {
    let mut rng = SplitMix64::new(seed);
    (0..n).map(|_| core::array::from_fn(|_| rng.next_u64())).collect()
}

fn kernel_ms(dev: &Device, reps: usize, mut f: impl FnMut()) -> Option<f64> {
    let mut v = Vec::new();
    for _ in 0..reps {
        f();
        v.push(dev.last_kernel_ms()?);
    }
    Some(median(v))
}

fn json_f(x: f64) -> String {
    format!("{x:.4}")
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let require = args.iter().any(|a| a == "--require-gpu");
    let quick = args.iter().any(|a| a == "--quick");
    let dev = match Device::open() {
        Ok(d) => d,
        Err(e) => {
            eprintln!("skipped: no Vulkan device ({e})");
            println!("{{\"skipped\": \"no Vulkan device\", \"error\": \"{}\"}}", e.to_string().replace('"', "'"));
            std::process::exit(if require { 2 } else { 0 });
        }
    };
    let reps = if quick { 2 } else { 5 };
    let cpu_reps = if quick { 1 } else { 3 };
    let mut rows: Vec<Row> = Vec::new();
    let pick = |full: &[usize], q: &[usize]| if quick { q.to_vec() } else { full.to_vec() };

    // (a) Keccak-f[1600] 24-round bitsliced trace (download included).
    for log in pick(&[12, 14, 16], &[10]) {
        let n = 1usize << log;
        let inp = states(n, log as u64);
        let outs = TraceOutputs { states: false, bitsliced: true };
        let (gpu_ms, g) = time(reps, || dev.keccak_trace(Variant::Keccak24, &inp, outs).unwrap());
        let gk = kernel_ms(&dev, reps, || {
            dev.keccak_trace(Variant::Keccak24, &inp, outs).unwrap();
        });
        let (cpu_ms, c) = time(cpu_reps, || cpu::keccak_trace_bitsliced(Variant::Keccak24, &inp).unwrap());
        rows.push(Row { kernel: "keccak24_bitsliced_trace", size_label: "instances", size: n, gpu_ms, gpu_kernel_ms: gk, cpu_ms, matched: g.bitsliced == c });
    }

    // (a) GKR main-sumcheck round k = 0 on the top layer table (trace resident on the GPU).
    for log in pick(&[12, 14, 16], &[10]) {
        let n = 1usize << log;
        let inp = states(n, 50 + log as u64);
        let mut t = BinTranscript::new(b"dsig-vulkan/bench");
        let point = gkr::initial_point(Variant::Keccak24, log, b"bench", &mut t);
        let (rx, rb) = point.split_at(11);
        let resident = dev.keccak_trace_resident(Variant::Keccak24, &inp).unwrap();
        let (gpu_ms, g) = time(reps, || dev.gkr_chi_round(&resident, 23, rx, rb).unwrap());
        let gk = kernel_ms(&dev, reps, || {
            dev.gkr_chi_round(&resident, 23, rx, rb).unwrap();
        });
        let trace = cpu::keccak_trace_bitsliced(Variant::Keccak24, &inp).unwrap();
        let (cpu_ms, c) = time(cpu_reps, || cpu::gkr_chi_round(&trace, n, 25, 23, rx, rb).unwrap());
        let mut matched = g == c;
        if log <= 12 {
            let mut tp = BinTranscript::new(b"dsig-vulkan/bench");
            let (_, proof) = dsig_keccak_gkr::prove(Variant::Keccak24, b"bench", &inp, &mut tp);
            matched &= gkr::check_first_round(&proof, &g);
        }
        rows.push(Row { kernel: "gkr_chi_round_k0", size_label: "instances", size: n, gpu_ms, gpu_kernel_ms: gk, cpu_ms, matched });
    }

    // (b) TurboSHAKE256 400-bit Merkle tree, 16 Fp per leaf (full heap downloaded).
    for log in pick(&[14, 16, 18], &[10]) {
        let leaves = 1usize << log;
        let mut rng = SplitMix64::new(log as u64);
        let words: Vec<u64> = (0..leaves * 16).map(|_| rng.next_u64() % P).collect();
        let (gpu_ms, g) = time(reps, || dev.merkle_tree_words(&words, 16).unwrap());
        let gk = kernel_ms(&dev, reps, || {
            dev.merkle_tree_words(&words, 16).unwrap();
        });
        let (cpu_ms, c) = time(cpu_reps, || cpu::merkle_tree_words(&words, 16).unwrap());
        let probe = [0usize, 5, leaves / 2 + 1, leaves - 1];
        let matched = g.root() == c.root() && g.open(&probe) == c.open(&probe);
        rows.push(Row { kernel: "merkle_turboshake400_16fp_leaves", size_label: "leaves", size: leaves, gpu_ms, gpu_kernel_ms: gk, cpu_ms, matched });
    }

    // (c) Ring64 forward negacyclic NTT batch.
    for log in pick(&[12, 14, 16], &[8]) {
        let rings = 1usize << log;
        let mut rng = SplitMix64::new(log as u64);
        let words: Vec<u64> = (0..rings * 64).map(|_| rng.next_u64() % P).collect();
        let (gpu_ms, g) = time(reps, || dev.ring_ntt_words(&words, false).unwrap());
        let gk = kernel_ms(&dev, reps, || {
            dev.ring_ntt_words(&words, false).unwrap();
        });
        let (cpu_ms, c) = time(cpu_reps, || cpu::ring_ntt_words(&words, false).unwrap());
        rows.push(Row { kernel: "ring64_ntt_forward", size_label: "rings", size: rings, gpu_ms, gpu_kernel_ms: gk, cpu_ms, matched: g == c });
    }

    // (c) Akita tier-1 commitment of a general Fp column (decompose + NTT + Ajtai).
    for nv in pick(&[16, 18, 20], &[12]) {
        let params = AkitaParams::setup(nv, [7; 32]).unwrap();
        let mut rng = SplitMix64::new(nv as u64);
        let evals: Vec<Fp> = (0..1usize << nv).map(|_| rng.fp()).collect();
        let (gpu_ms, g) = time(reps, || dev.akita_tier1(&params, &evals).unwrap());
        let gk = kernel_ms(&dev, reps, || {
            dev.akita_tier1(&params, &evals).unwrap();
        });
        let (cpu_ms, c) = time(cpu_reps, || cpu::akita_tier1(&params, &evals).unwrap());
        let mut matched = g == c;
        if nv <= 16 {
            matched &= g == dsig_lattice_pcs::commit::commit_fp(&params, &evals, [1; 32]).tier1;
        }
        rows.push(Row { kernel: "akita_tier1_commit_fp", size_label: "num_vars", size: nv, gpu_ms, gpu_kernel_ms: gk, cpu_ms, matched });
    }

    let info = dev.info();
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str(&format!("  \"device\": \"{}\",\n", info.name));
    s.push_str(&format!("  \"device_type\": \"{}\",\n", info.device_type));
    s.push_str(&format!("  \"api_version\": \"{}.{}.{}\",\n", info.api_version.0, info.api_version.1, info.api_version.2));
    s.push_str(&format!("  \"driver_version\": {},\n", info.driver_version));
    s.push_str(&format!("  \"vendor_id\": {},\n", info.vendor_id));
    s.push_str(&format!("  \"loader\": \"{}\",\n", info.loader));
    s.push_str(&format!("  \"cpu_threads\": {},\n", dsig_field::par::threads()));
    s.push_str(&format!("  \"cpu_pclmulqdq\": {},\n", cfg!(all(target_arch = "x86_64", target_feature = "pclmulqdq"))));
    s.push_str(&format!("  \"gpu_reps\": {reps},\n  \"cpu_reps\": {cpu_reps},\n"));
    s.push_str("  \"kernels\": [\n");
    for (i, r) in rows.iter().enumerate() {
        let gk = r.gpu_kernel_ms.map_or("null".to_string(), json_f);
        let gk_speed = r.gpu_kernel_ms.map_or("null".to_string(), |k| json_f(r.cpu_ms / k));
        s.push_str(&format!(
            "    {{\"kernel\": \"{}\", \"{}\": {}, \"gpu_ms\": {}, \"gpu_kernel_ms\": {}, \"cpu_ms\": {}, \"speedup\": {}, \"speedup_kernel_only\": {}, \"match\": {}}}{}\n",
            r.kernel,
            r.size_label,
            r.size,
            json_f(r.gpu_ms),
            gk,
            json_f(r.cpu_ms),
            json_f(r.cpu_ms / r.gpu_ms),
            gk_speed,
            r.matched,
            if i + 1 < rows.len() { "," } else { "" }
        ));
    }
    s.push_str("  ]\n}");
    println!("{s}");
    if rows.iter().any(|r| !r.matched) {
        eprintln!("MISMATCH between GPU and CPU");
        std::process::exit(1);
    }
}
