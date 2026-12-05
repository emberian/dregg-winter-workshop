//! Runs every GPU kernel at prover-relevant sizes, checks GPU == CPU bit for bit, and prints one
//! JSON document. `--require-gpu` exits non-zero when no Vulkan device can be opened; `--quick`
//! uses the smallest sizes only.
//!
//! Timings: `gpu_ms` is end-to-end host wall time of the GPU prover operation (PCIe upload,
//! device dispatches, and prover-required downloads: roots + opened authentication paths or
//! reduced claims/commitments, with traces, Merkle heaps, and CRS kept VRAM-resident across
//! stages via the persistent buffer pool), `gpu_kernel_ms` is the device timestamp span of the
//! dispatches alone, and `cpu_ms` is the multithreaded CPU path (`dsig_field::par`,
//! `DSIG_THREADS` or all cores). Medians.

use std::time::Instant;

use dsig_binfield::BinTranscript;
use dsig_binfield::clmul::{self, Backend};
use dsig_field::ext5::Ext5;
use dsig_field::fp::{Fp, P};
use dsig_field::keccak::State;
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::Variant;
use dsig_lattice_pcs::params::{AkitaParams, GENERAL_LIMBS};
use dsig_lattice_pcs::ring71::{CRT71_LEN, DEG71, Ring71Acc, Ring71Coeff};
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

    // (a) Keccak-f[1600] 24-round bitsliced trace (VRAM-resident `GpuTrace` for GKR).
    for log in pick(&[12, 14, 16], &[10]) {
        let n = 1usize << log;
        let inp = states(n, log as u64);
        let mut trace = dev.keccak_trace_resident(Variant::Keccak24, &inp).unwrap();
        let (gpu_ms, _) = time(reps, || dev.keccak_trace_into(Variant::Keccak24, &inp, &mut trace).unwrap());
        let gk = kernel_ms(&dev, reps, || {
            dev.keccak_trace_into(Variant::Keccak24, &inp, &mut trace).unwrap();
        });
        let (cpu_ms, c) = time(cpu_reps, || cpu::keccak_trace_bitsliced(Variant::Keccak24, &inp).unwrap());
        let matched = dev.download_trace(&trace).unwrap() == c;
        rows.push(Row { kernel: "keccak24_bitsliced_trace", size_label: "instances", size: n, gpu_ms, gpu_kernel_ms: gk, cpu_ms, matched });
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

    // (b) TurboSHAKE256 400-bit Merkle tree, 16 Fp per leaf (VRAM-resident heap + Octopus path open).
    for log in pick(&[14, 16, 18], &[10]) {
        let leaves = 1usize << log;
        let mut rng = SplitMix64::new(log as u64);
        let words: Vec<u64> = (0..leaves * 16).map(|_| rng.next_u64() % P).collect();
        let probe = [0usize, 5, leaves / 2 + 1, leaves - 1];
        let (gpu_ms, (root_g, sib_g)) = time(reps, || {
            let g = dev.merkle_tree_resident_words(&words, 16).unwrap();
            let sib = g.open(&dev, &probe).unwrap();
            (g.root(), sib)
        });
        let gk = kernel_ms(&dev, reps, || {
            let _ = dev.merkle_tree_resident_words(&words, 16).unwrap();
        });
        let (cpu_ms, (root_c, sib_c)) = time(cpu_reps, || {
            let c = cpu::merkle_tree_words(&words, 16).unwrap();
            (c.root(), c.open(&probe))
        });
        let matched = root_g == root_c && sib_g == sib_c;
        rows.push(Row { kernel: "merkle_turboshake400_16fp_leaves", size_label: "leaves", size: leaves, gpu_ms, gpu_kernel_ms: gk, cpu_ms, matched });
    }

    // (b2) TurboSHAKE256 256-bit salted+tweaked Merkle tree, 16 Fp per leaf (shipped dsig-whir).
    for log in pick(&[14, 16, 18], &[10]) {
        let leaves = 1usize << log;
        let mut rng = SplitMix64::new(200 + log as u64);
        let words: Vec<u64> = (0..leaves * 16).map(|_| rng.next_u64() % P).collect();
        let salt = [0x42u8; 32];
        let probe = [0usize, 5, leaves / 2 + 1, leaves - 1];
        let (gpu_ms, (root_g, sib_g)) = time(reps, || {
            let g = dev.merkle_tree_salted_resident_words(&words, 16, salt).unwrap();
            let sib = g.open(&dev, &probe).unwrap();
            (g.root(), sib)
        });
        let gk = kernel_ms(&dev, reps, || {
            let _ = dev.merkle_tree_salted_resident_words(&words, 16, salt).unwrap();
        });
        let (cpu_ms, (root_c, sib_c)) = time(cpu_reps, || {
            let c = cpu::salted_merkle_tree_words(&words, 16, salt).unwrap();
            (c.root(), c.open(&probe))
        });
        let matched = root_g == root_c && sib_g == sib_c;
        rows.push(Row { kernel: "merkle_salted256_16fp_leaves", size_label: "leaves", size: leaves, gpu_ms, gpu_kernel_ms: gk, cpu_ms, matched });
    }

    // (c) Ring71 forward 144-slot CRT transform batch (upload + CRT NTT + canonical check + download).
    for log in pick(&[12, 14, 16], &[8]) {
        let rings = 1usize << log;
        let mut rng = SplitMix64::new(log as u64);
        let words: Vec<u64> = (0..rings * DEG71).map(|_| rng.next_u64() % P).collect();
        let (gpu_ms, g) = time(reps, || dev.ring_ntt_words(&words).unwrap());
        let gk = kernel_ms(&dev, reps, || {
            dev.ring_ntt_words(&words).unwrap();
        });
        let (cpu_ms, c) = time(cpu_reps, || cpu::ring_ntt_words(&words).unwrap());
        rows.push(Row { kernel: "ring71_crt_forward", size_label: "rings", size: rings, gpu_ms, gpu_kernel_ms: gk, cpu_ms, matched: g == c });
    }

    // (c) Ring71 Akita tier-1 commitment of a general Fp column using VRAM-cached `GpuCrs`.
    for nv in pick(&[16, 18, 20], &[12]) {
        let params = AkitaParams::setup(nv, [7; 32]).unwrap();
        let s = params.shape;
        let cols = GENERAL_LIMBS * s.n_col;
        let mut mat = Vec::with_capacity(s.kappa_1 * cols * CRT71_LEN);
        for r in 0..s.kappa_1 {
            for c in 0..cols {
                mat.extend_from_slice(&params.a_ntt[r][c].0.map(Fp::value));
            }
        }
        let crs = dev.upload_akita_crs_raw(s.m_rows, s.n_col, s.kappa_1, &mat).unwrap();
        let mut rng = SplitMix64::new(nv as u64);
        let evals: Vec<Fp> = (0..1usize << nv).map(|_| rng.fp()).collect();
        let reduce = |words: &[u64]| -> Vec<Vec<Ring71Coeff>> {
            (0..s.m_rows)
                .map(|row| {
                    (0..s.kappa_1)
                        .map(|r| {
                            let base = (row * s.kappa_1 + r) * CRT71_LEN;
                            Ring71Acc(core::array::from_fn(|k| Fp::from_canonical(words[base + k]).unwrap())).reduce()
                        })
                        .collect()
                })
                .collect()
        };
        let (gpu_ms, g) = time(reps, || reduce(&dev.akita_tier1_crt_fp(&crs, &evals).unwrap()));
        let gk = kernel_ms(&dev, reps, || {
            let _ = dev.akita_tier1_crt_fp(&crs, &evals).unwrap();
        });
        let (cpu_ms, c) = time(cpu_reps, || dsig_lattice_pcs::commit::commit_fp(&params, &evals, [1; 32]).tier1);
        let matched = g == c;
        rows.push(Row { kernel: "ring71_akita_tier1_commit_fp", size_label: "num_vars", size: nv, gpu_ms, gpu_kernel_ms: gk, cpu_ms, matched });
    }

    // (d) WHIR Reed-Solomon LDE (rate 1/4, fold_k = 4) + VRAM 50B 400-bit Merkle commitment + Octopus opening,
    //     followed by batched WHIR fiber folding (Fp -> Ext5).
    for log_dom in pick(&[16, 18, 20], &[12]) {
        let fold_k = 4usize;
        let log_coeffs = log_dom - 2;
        let leaves = 1usize << (log_dom - fold_k);
        let mut rng = SplitMix64::new(300 + log_dom as u64);
        let coeffs: Vec<u64> = (0..1usize << log_coeffs).map(|_| rng.next_u64() % P).collect();
        let probe = [0usize, 3, leaves / 2 + 1, leaves - 1];
        let (gpu_ms, (oracle, opened_g, sib_g)) = time(reps, || {
            let o = dev.whir_lde_commit_words(&coeffs, log_dom, fold_k).unwrap();
            let (cells, sib) = o.open_fp(&dev, &probe).unwrap();
            (o, cells, sib)
        });
        let gk = kernel_ms(&dev, reps, || {
            let _ = dev.whir_lde_commit_words(&coeffs, log_dom, fold_k).unwrap();
        });
        let (cpu_ms, (cpu_fibers, cpu_tree)) = time(cpu_reps, || cpu::whir_lde_commit_words(&coeffs, log_dom, fold_k).unwrap());
        let mut expect_cells = Vec::new();
        for &idx in &probe {
            expect_cells.extend(cpu_fibers[idx * 16..(idx + 1) * 16].iter().map(|&w| Fp::from_canonical(w).unwrap()));
        }
        let mut matched = oracle.root() == cpu_tree.root() && sib_g == cpu_tree.open(&probe) && opened_g == expect_cells;
        if log_dom <= 16 {
            matched &= oracle.download_words(&dev).unwrap() == cpu_fibers;
        }
        rows.push(Row { kernel: "whir_lde_merkle400_rate4_k4", size_label: "domain", size: 1usize << log_dom, gpu_ms, gpu_kernel_ms: gk, cpu_ms, matched });

        let r: Vec<Ext5> = (0..fold_k).map(|_| rng.ext5()).collect();
        let (fold_gpu_ms, g_fold) = time(reps, || dev.whir_fold_oracle(&oracle, &r).unwrap());
        let fold_gk = kernel_ms(&dev, reps, || {
            dev.whir_fold_oracle(&oracle, &r).unwrap();
        });
        let (fold_cpu_ms, c_fold) = time(cpu_reps, || cpu::whir_fold_fp_words(&cpu_fibers, log_dom, fold_k, &r).unwrap());
        rows.push(Row {
            kernel: "whir_fold_fp_to_ext5_k4",
            size_label: "leaves",
            size: leaves,
            gpu_ms: fold_gpu_ms,
            gpu_kernel_ms: fold_gk,
            cpu_ms: fold_cpu_ms,
            matched: g_fold == c_fold,
        });
    }

    let info = dev.info();
    let has_clmul = clmul::backend() != Backend::Portable;
    let mut s = String::new();
    s.push_str("{\n");
    s.push_str(&format!("  \"device\": \"{}\",\n", info.name));
    s.push_str(&format!("  \"device_type\": \"{}\",\n", info.device_type));
    s.push_str(&format!("  \"api_version\": \"{}.{}.{}\",\n", info.api_version.0, info.api_version.1, info.api_version.2));
    s.push_str(&format!("  \"driver_version\": {},\n", info.driver_version));
    s.push_str(&format!("  \"vendor_id\": {},\n", info.vendor_id));
    s.push_str(&format!("  \"loader\": \"{}\",\n", info.loader));
    s.push_str(&format!("  \"cpu_threads\": {},\n", dsig_field::par::threads()));
    s.push_str(&format!("  \"cpu_pclmulqdq\": {has_clmul},\n"));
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
