// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Bit-exact gate and phase timings of the C127 `ct x ct` datapath on a Vulkan device against the CPU path.
//!
//! Usage: `c127_gpu_fhe_bench [--n 512] [--k1 8] [--rank 8] [--reps 5] [--tile-rows R] [--col-strip S] [--row-strip S] [--fuse] [--native-gemm] [--bconv | --bconv-only] [--skip-gate]
//! [--tensor-only] [--cpu-only] [--relin hybrid|galois] [--pt K N_OUT [--pt-cpu]] [--json PATH]`
//!
//! The gate compares every device phase with its CPU function word for word and runs the mutations it must detect; the
//! process exits non-zero if any word differs or a mutation goes undetected. `--cpu-only` times the CPU phases
//! on a host without a Vulkan device. `--tensor-only` skips the key-switch phases (and their part of the gate),
//! for contraction lengths `--k1` other than the default.

use dark_pouw::c127_ctct_lora::{C127Ring, RelinMode, N_SECURE};
use dark_pouw::c127_gpu::{bench, gate, GpuFhe};
use std::fmt::Write;

fn arg(args: &[String], name: &str, default: usize) -> usize {
    args.iter().position(|a| a == name).map(|i| args[i + 1].parse().unwrap()).unwrap_or(default)
}

fn opt(v: Option<f64>) -> String {
    v.map_or("null".into(), |x| format!("{x:.3}"))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let flag = |name: &str| args.iter().any(|a| a == name);
    let (n, k1, rank, reps) = (arg(&args, "--n", N_SECURE), arg(&args, "--k1", 8), arg(&args, "--rank", 8), arg(&args, "--reps", 5));
    let (tensor_only, cpu_only) = (flag("--tensor-only"), flag("--cpu-only"));
    let ring = C127Ring::new(n);
    let mut g = if cpu_only {
        None
    } else {
        match GpuFhe::new(&ring) {
            Ok(g) => Some(g),
            Err(e) => {
                eprintln!("no usable Vulkan device: {e}");
                std::process::exit(2);
            }
        }
    };
    let threads = dark_pouw::par::num_threads();
    let device = g.as_ref().map(|g| format!("{} (Vulkan {}.{}.{})", g.device_name(), g.api_version().0, g.api_version().1, g.api_version().2));
    println!("device: {}, n = {n}, K_1 = {k1}, rank = {rank}, CPU threads = {threads}", device.as_deref().unwrap_or("none"));
    if let Some(why) = g.as_ref().and_then(|g| g.int8_unavailable.clone()) {
        println!("WARNING: no packed int8 dot products ({why}); the int8 GEMM and its gate checks are skipped");
    }
    let mode = match args.iter().position(|a| a == "--relin").map_or("hybrid", |i| args[i + 1].as_str()) {
        "hybrid" => RelinMode::HybridR2,
        "galois" => RelinMode::GaloisBsgs,
        other => panic!("unknown --relin mode {other}"),
    };
    let fx = gate::fixture(&ring, k1, rank, mode);
    let mut rep = gate::Report::default();
    if let Some(g) = g.as_mut() {
        g.tile_rows = arg(&args, "--tile-rows", g.tile_rows);
        g.col_strip = arg(&args, "--col-strip", g.col_strip);
        g.row_strip = arg(&args, "--row-strip", g.row_strip);
        if let Some(i) = args.iter().position(|a| a == "--gemm-i8-spv") {
            // `--gemm-i8-spv PATH BR BC`: a gemm_i8.comp build with other register blocking.
            let spv = std::fs::read(&args[i + 1]).expect("read SPIR-V");
            let (br, bc): (usize, usize) = (args[i + 2].parse().unwrap(), args[i + 3].parse().unwrap());
            g.load_gemm_i8(&spv, (16 * br, 16 * bc)).expect("load gemm_i8 variant");
        }
        if let Some(i) = args.iter().position(|a| a == "--gemm-pt-spv") {
            // `--gemm-pt-spv PATH BR BC`: a gemm_pt.comp build with other register blocking.
            let spv = std::fs::read(&args[i + 1]).expect("read SPIR-V");
            let (br, bc): (usize, usize) = (args[i + 2].parse().unwrap(), args[i + 3].parse().unwrap());
            g.load_gemm_pt(&spv, (16 * br, 16 * bc)).expect("load gemm_pt variant");
        }
        if flag("--native-gemm") {
            g.gemm_i8 = false;
        }
        if flag("--fuse") {
            g.fuse = true;
        }
        if let Some(i) = args.iter().position(|a| a == "--ntt-spv") {
            // `--ntt-spv PATH`: another build of ntt.comp (timing experiments; use with --skip-gate only if it
            // is not a correct transform).
            g.load_ntt(&std::fs::read(&args[i + 1]).expect("read SPIR-V")).expect("load ntt variant");
        }
        if let Some(i) = args.iter().position(|a| a == "--ks-ntt-spv") {
            // `--ks-ntt-spv PATH`: a ks_ntt.comp build with another workgroup size.
            g.load_ks_ntt(&std::fs::read(&args[i + 1]).expect("read SPIR-V")).expect("load ks_ntt variant");
        }
        if flag("--kernel-stats") {
            // Driver register / occupancy statistics of the main kernels (DPW_VK_PIPELINE_STATS=1), then exit.
            for (name, st) in g.kernel_stats().expect("kernel statistics") {
                println!("{name}: {}", st.iter().map(|(k, v)| format!("{k}={v}")).collect::<Vec<_>>().join(", "));
            }
            return;
        }
        if !flag("--skip-gate") {
            if !tensor_only {
                gate::transforms(g, &mut rep).expect("transform gate");
                match mode {
                    RelinMode::HybridR2 => gate::key_switch(g, &fx.fhe, &fx.tc, &mut rep).expect("key-switch gate"),
                    RelinMode::GaloisBsgs => gate::galois(g, &fx.fhe, &fx.tc, &mut rep).expect("GaloisBsgs gate"),
                }
                gate::fused_key_inner_product(g, &fx.fhe, &fx.tc, &mut rep).expect("fused inner product gate");
            }
            gate::bconv(g, &mut rep).expect("basis conversion gate");
            gate::tensors(g, &fx, &mut rep).expect("tensor gate");
            gate::coeff_gemm(g, &fx, &mut rep).expect("coefficient GEMM gate");
            gate::lora(g, &fx, &mut rep).expect("LoRA forward gate");
            for c in rep.checks.iter().filter(|c| c.mismatches != 0) {
                println!("MISMATCH {:<60} {} of {} words", c.name, c.mismatches, c.len);
            }
            for t in &rep.mutations {
                println!("mutation: {:<71} {}", t.name, if t.detected { format!("detected ({} words differ)", t.mismatches) } else { "NOT DETECTED".into() });
            }
            let words: usize = rep.checks.iter().map(|c| c.len).sum();
            println!("gate: {} comparisons ({words} words), {} mismatching; {} mutations", rep.checks.len(), rep.checks.iter().filter(|c| c.mismatches != 0).count(), rep.mutations.len());
            if !rep.ok() {
                eprintln!("GATE FAILED");
                std::process::exit(1);
            }
            g.trim();
        }
    }
    // --bconv adds the basis-conversion sweep; --bconv-only runs the gate and that sweep alone.
    // `--pt K N_OUT`: the plaintext-weight matmul both ways (coefficient GEMM, slot tensor + trace), alone;
    // `--pt-cpu` adds the CPU rows.
    let pt = args.iter().position(|a| a == "--pt").map(|i| (args[i + 1].parse::<usize>().unwrap(), args[i + 2].parse::<usize>().unwrap()));
    let mut rows = if let Some((k, n_out)) = pt {
        bench::pt_matmul(g.as_mut(), &fx, reps, k, n_out, flag("--pt-cpu")).expect("pt matmul bench")
    } else if flag("--bconv-only") {
        Vec::new()
    } else {
        let mut rows = bench::run(g.as_mut(), &fx, reps, !tensor_only && mode == RelinMode::HybridR2).expect("bench");
        rows.extend(bench::forward(g.as_mut(), &fx, reps).expect("forward bench"));
        rows
    };
    if flag("--bconv") || flag("--bconv-only") {
        rows.extend(bench::bconv(g.as_mut().expect("--bconv needs a device")).expect("basis conversion bench"));
    }
    println!("{:<86} {:>10} {:>10} {:>8}", "phase (min of runs, ms)", "CPU", "device", "CPU/dev");
    for r in &rows {
        let ratio = match (r.cpu_ms, r.gpu_ms) {
            (Some(c), Some(d)) => format!("{:.1}x", c / d),
            _ => String::new(),
        };
        let f = |v: Option<f64>| v.map_or(String::new(), |x| format!("{x:.2}"));
        println!("{:<86} {:>10} {:>10} {:>8}", r.phase, f(r.cpu_ms), f(r.gpu_ms), ratio);
        if let (Some(b), Some(ms)) = (r.bytes, r.gpu_ms) {
            println!("    {:.1} MB, {:.2} GB/s", b as f64 / 1e6, b as f64 / 1e6 / ms);
        }
        if !r.kernels.is_empty() {
            let parts: Vec<String> = r.kernels.iter().map(|(k, ms, c)| format!("{k} {ms:.2} ({c})")).collect();
            println!("    kernels: {}", parts.join(", "));
        }
    }
    if let Some(i) = args.iter().position(|a| a == "--json") {
        let mut j = String::new();
        let _ = writeln!(j, "{{");
        let _ = writeln!(j, "  \"n\": {n}, \"k1\": {k1}, \"rank\": {rank}, \"reps\": {reps}, \"cpu_threads\": {threads},");
        let _ = writeln!(j, "  \"device\": {},", device.as_ref().map_or("null".into(), |d| format!("\"{d}\"")));
        let int8 = g.as_ref().map(|g| g.int8_unavailable.clone());
        let _ = writeln!(j, "  \"int8_unavailable\": {},", match int8 { Some(Some(w)) => format!("{w:?}"), _ => "null".into() });
        let _ = writeln!(j, "  \"gate\": {{");
        let _ = writeln!(j, "    \"comparisons\": {}, \"words_compared\": {}, \"mismatching_comparisons\": {},", rep.checks.len(), rep.checks.iter().map(|c| c.len).sum::<usize>(), rep.checks.iter().filter(|c| c.mismatches != 0).count());
        let mutations: Vec<String> = rep.mutations.iter().map(|t| format!("      {{\"mutation\": \"{}\", \"detected\": {}, \"words_differing\": {}}}", t.name, t.detected, t.mismatches)).collect();
        let _ = writeln!(j, "    \"mutations\": [\n{}\n    ]", mutations.join(",\n"));
        let _ = writeln!(j, "  }},");
        let phases: Vec<String> = rows
            .iter()
            .map(|r| {
                let kernels: Vec<String> = r.kernels.iter().map(|(k, ms, c)| format!("\"{k}\": {{\"ms\": {ms:.3}, \"dispatches\": {c}}}")).collect();
                format!(
                    "    {{\"phase\": \"{}\", \"cpu_ms\": {}, \"device_ms\": {}, \"bytes\": {}, \"kernels\": {{{}}}}}",
                    r.phase,
                    opt(r.cpu_ms),
                    opt(r.gpu_ms),
                    r.bytes.map_or("null".into(), |b| b.to_string()),
                    kernels.join(", ")
                )
            })
            .collect();
        let _ = writeln!(j, "  \"phases\": [\n{}\n  ]", phases.join(",\n"));
        let _ = writeln!(j, "}}");
        std::fs::write(&args[i + 1], j).expect("write json");
    }
}
