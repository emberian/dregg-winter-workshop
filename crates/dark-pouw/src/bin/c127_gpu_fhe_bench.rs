// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Bit-exact gate and phase timings of the C127 `ct x ct` datapath on a Vulkan device against the CPU path.
//!
//! Usage: `c127_gpu_fhe_bench [--n 512] [--reps 5] [--tile-rows R] [--skip-gate] [--json PATH]`
//! Exits non-zero if any device result differs from the CPU result or a mutation goes undetected.

use dark_pouw::c127_ctct_lora::{C127Ring, N_SECURE};
use dark_pouw::c127_gpu::{gate, GpuFhe};

fn arg(args: &[String], name: &str, default: usize) -> usize {
    args.iter().position(|a| a == name).map(|i| args[i + 1].parse().unwrap()).unwrap_or(default)
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let n = arg(&args, "--n", N_SECURE);
    let ring = C127Ring::new(n);
    let mut g = match GpuFhe::new(&ring) {
        Ok(g) => g,
        Err(e) => {
            eprintln!("no usable Vulkan device: {e}");
            std::process::exit(2);
        }
    };
    g.tile_rows = arg(&args, "--tile-rows", g.tile_rows);
    println!("device: {} (Vulkan {:?}), n = {n}", g.device_name(), g.api_version());
    let mut rep = gate::Report::default();
    gate::transforms(&mut g, &mut rep).expect("transform gate");
    let (fhe, tc) = gate::fixture(&ring);
    gate::key_switch(&mut g, &fhe, &tc, &mut rep).expect("key-switch gate");
    for c in &rep.checks {
        println!("{:<60} {:>9} words  {}", c.name, c.len, if c.mismatches == 0 { "bit-exact".into() } else { format!("{} MISMATCHES", c.mismatches) });
    }
    for t in &rep.teeth {
        println!("tooth: {:<70} {}", t.name, if t.detected { format!("detected ({} words differ)", t.mismatches) } else { "NOT DETECTED".into() });
    }
    for (k, (ms, calls)) in &g.prof.0 {
        println!("  {k:<12} {ms:>10.2} ms over {calls} calls");
    }
    if !rep.ok() {
        eprintln!("GATE FAILED");
        std::process::exit(1);
    }
    println!("gate: {} checks bit-exact, {} teeth detected", rep.checks.len(), rep.teeth.len());
}
