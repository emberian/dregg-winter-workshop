//! The committed Keccak batch proof ([`dsig_keccak_gkr::prove_committed`]: the trace, the
//! commitment of `Input || Output`, the GKR, the `BinPcs` opening) on the CPU, and again with the
//! GKR's trace and layer passes on the GPU ([`GpuKeccakGkrAccelerator`]), with the commitment and
//! its opening on the GPU ([`GpuBinPcsAccelerator`]), and with both. Every GPU proof's bytes must
//! equal the CPU proof's; the run stops otherwise.
//!
//! `cargo run -p dsig-vulkan --example keccak_batch_gpu_bench -- [classical|qrom] [gkr] [log2 instances...] [reps]`
//! (default `classical 14 16 17 3`; `gkr`: only the CPU proof and the one with the GKR alone on the GPU). Prints, per size, the minimum over `reps` of each prover's
//! wall time, the GPU kernel time, and the proof bytes. `DSIG_THREADS` sets the CPU threads;
//! `DSIG_PCS_TRACE=1` prints the CPU opening's phases, `DSIG_GKR_TRACE=1` every proof's phases.

use std::rc::Rc;
use std::time::Instant;

use dsig_binfield::pcs::with_binpcs_accelerator;
use dsig_binfield::{BinTarget, BinTranscript};
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::{State, Variant, prove_committed, verify_committed_with_target, with_keccak_gkr_accelerator};
use dsig_vulkan::Device;
use dsig_vulkan::binpcs::GpuBinPcsAccelerator;
use dsig_vulkan::keccak_gkr::GpuKeccakGkrAccelerator;

fn states(count: usize, seed: u64) -> Vec<State> {
    let mut rng = SplitMix64::new(seed);
    (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect()
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let target = match args.first().map(String::as_str) {
        Some("qrom") => BinTarget::Qrom128,
        _ => BinTarget::Classical128,
    };
    let only_gkr = args.iter().any(|a| a == "gkr");
    let nums: Vec<usize> =
        args.iter().filter(|a| a.parse::<usize>().is_ok()).map(|a| a.parse().unwrap()).collect();
    let (logs, reps) = match nums.len() {
        0 => (vec![14, 16, 17], 3),
        1 => (nums.clone(), 3),
        n => (nums[..n - 1].to_vec(), nums[n - 1]),
    };
    let dev = Rc::new(Device::open().expect("a Vulkan device"));
    let accel = Rc::new(GpuBinPcsAccelerator::new(dev.clone()).expect("subgroup-32 compute"));
    let gkr = Rc::new(GpuKeccakGkrAccelerator::new(dev.clone()).expect("Keccak GKR kernels"));
    println!(
        "committed Keccak24 batch, {target:?}, on {} ({}), CPU threads {}, reps {reps} (min)",
        dev.info().name,
        dev.info().device_type,
        dsig_field::par::threads()
    );
    for &log in &logs {
        let count = 1usize << log;
        let inputs = states(count, log as u64);
        let prove = || {
            let t = Instant::now();
            let (_, proof) =
                prove_committed(Variant::Keccak24, &inputs, target, dsig_binfield::Destination::Offchain, &mut BinTranscript::new(b"gkr-bench")).expect("prove");
            (proof, t.elapsed().as_secs_f64() * 1e3)
        };
        let (cpu_proof, mut cpu_ms) = prove();
        let cpu_bytes = cpu_proof.to_bytes();
        verify_committed_with_target(
            Variant::Keccak24,
            count,
            target,
            dsig_binfield::Destination::Offchain,
            &cpu_proof.commitment,
            &cpu_proof,
            &mut BinTranscript::new(b"gkr-bench"),
        )
        .expect("verifies");
        for _ in 1..reps {
            cpu_ms = cpu_ms.min(prove().1);
        }
        // The GKR alone on the GPU (commitment and opening on the CPU).
        let (mut gkr_ms, mut gkr_kern) = (f64::MAX, 0.0);
        for _ in 0..reps.max(2) {
            let g0 = gkr.stats();
            let (gpu_proof, ms) = with_keccak_gkr_accelerator(gkr.clone(), prove);
            assert!(gpu_proof.to_bytes() == cpu_bytes, "2^{log}: GPU GKR proof bytes differ from the CPU proof's");
            if ms < gkr_ms {
                let g = gkr.stats();
                gkr_ms = ms;
                gkr_kern = (g.trace_kernel_ms - g0.trace_kernel_ms)
                    + (g.grid_kernel_ms - g0.grid_kernel_ms)
                    + (g.table_kernel_ms - g0.table_kernel_ms)
                    + (g.tail_kernel_ms - g0.tail_kernel_ms);
            }
        }
        println!(
            "2^{log:<2} perms: CPU {cpu_ms:9.2} ms | GPU GKR (CPU commit+open) {gkr_ms:9.2} ms (kernels {gkr_kern:7.2} ms) | {:.2}x",
            cpu_ms / gkr_ms
        );
        if only_gkr {
            continue;
        }
        let (mut gpu_ms, mut kern_ms) = (f64::MAX, 0.0);
        for _ in 0..reps.max(2) {
            let k0 = accel.stats().gpu_kernel_ms;
            let (gpu_proof, ms) = with_binpcs_accelerator(accel.clone(), prove);
            assert!(gpu_proof.to_bytes() == cpu_bytes, "2^{log}: GPU proof bytes differ from the CPU proof's");
            if ms < gpu_ms {
                gpu_ms = ms;
                kern_ms = accel.stats().gpu_kernel_ms - k0;
            }
        }
        let (mut all_ms, mut all_kern) = (f64::MAX, 0.0);
        for _ in 0..reps.max(2) {
            let (k0, g0) = (accel.stats().gpu_kernel_ms, gkr.stats());
            let (gpu_proof, ms) = with_keccak_gkr_accelerator(gkr.clone(), || with_binpcs_accelerator(accel.clone(), prove));
            assert!(gpu_proof.to_bytes() == cpu_bytes, "2^{log}: GPU GKR proof bytes differ from the CPU proof's");
            if ms < all_ms {
                let g = gkr.stats();
                all_ms = ms;
                all_kern = accel.stats().gpu_kernel_ms - k0 + (g.trace_kernel_ms - g0.trace_kernel_ms)
                    + (g.grid_kernel_ms - g0.grid_kernel_ms)
                    + (g.table_kernel_ms - g0.table_kernel_ms)
                    + (g.tail_kernel_ms - g0.tail_kernel_ms);
            }
        }
        println!(
            "2^{log:<2} perms: CPU {cpu_ms:9.2} ms ({:6.2} us/perm) | GPU commit+open {gpu_ms:9.2} ms ({:6.2} us/perm, kernels {kern_ms:7.2} ms) | {:.2}x | GPU commit+open+GKR {all_ms:9.2} ms ({:6.2} us/perm, kernels {all_kern:7.2} ms) | {:.2}x | proof {} B, bytes identical",
            cpu_ms * 1e3 / count as f64,
            gpu_ms * 1e3 / count as f64,
            cpu_ms / gpu_ms,
            all_ms * 1e3 / count as f64,
            cpu_ms / all_ms,
            cpu_bytes.len(),
        );
    }
}
