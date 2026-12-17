//! A block's Keccak-f[1600] batches as its proof runs them: each batch one transparent Keccak24
//! GKR ([`dsig_keccak_gkr::prove`], as `dsig_slab`'s in-place Keccak family proves its calls) over
//! its instances padded to a power of two with zero states, on the CPU and with the GKR on the GPU
//! ([`GpuKeccakGkrAccelerator`]). The GPU proof's bytes must equal the CPU proof's.
//!
//! `keccak_gkr_block_bench [instances...] [reps]` (default `59989 3`: block 26651203's state
//! circuit). Prints, per batch and for the block, the minimum over `reps` of each prover's wall
//! time. `DSIG_THREADS` sets the CPU threads.

use std::rc::Rc;
use std::time::Instant;

use dsig_binfield::BinTranscript;
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::{State, Variant, prove, with_keccak_gkr_accelerator};
use dsig_vulkan::Device;
use dsig_vulkan::keccak_gkr::GpuKeccakGkrAccelerator;

fn main() {
    let nums: Vec<usize> = std::env::args().skip(1).filter_map(|a| a.parse().ok()).collect();
    let (batches, reps) = match nums.len() {
        0 => (vec![59_989], 3),
        1 => (nums.clone(), 3),
        n => (nums[..n - 1].to_vec(), nums[n - 1]),
    };
    let dev = Rc::new(Device::open().expect("a Vulkan device"));
    let gkr = Rc::new(GpuKeccakGkrAccelerator::new(dev.clone()).expect("Keccak GKR kernels"));
    println!(
        "block Keccak24 batches {batches:?} on {} ({}), CPU threads {}, reps {reps} (min)",
        dev.info().name,
        dev.info().device_type,
        dsig_field::par::threads()
    );
    let (mut cpu_total, mut gpu_total) = (0.0, 0.0);
    for (b, &count) in batches.iter().enumerate() {
        let mut rng = SplitMix64::new(b as u64);
        let mut inputs: Vec<State> = (0..count).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
        inputs.resize(count.next_power_of_two(), [0; 25]);
        let run = || {
            let t = Instant::now();
            let (_, proof) = prove(Variant::Keccak24, b"block-keccak", &inputs, &mut BinTranscript::new(b"block-bench"));
            (proof.to_bytes(), t.elapsed().as_secs_f64() * 1e3)
        };
        let (cpu_bytes, mut cpu_ms) = run();
        let mut gpu_ms = f64::MAX;
        for r in 0..reps {
            if r > 0 {
                cpu_ms = cpu_ms.min(run().1);
            }
            let (bytes, ms) = with_keccak_gkr_accelerator(gkr.clone(), run);
            assert!(bytes == cpu_bytes, "batch {count}: GPU GKR proof bytes differ from the CPU proof's");
            gpu_ms = gpu_ms.min(ms);
        }
        cpu_total += cpu_ms;
        gpu_total += gpu_ms;
        println!(
            "batch {count} (2^{}): CPU {cpu_ms:9.2} ms | GPU {gpu_ms:9.2} ms | {:.2}x | proof {} B, bytes identical",
            inputs.len().trailing_zeros(),
            cpu_ms / gpu_ms,
            cpu_bytes.len()
        );
    }
    println!("block: CPU {cpu_total:9.2} ms | GPU {gpu_total:9.2} ms | {:.2}x", cpu_total / gpu_total);
}
