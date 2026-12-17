//! The Keccak GKR layer kernels ([`dsig_vulkan::keccak_gkr`]) one at a time: for each batch size,
//! the trace into VRAM, one layer's download, the skip-grid sums (weights, bit-matrix product)
//! back to back and after the GPU idled `DSIG_GKR_GAP_MS` (default 20) ms, the table and its pack
//! rounds and folds down to one row, the final states' download and the top and bottom layers'
//! contractions, each as wall time and GPU kernel time (minimum over `reps`).
//!
//! `cargo build --profile test -p dsig-vulkan --example keccak_gkr_kernels`, then
//! `keccak_gkr_kernels [log2 instances...] [reps]` (default `14 16 17 3`).

use std::rc::Rc;
use std::time::Instant;

use dsig_binfield::BinExt;
use dsig_field::rng::SplitMix64;
use dsig_keccak_gkr::{State, Variant};
use dsig_vulkan::Device;
use dsig_vulkan::keccak_gkr::{GpuKeccakGkrAccelerator, KeccakGkrGpuStats};

fn main() {
    let nums: Vec<usize> = std::env::args().skip(1).filter_map(|a| a.parse().ok()).collect();
    let (logs, reps) = match nums.len() {
        0 => (vec![14, 16, 17], 3),
        1 => (nums.clone(), 3),
        n => (nums[..n - 1].to_vec(), nums[n - 1]),
    };
    let gap_ms: u64 = std::env::var("DSIG_GKR_GAP_MS").ok().and_then(|v| v.parse().ok()).unwrap_or(20);
    let dev = Rc::new(Device::open().expect("a Vulkan device"));
    let accel = GpuKeccakGkrAccelerator::new(dev.clone()).expect("Keccak GKR kernels");
    println!("Keccak GKR layer kernels on {} ({}), reps {reps} (min)", dev.info().name, dev.info().device_type);
    let mut rng = SplitMix64::new(1);
    let mut ext = || BinExt(core::array::from_fn(|_| dsig_binfield::GF2_64(rng.next_u64())));
    for log in logs {
        let count = 1usize << log;
        let groups = count / 256;
        let mut r = SplitMix64::new(log as u64);
        let inputs: Vec<State> = (0..count).map(|_| core::array::from_fn(|_| r.next_u64())).collect();
        let weights: Vec<BinExt> = (0..1600).map(|_| ext()).collect();
        let eq_hi: Vec<BinExt> = (0..groups).map(|_| ext()).collect();
        let coef: Vec<BinExt> = (0..256).map(|_| ext()).collect();
        // Minimum over `reps` of the wall time and of the GPU kernel time `stat` adds up.
        let best = |f: &mut dyn FnMut(), stat: &dyn Fn(KeccakGkrGpuStats) -> f64| {
            let (mut ms, mut kms) = (f64::MAX, f64::MAX);
            for _ in 0..reps {
                let k0 = stat(accel.stats());
                let t = Instant::now();
                f();
                ms = ms.min(t.elapsed().as_secs_f64() * 1e3);
                kms = kms.min(stat(accel.stats()) - k0);
            }
            (ms, kms)
        };
        let mut trace = None;
        let (t_ms, tk) = best(&mut || trace = Some(accel.trace_checked(Variant::Keccak24, &inputs).unwrap()), &|s| s.trace_kernel_ms);
        let trace = trace.unwrap();
        let (l_ms, _) = best(
            &mut || {
                std::hint::black_box(trace.layer_checked(24).unwrap());
            },
            &|_| 0.0,
        );
        let grid = || {
            std::hint::black_box(trace.grid_sums_checked(12, &weights, &eq_hi).unwrap());
        };
        let (g_ms, gk) = best(&mut || grid(), &|s| s.grid_kernel_ms);
        // The same after the GPU idled for `gap_ms` (the prover's host work between layers).
        let (gg_ms, ggk) = best(
            &mut || {
                std::thread::sleep(std::time::Duration::from_millis(gap_ms));
                grid()
            },
            &|s| s.grid_kernel_ms,
        );
        let (tb_ms, tbk) = best(&mut || trace.table_checked(12, &coef, &weights, &weights).unwrap(), &|s| s.table_kernel_ms);
        let (tail_ms, tlk) = best(
            &mut || {
                trace.table_checked(12, &coef, &weights, &weights).unwrap();
                let mut fold = None;
                for _ in 0..groups.trailing_zeros() {
                    std::hint::black_box(trace.pack_round_checked(fold, false).unwrap());
                    fold = Some(weights[7]);
                }
                std::hint::black_box(trace.rows_checked(fold).unwrap());
            },
            &|s| s.tail_kernel_ms,
        );
        let top: Vec<BinExt> = (0..log).map(|_| ext()).collect();
        let (top_ms, topk) = best(
            &mut || {
                std::hint::black_box(trace.fold_instances_checked(24, 1, &top).unwrap());
            },
            &|s| s.boundary_kernel_ms,
        );
        let (bot_ms, botk) = best(
            &mut || {
                std::hint::black_box(trace.fold_instances_checked(0, 16, &top[4..]).unwrap());
            },
            &|s| s.boundary_kernel_ms,
        );
        let (out_ms, _) = best(
            &mut || {
                std::hint::black_box(trace.outputs_checked().unwrap());
            },
            &|_| 0.0,
        );
        println!(
            "2^{log:<2} boundary: outputs download {out_ms:7.2} ms | top fold {top_ms:7.2} ms (kernels {topk:6.2}) | bottom fold {bot_ms:7.2} ms (kernels {botk:6.2})"
        );
        println!(
            "2^{log:<2} trace {t_ms:8.2} ms (kernel {tk:7.2}) | layer download {l_ms:7.2} ms | grid {g_ms:7.2} ms (kernels {gk:6.2}; after {gap_ms} ms idle {gg_ms:7.2}, kernels {ggk:6.2}) | table {tb_ms:7.2} ms (kernels {tbk:6.2}) | table + {} pack rounds + row {tail_ms:7.2} ms (round kernels {tlk:6.2})",
            groups.trailing_zeros(),
        );
    }
}
