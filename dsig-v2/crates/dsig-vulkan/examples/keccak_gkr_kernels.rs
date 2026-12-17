//! The Keccak GKR layer kernels ([`dsig_vulkan::keccak_gkr`]) one at a time: for each batch size,
//! the trace into VRAM, one layer's download, the skip-grid sums (weights, bit-matrix product),
//! the table and its pack rounds and folds down to one row, each as wall time and GPU kernel time
//! (minimum over `reps`).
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
        let best = |f: &mut dyn FnMut()| {
            let mut ms = f64::MAX;
            for _ in 0..reps {
                let t = Instant::now();
                f();
                ms = ms.min(t.elapsed().as_secs_f64() * 1e3);
            }
            ms
        };
        let delta = |a: KeccakGkrGpuStats, b: KeccakGkrGpuStats| {
            (b.trace_kernel_ms - a.trace_kernel_ms, b.scale_kernel_ms - a.scale_kernel_ms, b.grid_kernel_ms - a.grid_kernel_ms, b.table_kernel_ms - a.table_kernel_ms)
        };
        let s0 = accel.stats();
        let mut trace = None;
        let t_ms = best(&mut || trace = Some(accel.trace_checked(Variant::Keccak24, &inputs).unwrap()));
        let trace = trace.unwrap();
        let (tk, ..) = delta(s0, accel.stats());
        let l_ms = best(&mut || {
            std::hint::black_box(trace.layer_checked(24).unwrap());
        });
        let s1 = accel.stats();
        let g_ms = best(&mut || {
            std::hint::black_box(trace.grid_sums_checked(12, &weights, &eq_hi).unwrap());
        });
        let (_, sk, gk, _) = delta(s1, accel.stats());
        let s2 = accel.stats();
        let tb_ms = best(&mut || trace.table_checked(12, &coef).unwrap());
        let (.., tbk) = delta(s2, accel.stats());
        let s3 = accel.stats();
        let tail_ms = best(&mut || {
            trace.table_checked(12, &coef).unwrap();
            for _ in 0..groups.trailing_zeros() {
                std::hint::black_box(trace.tail_round_checked(&weights, &weights, false).unwrap());
                trace.fold_checked(weights[7]).unwrap();
            }
            std::hint::black_box(trace.rows_checked().unwrap());
        });
        let tlk = accel.stats().tail_kernel_ms - s3.tail_kernel_ms;
        let r = reps as f64;
        println!(
            "2^{log:<2} trace {t_ms:8.2} ms (kernel {:7.2}) | layer download {l_ms:7.2} ms | grid {g_ms:7.2} ms (scale {:6.2}, product+reduce {:6.2}) | table {tb_ms:7.2} ms (kernels {:6.2}) | table + {} pack rounds + row {tail_ms:7.2} ms (round kernels {:6.2})",
            tk / r,
            sk / r,
            gk / r,
            tbk / r,
            groups.trailing_zeros(),
            tlk / r,
        );
    }
}
