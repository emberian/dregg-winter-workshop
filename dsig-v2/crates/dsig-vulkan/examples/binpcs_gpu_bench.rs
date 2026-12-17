//! Live GPU vs Multi-Core CPU parity & wall-time benchmark for Phase-F 48-byte `BinPcs`,
//! `PrefixBinPcs` (`L = 36`, `L = 45`, `L = 64`), and `UniformPlan` (`J = 16` coset hiding)
//! across `2^24`, `2^27`, `2^29`, and `2^30` bits.

use std::rc::Rc;
use std::time::Instant;

use dsig_binfield::pcs::prefix::{
    PrefixBinPcs, commit_prefix, open_prefix, verify_prefix, with_prefix_accelerator,
};
use dsig_binfield::pcs::uniform::UniformPlan;
use dsig_binfield::pcs::{self, BinPcsParams, BinTarget, with_binpcs_accelerator};
use dsig_binfield::poly::mle_eval_bits;
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::rng::SplitMix64;
use dsig_vulkan::Device;
use dsig_vulkan::binpcs::GpuBinPcsAccelerator;

fn rand_ext(rng: &mut SplitMix64) -> BinExt {
    BinExt(core::array::from_fn(|_| GF2_64(rng.next_u64())))
}

fn fill_words(n: usize, seed: u64) -> Vec<u64> {
    let mut out = vec![0u64; n];
    dsig_field::par::for_each_chunk_mut(&mut out, 1 << 14, |off, chunk| {
        let mut r = SplitMix64::new(seed ^ (off as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
        for slot in chunk {
            *slot = r.next_u64();
        }
    });
    out
}

fn bench_binpcs_size(
    accel: &Rc<GpuBinPcsAccelerator>,
    bit_vars: usize,
    target: BinTarget,
    skip_cpu: bool,
) {
    let mut params = BinPcsParams::for_target(bit_vars, target).unwrap();
    // Use pow_bits = 0 so benchmark measures pure cryptographic PCS prover time without PoW variance!
    params = BinPcsParams::new_with_schedule(
        params.bit_vars,
        params.log_inv_rate,
        params.fold_schedule.clone(),
        params.final_vars,
        params.target,
        0,
    )
    .unwrap();
    let n_words = 1usize << params.word_vars;
    let words = fill_words(n_words, 0xB100 + bit_vars as u64);
    let mut rng = SplitMix64::new(0xC100 + bit_vars as u64);
    let z: Vec<BinExt> = (0..bit_vars).map(|_| rand_ext(&mut rng)).collect();
    let val = mle_eval_bits(&words, &z);
    let claims = vec![(z, val)];

    // GPU warm run + timed run
    let k0 = accel.stats().gpu_kernel_ms;
    let t_gc0 = Instant::now();
    let (gpu_com, gpu_st) = accel.commit_binpcs(&params, &words).unwrap();
    let gpu_commit_ms = t_gc0.elapsed().as_secs_f64() * 1e3;
    let k1 = accel.stats().gpu_kernel_ms;

    let t_go0 = Instant::now();
    let mut t_gpu = BinTranscript::new(b"bench-binpcs");
    let gpu_pf = pcs::open(&params, &gpu_st, &claims, &mut t_gpu).unwrap();
    let gpu_open_ms = t_go0.elapsed().as_secs_f64() * 1e3;
    let k2 = accel.stats().gpu_kernel_ms;
    drop(gpu_st);

    pcs::verify(&params, &gpu_com, &claims, &gpu_pf, &mut BinTranscript::new(b"bench-binpcs"))
        .expect("verify GPU BinPcs proof");

    if skip_cpu {
        println!(
            "[BinPcs 2^{bit_vars} {target:?}] GPU commit={gpu_commit_ms:.2} ms (kern {:.2} ms) | GPU open={gpu_open_ms:.2} ms (kern {:.2} ms) | GPU total={:.2} ms | proof={} B",
            k1 - k0,
            k2 - k1,
            gpu_commit_ms + gpu_open_ms,
            gpu_pf.to_bytes().len()
        );
        return;
    }

    let t_cc0 = Instant::now();
    let (cpu_com, cpu_st) = pcs::commit(&params, &words);
    let cpu_commit_ms = t_cc0.elapsed().as_secs_f64() * 1e3;

    let t_co0 = Instant::now();
    let mut t_cpu = BinTranscript::new(b"bench-binpcs");
    let cpu_pf = pcs::open(&params, &cpu_st, &claims, &mut t_cpu).unwrap();
    let cpu_open_ms = t_co0.elapsed().as_secs_f64() * 1e3;
    drop(cpu_st);

    assert_eq!(gpu_com, cpu_com, "BinPcs 2^{bit_vars} root mismatch");
    assert_eq!(gpu_pf.to_bytes(), cpu_pf.to_bytes(), "BinPcs 2^{bit_vars} proof mismatch");

    let gpu_tot = gpu_commit_ms + gpu_open_ms;
    let cpu_tot = cpu_commit_ms + cpu_open_ms;
    println!(
        "[BinPcs 2^{bit_vars} {target:?}] parity=EXACT | commit: CPU={cpu_commit_ms:.2} ms, GPU={gpu_commit_ms:.2} ms (kern {:.2} ms, {:.2}x) | open: CPU={cpu_open_ms:.2} ms, GPU={gpu_open_ms:.2} ms (kern {:.2} ms, {:.2}x) | total: CPU={cpu_tot:.2} ms, GPU={gpu_tot:.2} ms ({:.2}x)",
        k1 - k0,
        cpu_commit_ms / gpu_commit_ms,
        k2 - k1,
        cpu_open_ms / gpu_open_ms,
        cpu_tot / gpu_tot,
    );
}

fn bench_prefix_size(
    accel: &Rc<GpuBinPcsAccelerator>,
    bit_vars: usize,
    live_rows: usize,
    target: BinTarget,
) {
    let shipped = BinPcsParams::for_target(bit_vars, target).unwrap();
    let params = BinPcsParams::new_with_schedule(
        shipped.bit_vars,
        shipped.log_inv_rate,
        shipped.fold_schedule.clone(),
        shipped.final_vars,
        shipped.target,
        0,
    )
    .unwrap();
    let plan = PrefixBinPcs::new(params, live_rows).unwrap();
    let rw = plan.row_words();
    let live_words = fill_words(live_rows * rw, 0xD100 + bit_vars as u64 + live_rows as u64);
    let mut full_words = vec![0u64; 1usize << plan.params().word_vars];
    full_words[..live_words.len()].copy_from_slice(&live_words);
    let mut rng = SplitMix64::new(0xE100 + bit_vars as u64 + live_rows as u64);
    let z: Vec<BinExt> = (0..bit_vars).map(|_| rand_ext(&mut rng)).collect();
    let val = mle_eval_bits(&full_words, &z);
    drop(full_words);
    let claims = vec![(z, val)];

    let k0 = accel.stats().gpu_kernel_ms;
    let t_gc0 = Instant::now();
    let (gpu_com, gpu_st) = with_prefix_accelerator(accel.clone(), || commit_prefix(&plan, &live_words).unwrap());
    let gpu_commit_ms = t_gc0.elapsed().as_secs_f64() * 1e3;
    let k1 = accel.stats().gpu_kernel_ms;

    let t_go0 = Instant::now();
    let gpu_pf = open_prefix(&gpu_st, &claims, &mut BinTranscript::new(b"bench-prefix")).unwrap();
    let gpu_open_ms = t_go0.elapsed().as_secs_f64() * 1e3;
    let k2 = accel.stats().gpu_kernel_ms;
    drop(gpu_st);

    verify_prefix(&plan, &gpu_com, &claims, &gpu_pf, &mut BinTranscript::new(b"bench-prefix"))
        .expect("verify GPU PrefixBinPcs proof");

    let t_cc0 = Instant::now();
    let (cpu_com, cpu_st) = commit_prefix(&plan, &live_words).unwrap();
    let cpu_commit_ms = t_cc0.elapsed().as_secs_f64() * 1e3;

    let t_co0 = Instant::now();
    let cpu_pf = open_prefix(&cpu_st, &claims, &mut BinTranscript::new(b"bench-prefix")).unwrap();
    let cpu_open_ms = t_co0.elapsed().as_secs_f64() * 1e3;
    drop(cpu_st);

    assert_eq!(gpu_com, cpu_com, "Prefix 2^{bit_vars} L={live_rows} root mismatch");
    assert_eq!(gpu_pf, cpu_pf, "Prefix 2^{bit_vars} L={live_rows} proof mismatch");

    let gpu_tot = gpu_commit_ms + gpu_open_ms;
    let cpu_tot = cpu_commit_ms + cpu_open_ms;
    println!(
        "[PrefixBinPcs 2^{bit_vars} L={live_rows} {target:?}] parity=EXACT | commit: CPU={cpu_commit_ms:.2} ms, GPU={gpu_commit_ms:.2} ms (kern {:.2} ms, {:.2}x) | open: CPU={cpu_open_ms:.2} ms, GPU={gpu_open_ms:.2} ms (kern {:.2} ms, {:.2}x) | total: CPU={cpu_tot:.2} ms, GPU={gpu_tot:.2} ms ({:.2}x)",
        k1 - k0,
        cpu_commit_ms / gpu_commit_ms,
        k2 - k1,
        cpu_open_ms / gpu_open_ms,
        cpu_tot / gpu_tot,
    );
}

fn bench_uniform_size(accel: &Rc<GpuBinPcsAccelerator>, bit_vars: usize, target: BinTarget) {
    let shipped = BinPcsParams::for_target(bit_vars, target).unwrap();
    let params = BinPcsParams::new_with_schedule(
        shipped.bit_vars,
        shipped.log_inv_rate,
        shipped.fold_schedule.clone(),
        shipped.final_vars,
        shipped.target,
        0,
    )
    .unwrap();
    let plan = UniformPlan::from_params(params, dsig_binfield::pcs::uniform::MIN_UNIFORM_ROWS_128).unwrap();
    let n_words = 1usize << plan.params.word_vars;
    let table = fill_words(n_words, 0xF100 + bit_vars as u64);
    let mut full = table.clone();
    let mut u_fill = SplitMix64::new(0x7777 + bit_vars as u64);
    for (i, slot) in full.iter_mut().enumerate() {
        if plan.is_uniform(i) {
            *slot = u_fill.next_u64();
        }
    }
    let mut rng = SplitMix64::new(0x8888 + bit_vars as u64);
    let z: Vec<BinExt> = (0..bit_vars).map(|_| rand_ext(&mut rng)).collect();
    let val = mle_eval_bits(&full, &z);
    drop(full);
    let claims = vec![(z, val)];

    let mut u_gpu = SplitMix64::new(0x7777 + bit_vars as u64);
    let k0 = accel.stats().gpu_kernel_ms;
    let t_gc0 = Instant::now();
    let (gpu_com, gpu_st) = with_binpcs_accelerator(accel.clone(), || plan.commit(&table, || u_gpu.next_u64()));
    let gpu_commit_ms = t_gc0.elapsed().as_secs_f64() * 1e3;
    let k1 = accel.stats().gpu_kernel_ms;

    let t_go0 = Instant::now();
    let gpu_pf = plan
        .open(&gpu_st, &claims, None, &mut BinTranscript::new(b"bench-uniform"))
        .unwrap();
    let gpu_open_ms = t_go0.elapsed().as_secs_f64() * 1e3;
    let k2 = accel.stats().gpu_kernel_ms;
    drop(gpu_st);

    plan.verify(&gpu_com, &claims, None, &gpu_pf, &mut BinTranscript::new(b"bench-uniform"))
        .expect("verify GPU UniformPlan proof");

    let mut u_cpu = SplitMix64::new(0x7777 + bit_vars as u64);
    let t_cc0 = Instant::now();
    let (cpu_com, cpu_st) = plan.commit(&table, || u_cpu.next_u64());
    let cpu_commit_ms = t_cc0.elapsed().as_secs_f64() * 1e3;

    let t_co0 = Instant::now();
    let cpu_pf = plan
        .open(&cpu_st, &claims, None, &mut BinTranscript::new(b"bench-uniform"))
        .unwrap();
    let cpu_open_ms = t_co0.elapsed().as_secs_f64() * 1e3;
    drop(cpu_st);

    assert_eq!(gpu_com, cpu_com, "UniformPlan 2^{bit_vars} root mismatch");
    assert_eq!(gpu_pf.to_bytes(), cpu_pf.to_bytes(), "UniformPlan 2^{bit_vars} proof mismatch");

    let gpu_tot = gpu_commit_ms + gpu_open_ms;
    let cpu_tot = cpu_commit_ms + cpu_open_ms;
    println!(
        "[UniformPlan J=16 2^{bit_vars} {target:?}] parity=EXACT | commit: CPU={cpu_commit_ms:.2} ms, GPU={gpu_commit_ms:.2} ms (kern {:.2} ms, {:.2}x) | open: CPU={cpu_open_ms:.2} ms, GPU={gpu_open_ms:.2} ms (kern {:.2} ms, {:.2}x) | total: CPU={cpu_tot:.2} ms, GPU={gpu_tot:.2} ms ({:.2}x)",
        k1 - k0,
        cpu_commit_ms / gpu_commit_ms,
        k2 - k1,
        cpu_open_ms / gpu_open_ms,
        cpu_tot / gpu_tot,
    );
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let section = args
        .windows(2)
        .find(|w| w[0] == "--section")
        .map(|w| w[1].as_str())
        .unwrap_or("all");
    let dev = Rc::new(Device::open().expect("open Vulkan GPU"));
    println!(
        "GPU: {} ({}) | Vulkan {:?} | sg32={} | max_ssbo={} MiB | max_wg_x={} | CPU threads={} | clmul={:?}",
        dev.info().name,
        dev.info().device_type,
        dev.info().api_version,
        dev.info().has_subgroup_size_control_32,
        dev.info().max_storage_buffer_range / (1 << 20),
        dev.info().max_work_group_count_x,
        dsig_field::par::threads(),
        dsig_binfield::clmul::backend(),
    );
    let accel = Rc::new(GpuBinPcsAccelerator::new(dev.clone()).expect("sg32 required"));

    // Warm up VRAM buffer pool and shaders once at 2^20 bits.
    {
        let p = BinPcsParams::for_target(20, BinTarget::Classical128).unwrap();
        let w = fill_words(1 << p.word_vars, 1);
        let _ = accel.commit_binpcs(&p, &w).unwrap();
    }

    // `--sizes 27,28,30` picks the monolithic sizes (default 24, 27, 29, 30 and Qrom128 at 27).
    let sizes: Option<Vec<usize>> = args
        .windows(2)
        .find(|w| w[0] == "--sizes")
        .map(|w| w[1].split(',').map(|s| s.parse().expect("--sizes takes bit counts")).collect());
    if section == "all" || section == "binpcs" {
        println!("\n=== 1. Monolithic BinPcs (Classical128 & Qrom128, pow_bits=0) ===");
        for &bv in sizes.as_deref().unwrap_or(&[24, 27, 29, 30]) {
            bench_binpcs_size(&accel, bv, BinTarget::Classical128, false);
        }
        if sizes.is_none() {
            bench_binpcs_size(&accel, 27, BinTarget::Qrom128, false);
        }
    }

    if section == "all" || section == "uniform" {
        println!("\n=== 2. UniformPlan (J = 16 Coset Hiding, Classical128 & Qrom128, pow_bits=0) ===");
        for bv in [24usize, 27, 29] {
            bench_uniform_size(&accel, bv, BinTarget::Classical128);
        }
        bench_uniform_size(&accel, 27, BinTarget::Qrom128);
    }

    if section == "all" || section == "prefix24_27" {
        println!("\n=== 3a. PrefixBinPcs 2^24 & 2^27 (L = 36, 45, 64, Classical128 & Qrom128, pow_bits=0) ===");
        for bv in [24usize, 27] {
            for l in [36usize, 45, 64] {
                bench_prefix_size(&accel, bv, l, BinTarget::Classical128);
            }
        }
        // `Qrom128` at `2^27` has shipped `f0 = 5` (32 rows -> L=18, 23, 32); `2^28` has `f0 = 6` (64 rows -> L=36, 45, 64)!
        bench_prefix_size(&accel, 27, 18, BinTarget::Qrom128);
        bench_prefix_size(&accel, 27, 23, BinTarget::Qrom128);
        bench_prefix_size(&accel, 28, 36, BinTarget::Qrom128);
        bench_prefix_size(&accel, 28, 45, BinTarget::Qrom128);
    }

    if section == "all" || section == "prefix29_30" {
        println!("\n=== 3b. PrefixBinPcs 2^29 & 2^30 (L = 36, 45, 64, Classical128, pow_bits=0) ===");
        for bv in [29usize, 30] {
            for l in [36usize, 45, 64] {
                bench_prefix_size(&accel, bv, l, BinTarget::Classical128);
            }
        }
    }

    println!("\nFinal VRAM pool stats: {:?} | Cumulative accel stats: {:?}", dev.pool_stats(), accel.stats());
}
