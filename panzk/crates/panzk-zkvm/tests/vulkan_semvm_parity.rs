//! End-to-end `sem_vm` & `.zolean` (`zkLean` / `zkHOL`) hiding `Uniform` (`ZKU1`) and
//! transparent `BinPcs` (`SPO2`) GPU vs CPU bit-for-bit parity tests and wall-time comparison.
//!
//! Run with `--features vulkan`. Without a Vulkan GPU every test fails; with
//! `DSIG_VULKAN_ALLOW_SKIP` set it says so and returns.

#![cfg(feature = "vulkan")]

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();

use std::collections::BTreeSet;
use std::time::Instant;

use dsig_binfield::{BinTarget, BinZkProfile};
use dsig_slab::gpu::{GpuService, try_with_gpu};
use panzk_zkvm::zklean::{DEFAULT_WIT, ZkLeanTables};
use panzk_zkvm::zolean::{ZoleanCert, ZoleanWitness, zklean_semvm_program};
use panzk_zkvm::sem_vm::{SemBinPcsPolicy, SemHidingPolicy, SemProveOptions};

fn gpu(test: &str) -> Option<GpuService> {
    // Explicit scopes below still use the service. Keep the CPU reference on the host
    // even if a workshop machine has DSIG_SLAB_GPU=auto in its environment.
    dsig_slab::gpu::set_gpu_policy(dsig_slab::gpu::GpuPolicy::Off);
    match GpuService::start() {
        Ok(service) => {
            let info = service.info();
            eprintln!("{test}: {} Vulkan {:?} driver {:#x} subgroup {} ({}..={})",
                info.name, info.api_version, info.driver_version, info.subgroup_size, info.min_subgroup_size, info.max_subgroup_size);
            Some(service)
        }
        Err(e) => {
            assert!(
                std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none() && std::env::var_os("DSIG_VULKAN_ALLOW_SKIP").is_some(),
                "{test}: no Vulkan GPU (DSIG_VULKAN_ALLOW_SKIP=1 passes over it): {e}"
            );
            eprintln!("{test}: skipped: no Vulkan device with subgroup-32 compute ({e})");
            None
        }
    }
}

#[test]
fn sem_vm_zolean_zk_uniform_and_binpcs_gpu_matches_cpu_bit_for_bit() {
    let Some(service) = gpu("sem_vm_zolean_vulkan_parity") else { return };
    let dev = service.client();

    let parsed = ZkLeanTables::parse(DEFAULT_WIT).expect("parse zklean_default.zlwit");
    let (env, wit) = ZoleanWitness::from_zlwit(&parsed, &BTreeSet::new()).expect("convert zlwit");
    let (exec, _goal_hash) = wit.execute(&env).expect("execute zklean witness");
    let prog = zklean_semvm_program();

    // Warm up Vulkan pipelines once before timing.
    let _ = prog
        .prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Classical128, dsig_binfield::Destination::Offchain), [0x01; 32]).on_vulkan(dev.clone()))
        .expect("warmup binpcs vulkan");

    // 1. `SemVmProgram::prove` under a `SemBinPcsPolicy` on the Vulkan device vs the CPU (`Qrom128`, `SPO2`):
    let t_cpu_b = Instant::now();
    let cpu_binpcs = prog
        .prove(&exec, &SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain), [0x11; 32]))
        .expect("CPU BinPcs prove");
    let cpu_binpcs_ms = t_cpu_b.elapsed().as_secs_f64() * 1e3;

    let t_gpu_b = Instant::now();
    let gpu_options = SemProveOptions::new(SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain), [0x11; 32]).on_vulkan(dev.clone());
    let gpu_binpcs = prog.prove(&exec, &gpu_options).expect("GPU BinPcs prove");
    let stats_b = gpu_options.vulkan_stats().expect("Vulkan options");
    let gpu_binpcs_ms = t_gpu_b.elapsed().as_secs_f64() * 1e3;

    assert_eq!(stats_b.cpu_fallbacks, 0, "zero silent CPU fallback");
    assert_eq!(stats_b.binpcs_commits, 1, "BinPcs commit must execute on GPU");
    assert_eq!(stats_b.binpcs_opens, 1, "BinPcs open must execute on GPU");
    assert!(stats_b.pow_grinds >= 1, "Qrom128 PoW grind must execute on GPU");
    assert!(stats_b.pointer_link_batch_sessions >= 1, "PointerLinkCo batches must execute on GPU");
    assert!(stats_b.pointer_link_row_sessions >= 1, "PointerLinkCo row sumchecks must execute on GPU");
    assert_eq!(gpu_binpcs.to_bytes(), cpu_binpcs.to_bytes(), "SemVm BinPcs proof bytes differ!");
    prog.verify(&exec.statement, &gpu_binpcs, &SemBinPcsPolicy::new(BinTarget::Qrom128, dsig_binfield::Destination::Offchain))
        .expect("CPU verifier accepts GPU proof");
    eprintln!(
        "[sem_vm zkLean BinPcs Qrom128] parity=EXACT | CPU={cpu_binpcs_ms:.2} ms | GPU={gpu_binpcs_ms:.2} ms (pcs_kern={:.2} ms, pow_kern={:.2} ms [{}], dense_kern={:.2} ms [{}], pl_row_kern={:.2} ms [{}], gf64_rank_kern={:.2} ms [{}]) | proof={} B",
        stats_b.binpcs_gpu_kernel_ms,
        stats_b.pow_gpu_kernel_ms,
        stats_b.pow_grinds,
        stats_b.dense_gpu_kernel_ms,
        stats_b.dense_sessions_started,
        stats_b.pointer_link_row_gpu_kernel_ms,
        stats_b.pointer_link_row_sessions,
        stats_b.gf64_rank_gpu_kernel_ms,
        stats_b.gf64_rank_calls,
        gpu_binpcs.to_bytes().len(),
    );

    // 2. `SemVmProgram::prove` under a `SemHidingPolicy` on the Vulkan device vs the CPU (`Everyday80`, `Standard128`, `Qrom148`):
    for (label, profile) in [
        ("Everyday80/Classical128", BinZkProfile::Everyday80),
        ("Standard128/Qrom128", BinZkProfile::Standard128),
        ("Qrom148", BinZkProfile::Qrom148),
    ] {
        let t_cpu_z = Instant::now();
        let cpu_zk = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0x22; 32])).expect("CPU prove_zk");
        let cpu_zk_ms = t_cpu_z.elapsed().as_secs_f64() * 1e3;

        let t_gpu_z = Instant::now();
        let gpu_options = SemProveOptions::with_fixed_seed_for_testing(SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain), [0x22; 32]).on_vulkan(dev.clone());
        let gpu_zk = prog.prove(&exec, &gpu_options).expect("GPU hiding prove");
        let stats_z = gpu_options.vulkan_stats().expect("Vulkan options");
        let gpu_zk_ms = t_gpu_z.elapsed().as_secs_f64() * 1e3;

        assert_eq!(stats_z.cpu_fallbacks, 0, "zero silent CPU fallback");
        assert!(stats_z.binpcs_commits >= 1, "UniformPlan commit must execute on GPU");
        assert!(stats_z.binpcs_opens >= 1, "UniformPlan open must execute on GPU");
        assert!(stats_z.pow_grinds >= 1, "UniformPlan PoW grind must execute on GPU");
        assert!(stats_z.gf64_rank_calls >= 1, "UniformPlan general_position GF(2^64) rank must execute on GPU");
        assert!(stats_z.pointer_link_batch_sessions >= 1, "PointerLinkCo batches must execute on GPU");
        assert!(stats_z.pointer_link_row_sessions >= 1, "PointerLinkCo row sumchecks must execute on GPU");
        assert_eq!(
            gpu_zk.to_bytes(),
            cpu_zk.to_bytes(),
            "SemVm ZK Uniform ({label}) proof bytes differ!"
        );
        prog.verify(&exec.statement, &gpu_zk, &SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain))
            .expect("CPU verify_zk accepts GPU proof");
        eprintln!(
            "[sem_vm zkLean ZK Uniform ({label})] parity=EXACT | CPU={cpu_zk_ms:.2} ms | GPU={gpu_zk_ms:.2} ms (pcs_kern={:.2} ms, pow_kern={:.2} ms [{}], gf64_rank_kern={:.2} ms [{}], dense_kern={:.2} ms [{}], pl_row_kern={:.2} ms [{}]) | proof={} B",
            stats_z.binpcs_gpu_kernel_ms,
            stats_z.pow_gpu_kernel_ms,
            stats_z.pow_grinds,
            stats_z.gf64_rank_gpu_kernel_ms,
            stats_z.gf64_rank_calls,
            stats_z.dense_gpu_kernel_ms,
            stats_z.dense_sessions_started,
            stats_z.pointer_link_row_gpu_kernel_ms,
            stats_z.pointer_link_row_sessions,
            gpu_zk.to_bytes().len(),
        );
    }

    // 3. End-to-end `.zolean` (`ZoleanCert::prove_zklean_zk_with_fixed_seed_for_testing`) inside `try_with_gpu`:
    let t_cpu_zl = Instant::now();
    let cpu_cert = ZoleanCert::prove_zklean_zk_with_fixed_seed_for_testing(
        &env,
        &wit,
        BinZkProfile::Standard128,
        [0x33; 32],
    )
    .expect("CPU zolean zk");
    let cpu_zl_ms = t_cpu_zl.elapsed().as_secs_f64() * 1e3;

    let t_gpu_zl = Instant::now();
    let (gpu_cert_res, stats_zl) = try_with_gpu(&dev, || {
        ZoleanCert::prove_zklean_zk_with_fixed_seed_for_testing(
            &env,
            &wit,
            BinZkProfile::Standard128,
            [0x33; 32],
        )
    })
    .expect("vulkan scope");
    let gpu_cert = gpu_cert_res.expect("GPU zolean zk");
    let gpu_zl_ms = t_gpu_zl.elapsed().as_secs_f64() * 1e3;

    assert_eq!(stats_zl.cpu_fallbacks, 0);
    assert!(stats_zl.binpcs_commits >= 1 && stats_zl.binpcs_opens >= 1);
    assert!(stats_zl.pow_grinds >= 1 && stats_zl.gf64_rank_calls >= 1);
    assert_eq!(gpu_cert.to_bytes(), cpu_cert.to_bytes(), ".zolean ZK Uniform wire bytes differ!");
    let goal = wit.compute_goal_hash().expect("goal hash");
    gpu_cert
        .verify_closed(&env.env_root, &goal, BinZkProfile::Standard128, BinTarget::Qrom128)
        .expect("CPU ZoleanCert::verify_closed accepts GPU .zolean");
    eprintln!(
        "[.zolean zkLean ZK Uniform Standard128] parity=EXACT | CPU={cpu_zl_ms:.2} ms | GPU={gpu_zl_ms:.2} ms (pcs_kern={:.2} ms, pow_kern={:.2} ms, gf64_rank_kern={:.2} ms, dense_kern={:.2} ms, pl_row_kern={:.2} ms) | cert={} B",
        stats_zl.binpcs_gpu_kernel_ms,
        stats_zl.pow_gpu_kernel_ms,
        stats_zl.gf64_rank_gpu_kernel_ms,
        stats_zl.dense_gpu_kernel_ms,
        stats_zl.pointer_link_row_gpu_kernel_ms,
        gpu_cert.to_bytes().len(),
    );
}

/// A hiding proof of an sBPF shard, large enough that its step rows are evaluated and its lanes
/// folded on the device, has the CPU prover's bytes under one seed; the receiver accepts it and
/// refuses it with a bit changed at places spread over the whole proof.
#[test]
fn sbpf_shard_zk_proof_made_on_the_gpu_has_the_cpu_bytes() {
    use panzk_zkvm::sbpf_zk_exec::{
        SBPF_MM_INPUT_START, SbpfVersion, build_defi_amm_token2022_swap_workload, execute_sbpf_shard_semvm, pinned_sbpf_zk_exec_program,
    };
    use panzk_zkvm::sem_vm::SemVmZkProof;

    let Some(service) = gpu("sbpf_shard_zk_proof") else { return };
    let input = build_defi_amm_token2022_swap_workload(SbpfVersion::V3, 0, SBPF_MM_INPUT_START, 19, 1_000, 100, 50_000, 1);
    let (_, _, exec) = execute_sbpf_shard_semvm(&input, [1, 2, 3, 4]).expect("execute shard");
    let prog = pinned_sbpf_zk_exec_program().expect("sbpf program");
    for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
        let policy = || SemHidingPolicy::new(profile, dsig_binfield::Destination::Offchain);
        let options = || SemProveOptions::with_fixed_seed_for_testing(policy(), [0x5b; 32]);
        let cpu = prog.prove(&exec, &options()).expect("CPU shard proof").to_bytes();
        let on_gpu = options().on_vulkan(service.client());
        let gpu = prog.prove(&exec, &on_gpu).expect("GPU shard proof").to_bytes();
        let stats = on_gpu.vulkan_stats().expect("Vulkan options");
        assert_eq!(stats.cpu_fallbacks, 0);
        assert!(stats.lane_row_regions >= 1, "the step rows are evaluated on the device: {stats:?}");
        assert!(stats.lane_folds >= 1, "lanes are folded on the device: {stats:?}");
        assert!(gpu == cpu, "{profile:?}: the GPU's proof bytes differ");
        let accepts = |bytes: &[u8]| SemVmZkProof::from_bytes(bytes).is_some_and(|p| prog.verify(&exec.statement, &p, &policy()).is_ok());
        assert!(accepts(&gpu));
        for k in 0..16 {
            let mut bad = gpu.clone();
            let at = (2 * k + 1) * gpu.len() / 32;
            bad[at] ^= 1 << (k % 8);
            assert!(!accepts(&bad), "{profile:?}: bit {} of byte {at} changed", k % 8);
        }
    }
}

/// The Twist-port books of `sem_vm_twist_ports` (a register file and a RAM as memories whose cycle
/// table is the step region's lanes) prove on the device with the CPU prover's bytes, transparent
/// and hiding, and the receiver accepts the device's proofs. `SEMVM_TWIST_STEPS` steps (default
/// 4096); prints both provers' wall times.
#[test]
fn twist_port_books_made_on_the_gpu_have_the_cpu_bytes() {
    use dsig_binfield::Destination;
    use panzk_zkvm::sem_vm::SemVmProgram;

    let Some(service) = gpu("twist_port_books") else { return };
    let steps: u64 = std::env::var("SEMVM_TWIST_STEPS").ok().and_then(|s| s.parse().ok()).unwrap_or(4096);
    for name in ["twist_vm", "twist_vm_mux"] {
        let path = format!("{}/artifacts/sem_vm/{name}.sembook", env!("CARGO_MANIFEST_DIR"));
        let bytes = std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e} (scripts/emit-all panzk/sem-vm-twist)"));
        let prog = SemVmProgram::from_lean_book_bytes(&bytes).unwrap_or_else(|e| panic!("{name}: {e:?}"));
        let exec = prog.execute(0, 0x0123_4567_89ab_cdef, steps, 1 << 40, [0; 4], Vec::new()).expect("the book runs");
        for target in [BinTarget::Everyday80, BinTarget::Qrom128] {
            let policy = || SemBinPcsPolicy::new(target, Destination::Offchain);
            let t = Instant::now();
            let cpu = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(policy(), [0x71; 32])).expect("CPU proof");
            let cpu_ms = t.elapsed().as_secs_f64() * 1e3;
            let on_gpu = SemProveOptions::with_fixed_seed_for_testing(policy(), [0x71; 32]).on_vulkan(service.client());
            let t = Instant::now();
            let gpu = prog.prove(&exec, &on_gpu).expect("GPU proof");
            let gpu_ms = t.elapsed().as_secs_f64() * 1e3;
            let stats = on_gpu.vulkan_stats().expect("Vulkan options");
            assert_eq!(stats.cpu_fallbacks, 0, "{name} {target:?}");
            assert!(stats.binpcs_commits > 0 && stats.binpcs_opens > 0, "{name} {target:?} missing GPU PCS work: {stats:?}");
            assert_eq!(gpu.inner.twists.len(), cpu.inner.twists.len());
            assert!(gpu.to_bytes() == cpu.to_bytes(), "{name} {target:?}: the GPU's proof bytes differ");
            prog.verify(&exec.statement, &gpu, &policy()).expect("the receiver accepts the GPU's proof");
            eprintln!(
                "[twist {name} {steps} steps, transparent {target:?}] CPU {cpu_ms:.1} ms | GPU {gpu_ms:.1} ms ({} dense sessions, {} zerocheck regions, {} lane folds) | {} B",
                stats.dense_sessions_started,
                stats.zerocheck_regions,
                stats.lane_folds,
                gpu.to_bytes().len()
            );
        }
        for profile in [BinZkProfile::Everyday80, BinZkProfile::Standard128] {
            let policy = || SemHidingPolicy::new(profile, Destination::Offchain);
            let t = Instant::now();
            let cpu = prog.prove(&exec, &SemProveOptions::with_fixed_seed_for_testing(policy(), [0x72; 32])).expect("CPU proof");
            let cpu_ms = t.elapsed().as_secs_f64() * 1e3;
            let on_gpu = SemProveOptions::with_fixed_seed_for_testing(policy(), [0x72; 32]).on_vulkan(service.client());
            let t = Instant::now();
            let gpu = prog.prove(&exec, &on_gpu).expect("GPU proof");
            let gpu_ms = t.elapsed().as_secs_f64() * 1e3;
            let stats = on_gpu.vulkan_stats().expect("Vulkan options");
            assert_eq!(stats.cpu_fallbacks, 0, "{name} {profile:?}");
            assert!(stats.binpcs_commits > 0 && stats.binpcs_opens > 0, "{name} {profile:?} missing GPU PCS work: {stats:?}");
            assert!(gpu.to_bytes() == cpu.to_bytes(), "{name} {profile:?}: the GPU's proof bytes differ");
            prog.verify(&exec.statement, &gpu, &policy()).expect("the receiver accepts the GPU's proof");
            eprintln!(
                "[twist {name} {steps} steps, hiding {profile:?}] CPU {cpu_ms:.1} ms | GPU {gpu_ms:.1} ms ({} dense sessions, {} zerocheck regions, {} lane folds) | {} B",
                stats.dense_sessions_started,
                stats.zerocheck_regions,
                stats.lane_folds,
                gpu.to_bytes().len()
            );
        }
    }
}
