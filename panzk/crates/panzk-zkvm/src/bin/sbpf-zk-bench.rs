// SPDX-License-Identifier: AGPL-3.0-or-later
//! `sbpf-zk-bench` — Hardware Benchmark CLI for Full Stateful `sBPF v0..v3` Execution ZK
//! (`SemVm` / `WordSystem` + Sharded `GigacircuitSparseRam` + RX 6750 XT `dsig-vulkan` GPU).
//!
//! Usage examples:
//!   DSIG_THREADS=1  sbpf-zk-bench --mode all --profile both
//!   DSIG_THREADS=8  sbpf-zk-bench --mode all --profile both
//!   DSIG_THREADS=16 sbpf-zk-bench --mode all --profile both
//!   DSIG_THREADS=8  sbpf-zk-bench --mode all --profile both --gpu

// Large tables on transparent huge pages (dsig_field::huge_alloc): fewer page faults when proving.
dsig_field::huge_pages_allocator!();

use std::time::Instant;

use dsig_binfield::BinZkProfile;
use panzk_zkvm::sbpf_zk_exec::{
    LiftedSettlementLane, SBPF_MM_INPUT_START, SbpfVersion,
    build_defi_amm_token2022_swap_workload, build_sharded_defi_wave,
    build_spl_token_transfer_checked_workload, prove_lifted_settlement_batch_zk,
    prove_sbpf_shard_zk, prove_sbpf_wave_zk, trace_sbpf_shard,
    verify_lifted_settlement_batch_zk, verify_sbpf_shard_zk, verify_sbpf_wave_zk,
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum BenchMode {
    Single,
    Waves,
    Lifted,
    All,
}

fn median_ms(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(|a, b| a.partial_cmp(b).unwrap());
    xs[xs.len() / 2]
}

fn profile_name(p: BinZkProfile) -> &'static str {
    match p {
        BinZkProfile::Everyday80 => "Everyday80",
        BinZkProfile::Standard128 => "Standard128",
        BinZkProfile::Qrom148 => "Qrom148",
        BinZkProfile::Common128 => "Common128",
    }
}

fn parse_profiles(arg: &str) -> Vec<BinZkProfile> {
    match arg {
        "everyday80" | "ev80" => vec![BinZkProfile::Everyday80],
        "standard128" | "std128" => vec![BinZkProfile::Standard128],
        "both" => vec![BinZkProfile::Everyday80, BinZkProfile::Standard128],
        other => panic!("unknown --profile '{other}' (expected everyday80 | standard128 | both)"),
    }
}

fn parse_mode(arg: &str) -> BenchMode {
    match arg {
        "single" => BenchMode::Single,
        "waves" => BenchMode::Waves,
        "lifted" => BenchMode::Lifted,
        "all" => BenchMode::All,
        other => panic!("unknown --mode '{other}' (expected single | waves | lifted | all)"),
    }
}

fn main() {
    let mut mode = BenchMode::All;
    let mut profiles = vec![BinZkProfile::Everyday80, BinZkProfile::Standard128];
    let mut use_gpu = false;
    let mut max_wave: usize = 64;
    let mut wave_ticks: u64 = 16;
    // One single-call workload of this many ticks instead of the three below, `repeat` times each.
    let mut only_ticks: Option<u64> = None;
    let mut repeat: usize = 1;

    let mut args = std::env::args().skip(1);
    while let Some(a) = args.next() {
        match a.as_str() {
            "--mode" => mode = parse_mode(&args.next().expect("--mode value")),
            "--profile" => profiles = parse_profiles(&args.next().expect("--profile value")),
            "--gpu" => use_gpu = true,
            "--max-wave" => max_wave = args.next().expect("--max-wave").parse().unwrap(),
            "--wave-ticks" => wave_ticks = args.next().expect("--wave-ticks").parse().unwrap(),
            "--ticks" => only_ticks = Some(args.next().expect("--ticks").parse().unwrap()),
            "--repeat" => repeat = args.next().expect("--repeat").parse().unwrap(),
            "-h" | "--help" => {
                println!(
                    "usage: sbpf-zk-bench [--mode single|waves|lifted|all] [--profile everyday80|standard128|both] [--gpu] [--max-wave 64] [--wave-ticks 16] [--ticks N] [--repeat N]"
                );
                return;
            }
            other => panic!("unknown flag '{other}'"),
        }
    }

    let threads = dsig_field::par::threads();
    #[cfg(feature = "vulkan")]
    let gpu_service = if use_gpu {
        let svc = dsig_slab::gpu::GpuService::start().expect("Vulkan GPU requested via --gpu");
        println!(
            "# Device: Vulkan GPU '{}' (API {:?}) + {} CPU worker thread(s)",
            svc.info().name,
            svc.info().api_version,
            threads
        );
        // Warm up GPU pipelines once before timing:
        let warm_inp = build_spl_token_transfer_checked_workload(
            SbpfVersion::V3,
            0,
            SBPF_MM_INPUT_START,
            1_000_000,
            500_000,
            25_000,
            6,
        );
        let _ = panzk_zkvm::sbpf_zk_exec::prove_sbpf_shard_zk_vulkan(
            &warm_inp,
            BinZkProfile::Everyday80,
            [0x01; 32],
            svc.client(),
        )
        .expect("GPU warmup");
        Some(svc)
    } else {
        println!("# Device: CPU only ({} worker thread(s))", threads);
        None
    };

    #[cfg(not(feature = "vulkan"))]
    {
        if use_gpu {
            panic!("--gpu requires building panzk-zkvm with `--features vulkan`");
        }
        println!("# Device: CPU only ({} worker thread(s))", threads);
    }

    let backend_label = if use_gpu { "Vulkan-GPU" } else { "CPU" };
    println!(
        "| Workload | Backend | Threads | Profile | Shards | sBPF Cycles (CU) | Prove (ms) | Throughput (kHz) | Verify (ms) | Proof Size (B) |"
    );
    println!(
        "|---|---|---:|---|---:|---:|---:|---:|---:|---:|"
    );

    if matches!(mode, BenchMode::Single | BenchMode::All) {
        // Warm up static book + JIT once:
        let spl_warm = build_spl_token_transfer_checked_workload(
            SbpfVersion::V3,
            0,
            SBPF_MM_INPUT_START,
            1_000_000,
            500_000,
            25_000,
            6,
        );
        let _ = prove_sbpf_shard_zk(&spl_warm, BinZkProfile::Everyday80, [0x09; 32])
            .expect("CPU warmup");

        // Single-call DeFi/Token workloads spanning ~2,000 to ~15,000 sBPF cycles:
        for (label, ticks) in [
            ("CLMM+Token2022 (~2.1k cyc)", 19u64),
            ("CLMM+Token2022 (~7.6k cyc)", 69u64),
            ("CLMM+Token2022 (~14.8k cyc)", 135u64),
        ]
        .into_iter()
        .filter(|w| only_ticks.is_none_or(|t| t == w.1))
        {
            let inp = build_defi_amm_token2022_swap_workload(
                SbpfVersion::V3,
                0,
                SBPF_MM_INPUT_START,
                ticks,
                1_000,
                100,
                50_000,
                1,
            );
            let tr = trace_sbpf_shard(&inp).expect("trace single workload");
            for &prof in profiles.iter().flat_map(|p| std::iter::repeat_n(p, repeat)) {
                let t0 = Instant::now();
                #[cfg(feature = "vulkan")]
                let (proof, gpu_note) = if let Some(svc) = &gpu_service {
                    let (pf, _, _, st) = panzk_zkvm::sbpf_zk_exec::prove_sbpf_shard_zk_vulkan(
                        &inp,
                        prof,
                        [0x42; 32],
                        svc.client(),
                    )
                    .expect("GPU single prove");
                    assert_eq!(st.cpu_fallbacks, 0, "zero silent CPU fallback");
                    (
                        pf,
                        Some(format!(
                            "pcs={:.1}ms pow={:.1}ms dense={:.1}ms pl={:.1}ms rank={:.1}ms",
                            st.binpcs_gpu_kernel_ms,
                            st.pow_gpu_kernel_ms,
                            st.dense_gpu_kernel_ms,
                            st.pointer_link_row_gpu_kernel_ms,
                            st.gf64_rank_gpu_kernel_ms
                        )),
                    )
                } else {
                    let (pf, _, _) = prove_sbpf_shard_zk(&inp, prof, [0x42; 32]).expect("CPU single prove");
                    (pf, None)
                };
                #[cfg(not(feature = "vulkan"))]
                let (proof, gpu_note): (_, Option<String>) = {
                    let (pf, _, _) = prove_sbpf_shard_zk(&inp, prof, [0x42; 32]).expect("CPU single prove");
                    (pf, None)
                };
                let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
                let khz = (tr.cu_used as f64) / prove_ms;

                let mut v_samples = Vec::with_capacity(5);
                for _ in 0..5 {
                    let tv = Instant::now();
                    verify_sbpf_shard_zk(&proof.public_io, &proof, prof).expect("verify single proof");
                    v_samples.push(tv.elapsed().as_secs_f64() * 1e3);
                }
                let verify_ms = median_ms(v_samples);
                println!(
                    "| {label} | {backend_label} | {threads} | {} | 1 | {} | {:.2} | {:.2} | {:.2} | {} |",
                    profile_name(prof),
                    tr.cu_used,
                    prove_ms,
                    khz,
                    verify_ms,
                    proof.proof_byte_len()
                );
                if let Some(note) = gpu_note {
                    eprintln!("#   [GPU kernels {label} {}]: {note}", profile_name(prof));
                }
            }
        }
    }

    if matches!(mode, BenchMode::Waves | BenchMode::All) {
        for num_shards in [4usize, 16, 64] {
            if num_shards > max_wave {
                continue;
            }
            let wave_inputs = build_sharded_defi_wave(SbpfVersion::V3, num_shards, wave_ticks);
            for &prof in &profiles {
                let t0 = Instant::now();
                #[cfg(feature = "vulkan")]
                let wave_proof = if let Some(svc) = &gpu_service {
                    let (wp, stats) = panzk_zkvm::sbpf_zk_exec::prove_sbpf_wave_zk_vulkan(
                        &wave_inputs,
                        prof,
                        [0x55; 32],
                        svc.client(),
                    )
                    .expect("GPU wave prove");
                    assert!(stats.iter().all(|s| s.cpu_fallbacks == 0));
                    wp
                } else {
                    prove_sbpf_wave_zk(&wave_inputs, prof, [0x55; 32]).expect("CPU wave prove")
                };
                #[cfg(not(feature = "vulkan"))]
                let wave_proof =
                    prove_sbpf_wave_zk(&wave_inputs, prof, [0x55; 32]).expect("CPU wave prove");

                let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
                let total_cu = wave_proof.total_cu_used();
                let khz = (total_cu as f64) / prove_ms;

                let mut v_samples = Vec::with_capacity(3);
                for _ in 0..3 {
                    let tv = Instant::now();
                    verify_sbpf_wave_zk(&wave_proof, prof).expect("verify wave proof");
                    v_samples.push(tv.elapsed().as_secs_f64() * 1e3);
                }
                let verify_ms = median_ms(v_samples);
                println!(
                    "| Wave {num_shards}-tx ({wave_ticks} ticks/tx) | {backend_label} | {threads} | {} | {num_shards} | {total_cu} | {:.2} | {:.2} | {:.2} | {} |",
                    profile_name(prof),
                    prove_ms,
                    khz,
                    verify_ms,
                    wave_proof.total_proof_bytes()
                );
            }
        }
    }

    if matches!(mode, BenchMode::Lifted | BenchMode::All) {
        // Lifted basic-block `WPRG` SIMD settlement batch (256 Token-2022 transfers, ~35 equiv sBPF insns/lane = 8,960 equiv CUs):
        let num_lanes = 256usize;
        let lanes: Vec<LiftedSettlementLane> = (0..num_lanes)
            .map(|i| {
                let gross = 10_000 + (i as u64) * 100;
                let fee = gross / 100;
                let net = gross - fee;
                LiftedSettlementLane {
                    src_pre: 1_000_000 + (i as u64) * 500,
                    src_post: 1_000_000 + (i as u64) * 500 - gross,
                    dst_pre: 250_000,
                    dst_post: 250_000 + net,
                    fee_vault_pre: 10_000,
                    fee_vault_post: 10_000 + fee,
                    gross_amt: gross,
                    net_amt: net,
                    fee_amt: fee,
                    max_fee: 5_000,
                    min_net_out: net - 1,
                    auth_ok: 1,
                }
            })
            .collect();
        let equiv_sbpf_cu = (num_lanes as u64) * 35;

        for &prof in &profiles {
            let t0 = Instant::now();
            #[cfg(feature = "vulkan")]
            let batch_proof = if let Some(svc) = &gpu_service {
                let (res, st) = dsig_slab::gpu::try_with_gpu(&svc.client(), || {
                    prove_lifted_settlement_batch_zk(&lanes, prof, [0x77; 32])
                })
                .expect("GPU scope");
                assert_eq!(st.cpu_fallbacks, 0);
                res.expect("GPU lifted batch prove")
            } else {
                prove_lifted_settlement_batch_zk(&lanes, prof, [0x77; 32])
                    .expect("CPU lifted batch prove")
            };
            #[cfg(not(feature = "vulkan"))]
            let batch_proof = prove_lifted_settlement_batch_zk(&lanes, prof, [0x77; 32])
                .expect("CPU lifted batch prove");

            let prove_ms = t0.elapsed().as_secs_f64() * 1e3;
            let khz = (equiv_sbpf_cu as f64) / prove_ms;
            let mut v_samples = Vec::with_capacity(5);
            for _ in 0..5 {
                let tv = Instant::now();
                verify_lifted_settlement_batch_zk(&batch_proof.public_folds, &batch_proof, prof)
                    .expect("verify lifted batch");
                v_samples.push(tv.elapsed().as_secs_f64() * 1e3);
            }
            let verify_ms = median_ms(v_samples);
            println!(
                "| Lifted WPRG 256-tx SIMD (equiv 35 CU/tx) | {backend_label} | {threads} | {} | 256 | {equiv_sbpf_cu} | {:.2} | {:.2} | {:.2} | {} |",
                profile_name(prof),
                prove_ms,
                khz,
                verify_ms,
                batch_proof.proof_byte_len()
            );
        }
    }
}
