// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Benchmark for Deliverable 2: Per-Request `OneShotEphemeral` `C127` Gap-Rich 1-Limb Ingress Uplift
//! + 1-Scalar Bottleneck `RMSNorm` Refresh (`[GDN, GDN, GDN] -> Client Softmax` 4-layer reset cadence).
//!
//! Usage:
//!   `cargo run --release --example partial_uplift_c127_bench [-- --json validation/results/partial_uplift_c127_bench.json]`

use dark_pouw::par::num_threads;
use dark_pouw::partial_uplift::{
    bench_0rtt_1scalar_rmsnorm, deterministic_wrap_bound, run_uplift_gdn_rmsnorm_block, wrap_clip_log2_bound,
    RosettaSegmentedLut, UpliftCadenceReport, WrapStripSpec, INGRESS_MIN_H,
};
use dark_pouw::single_server_fhe::{GatedFfnWeights, ProfilePolicy, SingleServerProfile};
use dark_pouw::xof::SeedSource;
use serde::Serialize;
use std::time::Instant;

#[derive(Serialize)]
struct UpliftBenchRow {
    suite: String,
    production_secure: bool,
    ring_n: usize,
    rlwe_dim: usize,
    l_data: usize,
    l_special: usize,
    h_hamming: usize,
    d_model: usize,
    d_ff: usize,
    gdn_layers_per_block: usize,
    ingress_1limb_bytes: usize,
    full_chain_upload_bytes: usize,
    upload_compression_ratio: f64,
    egress_1limb_bytes: usize,
    rmsnorm_1scalar_assist_bytes: usize,
    rmsnorm_vs_vector_reduction: usize,
    max_empirical_wrap_i: i64,
    deterministic_wrap_bound: usize,
    uplift_ms: f64,
    gdn_and_rmsnorm_ms: f64,
    egress_decrypt_ms: f64,
    uplift_max_abs_err: f64,
    uplift_cosine_sim: f64,
    block_max_abs_err: f64,
    block_cosine_sim: f64,
    wan_hops_64l_unfused: usize,
    wan_hops_64l_cadence4: usize,
}

#[derive(Serialize)]
struct WireSizingRow {
    ring_n: usize,
    rlwe_dim: usize,
    l_data: usize,
    one_limb_per_channel_bytes: usize,
    full_chain_per_channel_bytes: usize,
    upload_compression_ratio: f64,
    d64_one_limb_kib: f64,
    d64_full_chain_mib: f64,
}

#[derive(Serialize)]
struct RmsNorm0RttRow {
    mode: String,
    ring_n: usize,
    d_model: usize,
    wall_ms: f64,
    max_abs_err: f64,
    cosine_similarity: f64,
    scalar_vs_vector_reduction_at_5120: usize,
}

#[derive(Serialize)]
struct RosettaLutRow {
    x_min: f64,
    x_max: f64,
    n_seg: usize,
    n_br: usize,
    max_rel_err: f64,
    eval_ns_per_scalar: f64,
}

#[derive(Serialize)]
struct PartialUpliftBenchReport {
    benchmark: String,
    threads: usize,
    uplift_cadence_suites: Vec<UpliftBenchRow>,
    wire_sizing_comparison: Vec<WireSizingRow>,
    rmsnorm_0rtt_server: RmsNorm0RttRow,
    rosetta_segmented_lut: RosettaLutRow,
}

fn make_int6_values(channels: usize, seed: u64) -> Vec<f64> {
    let mut st = seed;
    (0..channels * 9)
        .map(|_| {
            st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let q = (((st >> 33) as i64 % 49) - 24) as f64;
            q / 32.0
        })
        .collect()
}

fn row_from_report(
    suite: &str,
    profile: SingleServerProfile,
    rep: UpliftCadenceReport,
) -> UpliftBenchRow {
    UpliftBenchRow {
        suite: suite.to_string(),
        production_secure: profile.is_production_secure(),
        ring_n: rep.ring_n,
        rlwe_dim: rep.rlwe_dim,
        l_data: profile.l_data(),
        l_special: profile.l_special(),
        h_hamming: rep.h_hamming,
        d_model: rep.d_model,
        d_ff: rep.d_ff,
        gdn_layers_per_block: rep.gdn_layers_per_block,
        ingress_1limb_bytes: rep.ingress_1limb_bytes,
        full_chain_upload_bytes: rep.full_chain_upload_bytes,
        upload_compression_ratio: rep.upload_compression_ratio,
        egress_1limb_bytes: rep.egress_1limb_bytes,
        rmsnorm_1scalar_assist_bytes: rep.rmsnorm_1scalar_assist_bytes,
        rmsnorm_vs_vector_reduction: rep.rmsnorm_vs_vector_reduction,
        max_empirical_wrap_i: rep.max_empirical_wrap_i,
        deterministic_wrap_bound: rep.deterministic_wrap_bound,
        uplift_ms: rep.uplift_ms,
        gdn_and_rmsnorm_ms: rep.gdn_and_rmsnorm_ms,
        egress_decrypt_ms: rep.egress_decrypt_ms,
        uplift_max_abs_err: rep.uplift_accuracy.max_abs_err,
        uplift_cosine_sim: rep.uplift_accuracy.cosine_similarity,
        block_max_abs_err: rep.block_output_accuracy.max_abs_err,
        block_cosine_sim: rep.block_output_accuracy.cosine_similarity,
        wan_hops_64l_unfused: rep.wan_hops_64l_unfused,
        wan_hops_64l_cadence4: rep.wan_hops_64l_cadence4,
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let json_path = args.iter().position(|a| a == "--json").and_then(|i| args.get(i + 1)).cloned();
    let seeds = SeedSource::OsEntropy;
    let mut uplift_cadence_suites = Vec::new();

    // Suite 1: Certified Production `n = 2048` (`18+3` 30-bit primes, `N_RLWE = 36,864`, `139.8`-bit PQ!),
    // `h = 32` sparse subring secret (`18x` upload compression!), `1-Limb Uplift -> [GDN, GDN, GDN] + 2 RMSNorms -> 1-Limb Egress`.
    let prof_prod = SingleServerProfile::Fast30 { ring_n: 2048, l_data: 18, l_special: 3 };
    assert!(prof_prod.is_production_secure());
    let (d_model, d_ff) = (8usize, 16usize);
    let gdn_layers: Vec<GatedFfnWeights> = (0..3)
        .map(|l| GatedFfnWeights::deterministic(d_model, d_ff, 96.0, 8, true, format!("prod2048-gdn-{l}").as_bytes()))
        .collect();
    let gammas = vec![vec![1.0; d_model], vec![0.95; d_model]];
    let x_vals = make_int6_values(d_model, 0x2048_1001);
    // `P_6` (`K = 5`) keeps the 3-GDN cadence on the 18-limb chain and clips the `|I| > 5` tail.
    let spec_h32 = WrapStripSpec::for_sparse_h32_p6_clipping();
    // `h = 32` is below the ingress floor (`INGRESS_MIN_H = 264`; 29.1 quantum bits by the dual hybrid on the
    // `n = 2048`-dimensional `s_0`): a measurement of the cadence only, not a production session.
    let rep_prod = run_uplift_gdn_rmsnorm_block(
        prof_prod,
        ProfilePolicy::AllowNonProductionForTestsAndBenchmarks,
        32,
        &spec_h32,
        &gdn_layers,
        &gammas,
        &x_vals,
        1e-4,
        &seeds,
    )
    .expect("production n=2048 uplift + 3 GDN + 2 RMSNorm block");
    println!(
        "[Prod n=2048 18+3 Fast30 h=32] upload {:.1} KiB vs {:.1} KiB ({:.1}x) | max|I|={} (det<={}) | uplift {:.1} ms (cos {:.6}) | 3-GDN+2-RMSNorm {:.1} ms (cos {:.6}) | decrypt {:.1} ms",
        rep_prod.ingress_1limb_bytes as f64 / 1024.0,
        rep_prod.full_chain_upload_bytes as f64 / 1024.0,
        rep_prod.upload_compression_ratio,
        rep_prod.max_empirical_wrap_i,
        deterministic_wrap_bound(32),
        rep_prod.uplift_ms,
        rep_prod.uplift_accuracy.cosine_similarity,
        rep_prod.gdn_and_rmsnorm_ms,
        rep_prod.block_output_accuracy.cosine_similarity,
        rep_prod.egress_decrypt_ms
    );
    uplift_cadence_suites.push(row_from_report("prod_n2048_18p3_h32_3gdn_2rmsnorm", prof_prod, rep_prod));

    // Suite 1b: the tail-free default `P_12` (`K = 12`, `9` limbs) on the same production chain. The limb budget
    // admits `[GDN, RMSNorm, GDN]` (`18 -> 17 -> 8 -> 3 -> 1`).
    let spec_p12 = WrapStripSpec::for_sparse_h32();
    let rep_p12 = run_uplift_gdn_rmsnorm_block(
        prof_prod,
        ProfilePolicy::AllowNonProductionForTestsAndBenchmarks,
        32,
        &spec_p12,
        &gdn_layers[..2],
        &gammas[..1],
        &x_vals,
        1e-4,
        &seeds,
    )
    .expect("production n=2048 tail-free P_12 uplift + 2 GDN + 1 RMSNorm block");
    println!(
        "[Prod n=2048 18+3 Fast30 h=32 P_12] max|I|={} (K=12, clip bound 2^{:.1}) | uplift {:.1} ms (cos {:.6}) | 2-GDN+1-RMSNorm {:.1} ms (cos {:.6})",
        rep_p12.max_empirical_wrap_i,
        wrap_clip_log2_bound(32, spec_p12.max_wrap(), d_model * 18 * 2048),
        rep_p12.uplift_ms,
        rep_p12.uplift_accuracy.cosine_similarity,
        rep_p12.gdn_and_rmsnorm_ms,
        rep_p12.block_output_accuracy.cosine_similarity
    );
    uplift_cadence_suites.push(row_from_report("prod_n2048_18p3_h32_p12_2gdn_1rmsnorm", prof_prod, rep_p12));

    // Suite 1c: the production ingress floor (`h = INGRESS_MIN_H = 264`, 128.2 quantum bits), `K = 40` strip
    // (`P_12 + 6`, `11` limbs) and `[GDN, RMSNorm, GDN]` (`18 -> 17 -> 6 -> 1`).
    let spec_floor = WrapStripSpec::for_ingress_floor_h264();
    let rep_floor = run_uplift_gdn_rmsnorm_block(
        prof_prod,
        ProfilePolicy::ProductionOnly,
        INGRESS_MIN_H,
        &spec_floor,
        &gdn_layers[..2],
        &gammas[..1],
        &x_vals,
        1e-4,
        &seeds,
    )
    .expect("production n=2048 h=264 floor uplift + 2 GDN + 1 RMSNorm block");
    println!(
        "[Prod n=2048 18+3 Fast30 h=264 floor K=40] max|I|={} (clip bound 2^{:.1}) | uplift {:.1} ms (cos {:.6}) | 2-GDN+1-RMSNorm {:.1} ms (cos {:.6})",
        rep_floor.max_empirical_wrap_i,
        wrap_clip_log2_bound(INGRESS_MIN_H, spec_floor.max_wrap(), d_model * 18 * 2048),
        rep_floor.uplift_ms,
        rep_floor.uplift_accuracy.cosine_similarity,
        rep_floor.gdn_and_rmsnorm_ms,
        rep_floor.block_output_accuracy.cosine_similarity
    );
    uplift_cadence_suites.push(row_from_report("prod_n2048_18p3_h264_floor_2gdn_1rmsnorm", prof_prod, rep_floor));

    // Suite 2: Compact `n = 256` (`~17.3 KiB` per-channel 1-limb ingress!) with `h = 32` sparse secret.
    let prof_256 = SingleServerProfile::SmokeTestOnly { ring_n: 256, l_data: 18, l_special: 3, limbs_per_rescale: 1 };
    let rep_256 = run_uplift_gdn_rmsnorm_block(
        prof_256,
        ProfilePolicy::AllowNonProductionForTestsAndBenchmarks,
        32,
        &spec_h32,
        &gdn_layers,
        &gammas,
        &x_vals,
        1e-4,
        &seeds,
    )
    .expect("n=256 uplift + 3 GDN + 2 RMSNorm block");
    println!(
        "[Compact n=256 18+3 h=32] upload {:.1} KiB vs {:.1} KiB ({:.1}x) | uplift {:.1} ms (cos {:.6}) | 3-GDN+2-RMSNorm {:.1} ms (cos {:.6})",
        rep_256.ingress_1limb_bytes as f64 / 1024.0,
        rep_256.full_chain_upload_bytes as f64 / 1024.0,
        rep_256.upload_compression_ratio,
        rep_256.uplift_ms,
        rep_256.uplift_accuracy.cosine_similarity,
        rep_256.gdn_and_rmsnorm_ms,
        rep_256.block_output_accuracy.cosine_similarity
    );
    uplift_cadence_suites.push(row_from_report("compact_n256_18p3_h32_3gdn_2rmsnorm", prof_256, rep_256));

    // Wire sizing comparison across ring sizes.
    let wire_sizing_comparison: Vec<WireSizingRow> = [(256usize, 10usize), (512, 10), (1024, 10), (2048, 18)]
        .into_iter()
        .map(|(rn, ld)| {
            let rl = 18 * rn;
            let one_ch = 32 + (rl * 30).div_ceil(8);
            let full_ch = 32 + (rl * 30 * ld).div_ceil(8);
            let d64_1 = (32 + (64 * rl * 30).div_ceil(8)) as f64 / 1024.0;
            let d64_f = (32 + (64 * rl * 30 * ld).div_ceil(8)) as f64 / (1024.0 * 1024.0);
            WireSizingRow {
                ring_n: rn,
                rlwe_dim: rl,
                l_data: ld,
                one_limb_per_channel_bytes: one_ch,
                full_chain_per_channel_bytes: full_ch,
                upload_compression_ratio: full_ch as f64 / one_ch as f64,
                d64_one_limb_kib: d64_1,
                d64_full_chain_mib: d64_f,
            }
        })
        .collect();

    // ROSETTA Adaptive Segmented LUT (`1 / sqrt(x)` over 100x range `[0.04, 4.0]`).
    let lut = RosettaSegmentedLut::build_inv_sqrt(0.04, 4.0, 4, 32);
    let mut max_rel = 0.0f64;
    let t_lut = Instant::now();
    let n_evals = 100_000usize;
    let mut acc = 0.0;
    for k in 0..n_evals {
        let x = 0.04 * (100.0f64).powf(((k % 401) as f64) / 400.0);
        let y = lut.eval(x);
        acc += y;
        if k <= 400 {
            let want = 1.0 / x.sqrt();
            max_rel = max_rel.max((y - want).abs() / want);
        }
    }
    std::hint::black_box(acc);
    let eval_ns_per_scalar = t_lut.elapsed().as_secs_f64() * 1e9 / (n_evals as f64);
    println!("[ROSETTA Segmented LUT] 4x32 inv_sqrt on [0.04, 4.0]: max_rel={max_rel:.3e}, {eval_ns_per_scalar:.1} ns/scalar");

    let rmsnorm_0rtt_server = {
        let (acc_0rtt, wall_ms) = bench_0rtt_1scalar_rmsnorm(256, 16, &seeds);
        println!(
            "[0-RTT 1-Scalar Poly RMSNorm n=256 d=16] {:.1} ms | max_err={:.3e} | cos={:.6}",
            wall_ms, acc_0rtt.max_abs_err, acc_0rtt.cosine_similarity
        );
        RmsNorm0RttRow {
            mode: "server_0rtt_1scalar_cheb3_newton2".into(),
            ring_n: 256,
            d_model: 16,
            wall_ms,
            max_abs_err: acc_0rtt.max_abs_err,
            cosine_similarity: acc_0rtt.cosine_similarity,
            scalar_vs_vector_reduction_at_5120: 5120,
        }
    };

    let report = PartialUpliftBenchReport {
        benchmark: "partial_uplift_c127_bench".into(),
        threads: num_threads(),
        uplift_cadence_suites,
        wire_sizing_comparison,
        rmsnorm_0rtt_server,
        rosetta_segmented_lut: RosettaLutRow {
            x_min: 0.04,
            x_max: 4.0,
            n_seg: 4,
            n_br: 32,
            max_rel_err: max_rel,
            eval_ns_per_scalar,
        },
    };
    let json = serde_json::to_string_pretty(&report).expect("serialize");
    if let Some(path) = json_path {
        std::fs::write(&path, format!("{json}\n")).expect("write json");
        println!("Wrote {path}");
    }
}
