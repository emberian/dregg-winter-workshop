// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Benchmark for Zero-Committee Single-Server Non-Interactive Multi-Layer Matrix-FHE Transformer Blocks
//! (`crates/dark-pouw/src/single_server_fhe.rs`).
//!
//! Measures exact multi-core CPU wall-clock latency, wire sizes, multiplicative depth / RNS limbs consumed,
//! empirical & worst-case noise headroom bits, and numerical accuracy (`max_abs_err`, `rel_l2_err`,
//! `cosine_similarity`) across the production profiles (`SingleServerProfile::is_production_secure`):
//!   1. `3`-layer Gated-FFN / Bilinear-SwiGLU stack (`standard128_3layer_ffn`: `n = 1024, N = 18,432`,
//!      `9,216` packed tokens = `18 x 512`, `d_model = 64, d_ff = 128`, `10 + 1 = 11` 30-bit primes).
//!   2. `2`-layer Full MOAI Causal-Attention + Gated-FFN Transformer stack (`standard128_2layer_attn_ffn`:
//!      `n = 2048, N = 36,864`, `18 + 3 = 21` primes, `d_model = 32, d_head = 16, d_ff = 64, window = 4`).
//!   3. `3`-layer `IND-CPA^D` noise-flooded Gated-FFN stack (`standard128_3layer_flooded60`:
//!      `n = 2048, N = 36,864`, `60`-bit double-limb scale over `18 + 3 = 21` 30-bit primes,
//!      `d_model = 64, d_ff = 128`, `stat_sec_bits = 32`). The joint-vector flooding width exceeds the
//!      60-bit scale, so this suite's accuracy columns measure the flood, not the circuit.
//!
//! Usage:
//!   `cargo run --release --example single_server_fhe_bench [-- --d-model 64 --d-ff 128 --json out.json]`

use dark_pouw::c127_bootstrap::IndCpaDBoundary;
use dark_pouw::c127_ctct_lora::DEG_W;
use dark_pouw::par::num_threads;
use dark_pouw::single_server_fhe::{
    run_single_server_multilayer, CausalAttnWeights, GatedFfnWeights, ProfilePolicy, SingleServerProfile,
    SingleServerReport, TransformerLayerWeights,
};
use dark_pouw::xof::SeedSource;

fn arg(args: &[String], name: &str, default: usize) -> usize {
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1))
        .and_then(|s| s.parse().ok())
        .unwrap_or(default)
}

fn make_inputs(d_model: usize, seq_cap: usize, pad_lead: usize, seed: u64) -> Vec<f64> {
    let sc = DEG_W * seq_cap;
    let mut out = vec![0.0f64; d_model * sc];
    let mut st = seed;
    for c in 0..d_model {
        for seq in 0..DEG_W {
            for t in pad_lead..seq_cap {
                st = st.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
                let v = (((st >> 33) as i64 % 1001) - 500) as f64 / 1000.0;
                out[c * sc + seq * seq_cap + t] = v * 0.5;
            }
        }
    }
    out
}

fn print_report(tag: &str, r: &SingleServerReport) {
    println!("=== {tag} ===");
    println!(
        "  ring_n = {} (N_RLWE = {}, packed_tokens = {}, active_tokens = {}), production_secure = {}",
        r.ring_n,
        r.rlwe_dim,
        r.packed_tokens,
        r.active_tokens,
        r.profile.is_production_secure()
    );
    println!(
        "  dims: d_model = {}, d_ff = {}, layers = {}, causal_attn = {}",
        r.d_model, r.d_ff, r.num_layers, r.has_causal_attn
    );
    println!(
        "  levels: {} -> {} (consumed {} of {} 30-bit data primes; {} special primes)",
        r.initial_level,
        r.final_level,
        r.total_limbs_consumed,
        r.profile.l_data(),
        r.profile.l_special()
    );
    println!(
        "  latency ({} CPU threads): keygen = {:.1} ms | encrypt = {:.1} ms | SERVER TOTAL = {:.1} ms ({:.3} ms/tok) | decrypt = {:.1} ms",
        num_threads(),
        r.keygen_ms,
        r.encrypt_ms,
        r.server_total_ms,
        r.ms_per_active_token,
        r.decrypt_ms
    );
    for l in &r.layers {
        println!(
            "    layer {}: lvl {} -> {} (-{} limbs) | {:.1} ms | scale {:.3e} | log2(err_bound) {:.1}b | worst-case headroom {:.1}b | ct {:.2} MiB",
            l.layer_idx,
            l.level_in,
            l.level_out,
            l.limbs_consumed,
            l.wall_ms,
            l.scale_out,
            l.log2_err_bound,
            l.worst_case_headroom_bits,
            l.ct_wire_bytes as f64 / (1024.0 * 1024.0)
        );
    }
    println!(
        "  wire: upload(ct_in) = {:.2} MiB | eval_keys = {:.2} MiB | download(ct_out) = {:.2} MiB",
        r.client_upload_bytes as f64 / (1024.0 * 1024.0),
        r.eval_keys_bytes as f64 / (1024.0 * 1024.0),
        r.server_download_bytes as f64 / (1024.0 * 1024.0)
    );
    println!(
        "  noise margin: empirical_err = {:.2}b, empirical_headroom = {:.2}b, deterministic_worst_case_headroom = {:.2}b",
        r.empirical_noise_bits, r.empirical_headroom_bits, r.worst_case_headroom_bits
    );
    println!(
        "  accuracy vs quantized plaintext: max_abs_err = {:.3e} | mean_abs_err = {:.3e} | rel_l2_err = {:.3e} | cosine_sim = {:.9}\n",
        r.accuracy.max_abs_err,
        r.accuracy.mean_abs_err,
        r.accuracy.rel_l2_err,
        r.accuracy.cosine_similarity
    );
}

fn report_to_json(tag: &str, r: &SingleServerReport) -> String {
    let layers_json: Vec<String> = r
        .layers
        .iter()
        .map(|l| {
            format!(
                "{{\"layer\":{},\"level_in\":{},\"level_out\":{},\"limbs_consumed\":{},\"wall_ms\":{:.3},\"log2_err_bound\":{:.2},\"worst_case_headroom_bits\":{:.2},\"ct_wire_bytes\":{}}}",
                l.layer_idx, l.level_in, l.level_out, l.limbs_consumed, l.wall_ms, l.log2_err_bound, l.worst_case_headroom_bits, l.ct_wire_bytes
            )
        })
        .collect();
    format!(
        "{{\"benchmark\":\"{tag}\",\"ring_n\":{},\"rlwe_dim\":{},\"packed_tokens\":{},\"active_tokens\":{},\"d_model\":{},\"d_ff\":{},\"num_layers\":{},\"has_causal_attn\":{},\"initial_level\":{},\"final_level\":{},\"limbs_consumed\":{},\"keygen_ms\":{:.3},\"encrypt_ms\":{:.3},\"server_total_ms\":{:.3},\"ms_per_active_token\":{:.5},\"decrypt_ms\":{:.3},\"client_upload_bytes\":{},\"eval_keys_bytes\":{},\"server_download_bytes\":{},\"empirical_noise_bits\":{:.2},\"empirical_headroom_bits\":{:.2},\"worst_case_headroom_bits\":{:.2},\"max_abs_err\":{:.6e},\"mean_abs_err\":{:.6e},\"rel_l2_err\":{:.6e},\"cosine_similarity\":{:.10},\"per_layer\":[{}]}}",
        r.ring_n,
        r.rlwe_dim,
        r.packed_tokens,
        r.active_tokens,
        r.d_model,
        r.d_ff,
        r.num_layers,
        r.has_causal_attn,
        r.initial_level,
        r.final_level,
        r.total_limbs_consumed,
        r.keygen_ms,
        r.encrypt_ms,
        r.server_total_ms,
        r.ms_per_active_token,
        r.decrypt_ms,
        r.client_upload_bytes,
        r.eval_keys_bytes,
        r.server_download_bytes,
        r.empirical_noise_bits,
        r.empirical_headroom_bits,
        r.worst_case_headroom_bits,
        r.accuracy.max_abs_err,
        r.accuracy.mean_abs_err,
        r.accuracy.rel_l2_err,
        r.accuracy.cosine_similarity,
        layers_json.join(",")
    )
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let d_model = arg(&args, "--d-model", 64);
    let d_ff = arg(&args, "--d-ff", 128);
    let d_attn = arg(&args, "--d-attn", 32);
    let d_head = arg(&args, "--d-head", 16);
    let json_path = args.iter().position(|a| a == "--json").and_then(|i| args.get(i + 1)).cloned();
    let seeds = SeedSource::OsEntropy;

    // Suite 1: 3-Layer Gated-FFN / Bilinear-SwiGLU Stack (`Fast30`, 9,216 tokens)
    // Residual-normalized Xavier/PTQ weights (`||W||_1 / w_quant <= 1`) prevent Cleartext/FHE variance explosion across depth.
    let prof_fast = SingleServerProfile::standard128_3layer_ffn();
    let seq_cap = prof_fast.ring_n() / 2; // 512 tokens x 18 sequences = 9,216 tokens
    let max_i8_ffn = ((96 / d_model.max(1)).clamp(1, 16)) as i8;
    let layers_3ffn: Vec<TransformerLayerWeights> = (0..3)
        .map(|l| TransformerLayerWeights {
            attn: None,
            ffn: GatedFfnWeights::deterministic(d_model, d_ff, 96.0, max_i8_ffn, true, format!("bench-3ffn-l{l}").as_bytes()),
        })
        .collect();
    let x_3ffn = make_inputs(d_model, seq_cap, 0, 0x1024_0004);
    let rep_3ffn = run_single_server_multilayer(
        prof_fast,
        ProfilePolicy::ProductionOnly,
        &layers_3ffn,
        &x_3ffn,
        seq_cap,
        IndCpaDBoundary::OneShotEphemeral,
        &seeds,
    )
    .expect("Suite 1: 3-layer Gated-FFN failed");
    print_report("1. 3-Layer Gated-FFN / Bilinear-SwiGLU (Fast30 n=1024 10+1, OneShotEphemeral, 0-Committee, 0-RTT)", &rep_3ffn);

    // Suite 2: 2-Layer Full MOAI Causal-Attention + Gated-FFN Transformer Stack
    let prof_attn = SingleServerProfile::standard128_2layer_attn_ffn();
    let win = 4usize;
    let max_i8_attn = ((32 / d_attn.max(1)).clamp(1, 8)) as i8;
    let max_i8_attn_ffn = ((96 / d_attn.max(1)).clamp(1, 12)) as i8;
    let layers_2attn: Vec<TransformerLayerWeights> = (0..2)
        .map(|l| TransformerLayerWeights {
            attn: Some(CausalAttnWeights::deterministic(
                d_attn,
                d_head,
                win,
                32.0,
                max_i8_attn,
                format!("bench-2attn-l{l}").as_bytes(),
            )),
            ffn: GatedFfnWeights::deterministic(
                d_attn,
                2 * d_attn,
                96.0,
                max_i8_attn_ffn,
                true,
                format!("bench-2attn-ffn-l{l}").as_bytes(),
            ),
        })
        .collect();
    let seq_cap_attn = prof_attn.ring_n() / 2; // 1,024 tokens x 18 sequences
    let x_2attn = make_inputs(d_attn, seq_cap_attn, win - 1, 0x1024_0002);
    let rep_2attn = run_single_server_multilayer(
        prof_attn,
        ProfilePolicy::ProductionOnly,
        &layers_2attn,
        &x_2attn,
        seq_cap_attn,
        IndCpaDBoundary::OneShotEphemeral,
        &seeds,
    )
    .expect("Suite 2: 2-layer Causal-Attn + Gated-FFN failed");
    print_report("2. 2-Layer Full Causal-Attention + Gated-FFN (MOAI Rotation-Free Dots, Fast30 n=2048 18+3)", &rep_2attn);

    // Suite 3: 3-Layer 60-bit Double-Limb `IND-CPA^D` Noise-Flooded Stack (`stat_sec_bits = 32`)
    let prof_flood60 = SingleServerProfile::standard128_3layer_flooded60();
    let seq_cap_flood = prof_flood60.ring_n() / 2;
    let x_flood = make_inputs(d_model, seq_cap_flood, 0, 0x2048_0003);
    let layers_flood: Vec<TransformerLayerWeights> = (0..3)
        .map(|l| TransformerLayerWeights {
            attn: None,
            ffn: GatedFfnWeights::deterministic(d_model, d_ff, 96.0, max_i8_ffn, true, format!("bench-flood60-l{l}").as_bytes()),
        })
        .collect();
    let rep_flood = run_single_server_multilayer(
        prof_flood60,
        ProfilePolicy::ProductionOnly,
        &layers_flood,
        &x_flood,
        seq_cap_flood,
        IndCpaDBoundary::NoiseFlooding { stat_sec_bits: 32 },
        &seeds,
    )
    .expect("Suite 3: 3-layer Flooded60 failed");
    print_report("3. 3-Layer 60-Bit Double-Limb + 32-Bit Li-Micciancio IND-CPA^D Flooding (Flooded60 n=2048 18+3)", &rep_flood);

    if let Some(p) = json_path {
        let doc = format!(
            "{{\n  \"cpu_threads\": {},\n  \"runs\": [\n    {},\n    {},\n    {}\n  ]\n}}\n",
            num_threads(),
            report_to_json("3layer_gated_ffn_fast30", &rep_3ffn),
            report_to_json("2layer_causal_attn_ffn_fast30", &rep_2attn),
            report_to_json("3layer_gated_ffn_flooded60", &rep_flood),
        );
        std::fs::write(&p, doc).expect("write benchmark json");
        println!("wrote benchmark JSON to {p}");
    }
}
