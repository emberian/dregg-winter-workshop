// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Decentralized Private Finetune benchmark on real `Ternary-Bonsai-2.5-27B` Layer-0 shapes
//! (`mlp.gate_proj`: `5120 -> 17408`, `mlp.down_proj`: `17408 -> 5120`, rank `r = 32`).
//!
//! Composes:
//!   1. **Open-Base Dark-PoUW (~99.5% of FLOPs):** `Compact-MLWE` + `VulkanMiner` (`Standard128` Q5
//!      and `Everyday80` Q4/Q5) + `LPN` base path, with winning-tile verification and pre-decrypt
//!      settlement before custodian decryption.
//!   2. **Private LoRA Finetune (~0.5% of FLOPs, 100% encrypted creator weights `(A, B)`):**
//!      - Mode A1: Deployed 54-bit `C127` GPU Matrix-FHE (`Standard128`, `n = 512`, `QP = 162b`)
//!      - Mode A2: Native 30-bit `uint32` `C127` GPU Matrix-FHE (`Standard128`, `n = 512`, `QP = 120b`)
//!      - Mode A3: Native 30-bit `uint32` `C127` GPU Matrix-FHE (`Everyday80`, `n = 256`, `QP = 120b`)
//!      - Mode B:  Cached-Share 3-Custodian RSS/Beaver LoRA (two-plane extension MACs and cached adapter shares)
//!   3. **Exact Combined Output & Rejection Suite:** Verifies `Y = X W_base + scale * (X A B)`
//!      entry-by-entry (`0` mismatches) and asserts rejection of tampered base, LPN, RSS LoRA, and FHE LoRA.
//!
//! Usage:
//!   `dark_bonsai_private_finetune [--model-dir DIR] [--spv-dir DIR] [--t-tok 4] [--rank 32] [--no-gpu | --require-gpu] [--json PATH]`
//!
//! The FHE LoRA tensors run on Vulkan `GpuFhe`. By default a device that fails to initialise is reported on
//! stderr and the tensors run on the CPU; `--require-gpu` makes that failure an error and `--no-gpu` selects
//! the CPU outright. The tensors are verified before relinearisation on every path. Seeds are OS entropy, so
//! every key counts its samples in a durable row ledger (`$XDG_STATE_HOME/hfhss/rows`).

use dark_pouw::bonsai_ternary_pouw::{BonsaiPacked, IntWeight};
use dark_pouw::private_finetune::{
    combine_base_and_lora_shares, combine_base_shares_and_fhe_lora, exact_hybrid_reference,
    fp61_to_i64, plan_base_round, run_base_dark_pouw, run_base_lpn, run_fhe30_lora,
    run_fhe54_lora_gpu, share_x_rns, CachedRssLora, FlexBaseKey, FlexCrt, LoraBackend, SecurityProfile, TensorFault,
};
use dark_pouw::vulkan_miner::{Ptq1Weight, VulkanMiner};
use dark_pouw::xof::SeedSource;
use dark_nonlin::field61::fp61_add;
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::Arc;

const LAYER: &str = "language_model.model.layers.0.";

fn arg<'a>(args: &'a [String], key: &str) -> Option<&'a str> {
    args.iter().position(|a| a == key).and_then(|i| args.get(i + 1)).map(|s| s.as_str())
}

fn parse_arg<T: std::str::FromStr>(args: &[String], key: &str, default: T) -> T {
    arg(args, key).and_then(|v| v.parse().ok()).unwrap_or(default)
}

fn le_words<T>(raw: &[u8], w: usize, f: impl Fn(&[u8]) -> T) -> Vec<T> {
    raw.chunks_exact(w).map(f).collect()
}

fn load_layer0_weight(model_dir: Option<&Path>, proj_key: &str, k: usize, n: usize, lq: u32) -> (String, IntWeight, bool) {
    if let Some(dir) = model_dir {
        let sf_path = dir.join("layer0_real.safetensors");
        if sf_path.exists() {
            if let Ok(sh) = SafetensorsShard::open(&sf_path) {
                if let (Ok(wr), Ok(sr), Ok(br)) = (
                    sh.read_raw(&format!("{LAYER}{proj_key}.weight")),
                    sh.read_raw(&format!("{LAYER}{proj_key}.scales")),
                    sh.read_raw(&format!("{LAYER}{proj_key}.biases")),
                ) {
                    let words = le_words(&wr, 4, |c| u32::from_le_bytes(c.try_into().unwrap()));
                    let scales = le_words(&sr, 2, |c| u16::from_le_bytes(c.try_into().unwrap()));
                    let biases = le_words(&br, 2, |c| u16::from_le_bytes(c.try_into().unwrap()));
                    if let Ok((codes, s)) = (BonsaiPacked { rows: n, cols: k, words: &words, scales: &scales, biases: &biases }).ternary() {
                        return (
                            format!("{LAYER}{proj_key}"),
                            IntWeight::from_ternary(proj_key, &codes, &s, n, k, lq),
                            true,
                        );
                    }
                }
            }
        }
    }
    let mut st = 0xB05A_127B_u64 ^ (k as u64).wrapping_mul(31) ^ (n as u64).wrapping_mul(17) ^ lq as u64;
    let mut nxt = || {
        st ^= st << 13;
        st ^= st >> 7;
        st ^= st << 17;
        st
    };
    let codes: Vec<i8> = (0..n * k).map(|_| (nxt() % 3) as i8 - 1).collect();
    let scales: Vec<f32> = (0..n * (k / 128)).map(|_| 0.4 + (nxt() % 100) as f32 / 150.0).collect();
    (format!("synthetic:{proj_key}"), IntWeight::from_ternary(proj_key, &codes, &scales, n, k, lq), false)
}

fn rand_i8(len: usize, seed: u64) -> Vec<i8> {
    let mut s = seed;
    (0..len)
        .map(|_| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            ((s % 255) as i16 - 127) as i8
        })
        .collect()
}

fn try_open_vulkan_miner(spv_dir: Option<&Path>) -> Option<VulkanMiner> {
    let dir = spv_dir?;
    let mut loaded: Vec<(usize, Vec<u8>)> = Vec::new();
    for tm in [16usize, 32, 64, 128] {
        let p = dir.join(format!("dpw_mine_tm{tm}_dot4.spv"));
        if let Ok(bytes) = std::fs::read(&p) {
            loaded.push((tm, bytes));
        }
    }
    if loaded.iter().any(|(tm, _)| *tm == 128) {
        let refs: Vec<(usize, &[u8])> = loaded.iter().map(|(tm, b)| (*tm, b.as_slice())).collect();
        if let Ok(m) = VulkanMiner::new_with_variants(&refs, true) {
            return Some(m);
        }
    }
    let single = dir.join("dpw_mine_dot4.spv");
    if let Ok(bytes) = std::fs::read(&single) {
        if let Ok(m) = VulkanMiner::new(&bytes, true) {
            return Some(m);
        }
    }
    None
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let t_tok: usize = parse_arg(&args, "--t-tok", 4);
    let rank: usize = parse_arg(&args, "--rank", 32);
    let lora_scale: i64 = parse_arg(&args, "--scale", 1);
    let use_gpu = !args.iter().any(|a| a == "--no-gpu");
    let require_gpu = args.iter().any(|a| a == "--require-gpu");
    if require_gpu && !use_gpu {
        return Err("--no-gpu and --require-gpu exclude each other".into());
    }
    let lora_backend = if !use_gpu {
        LoraBackend::Cpu
    } else if require_gpu {
        LoraBackend::Gpu
    } else {
        LoraBackend::GpuOrCpu
    };
    let json_path = arg(&args, "--json").map(PathBuf::from);
    let model_dir: Option<PathBuf> = arg(&args, "--model-dir")
        .map(PathBuf::from)
        .or_else(|| std::env::var("BONSAI27B_DIR").ok().map(PathBuf::from))
        .or_else(|| {
            let home = std::env::var("HOME").ok()?;
            let cand = PathBuf::from(home).join("models/Ternary-Bonsai-2.5-27B");
            cand.exists().then_some(cand)
        });
    let spv_dir: Option<PathBuf> = arg(&args, "--spv-dir").map(PathBuf::from);
    let mut vk_miner = if use_gpu { try_open_vulkan_miner(spv_dir.as_deref()) } else { None };
    let gpu_device = vk_miner
        .as_ref()
        .map(|m| format!("{} (Vulkan {}.{}.{})", m.device_name(), m.api_version().0, m.api_version().1, m.api_version().2))
        .unwrap_or_else(|| "cpu_only".to_string());

    println!(
        "=== Hybrid Open-Base Dark-PoUW + Encrypted Private-LoRA Finetune ===\n  device: {gpu_device}, T={t_tok}, rank={rank}, scale={lora_scale}, threads={}",
        dark_pouw::par::num_threads()
    );

    let seeds = SeedSource::OsEntropy;
    let shapes = [
        ("layer0_ffn_gate", "mlp.gate_proj", 5120usize, 17408usize),
        ("layer0_ffn_down", "mlp.down_proj", 17408usize, 5120usize),
    ];

    let mut shape_jsons = Vec::new();
    let mut all_rejects_passed = true;

    for (label, proj_key, k, n_out) in shapes {
        println!("\n--- Projection: {label} ({k} x {n_out}, rank r={rank}) ---");
        let base_flops = 2.0 * (t_tok as f64) * (k as f64) * (n_out as f64);
        let lora_flops = 2.0 * (t_tok as f64) * ((k * rank + rank * n_out) as f64);
        let base_frac_pct = 100.0 * base_flops / (base_flops + lora_flops);
        let lora_frac_pct = 100.0 * lora_flops / (base_flops + lora_flops);
        println!("  FLOP split: base {base_frac_pct:.2}% ({:.2} GFLOPs) | LoRA {lora_frac_pct:.2}% ({:.3} GFLOPs)", base_flops / 1e9, lora_flops / 1e9);

        let x_i8 = rand_i8(t_tok * k, 0x1001 + k as u64);
        let a_i8 = rand_i8(k * rank, 0x2002 + k as u64);
        let b_i8 = rand_i8(rank * n_out, 0x3003 + n_out as u64);

        // 1. Base Dark-PoUW runs: Standard128 (Q5, lq=12) + Everyday80 (Q5 lq=12 AND Q4 lq=1) + LPN
        let mut base_runs_json = Vec::new();
        let mut saved_base_shares: Option<(Vec<[u64; 3]>, IntWeight, Vec<i8>)> = None;
        let mut base_tamper_rejected_128 = false;
        let mut base_tamper_rejected_80 = false;
        let mut real_weights_used = false;

        for (tag, profile, lq) in [
            ("std128_q5_lq12", SecurityProfile::Standard128, 12u32),
            ("ev80_q5_lq12", SecurityProfile::Everyday80, 12u32),
            ("ev80_q4_lq1", SecurityProfile::Everyday80, 1u32),
        ] {
            let (wname, w, is_real) = load_layer0_weight(model_dir.as_deref(), proj_key, k, n_out, lq);
            real_weights_used |= is_real;
            let params = profile.base_params(lq);
            let crt = FlexCrt::new(&params);
            let w_planes = w.residue_planes(&crt.primes);
            let ptq1 = Ptq1Weight::from_int_weight(&w.w, w.k, w.n).ok();
            let plan = plan_base_round(&params, &w, t_tok * n_out)?;
            let key = FlexBaseKey::keygen_3custodian(k, params, &seeds);
            let hints = key.precompute_hints(&w);

            // Project synthetic random activations into the exact deterministic Cauchy-Schwarz ball.
            let x_safe: Vec<i8> = x_i8
                .chunks_exact(k)
                .flat_map(|row| plan.project_row_admissible(row))
                .collect();
            let (want_base, _, _) = exact_hybrid_reference(&x_safe, &w, &a_i8, &b_i8, t_tok, rank, lora_scale);
            let (base_sh, btm) = run_base_dark_pouw(
                &key,
                &hints,
                &w,
                &w_planes,
                ptq1.as_ref(),
                vk_miner.as_mut(),
                &x_safe,
                t_tok,
                &plan,
                &seeds,
                false,
            )?;
            let mismatches = (0..t_tok * n_out)
                .filter(|&i| fp61_to_i64(fp61_add(fp61_add(base_sh[i][0], base_sh[i][1]), base_sh[i][2])) != want_base[i])
                .count();
            assert_eq!(mismatches, 0, "base {tag} must be exact");

            // Verify tampered base miner output is rejected BEFORE custodian decryption.
            let tamper_res = run_base_dark_pouw(
                &key,
                &hints,
                &w,
                &w_planes,
                ptq1.as_ref(),
                vk_miner.as_mut(),
                &x_safe,
                t_tok,
                &plan,
                &seeds,
                true,
            );
            let rejected = tamper_res.is_err();
            all_rejects_passed &= rejected;
            if profile == SecurityProfile::Standard128 {
                base_tamper_rejected_128 = rejected;
            } else if lq == 1 {
                base_tamper_rejected_80 = rejected;
            }
            println!(
                "  [base {tag:14}] real={is_real} gpu={} planes={} d_lwe={} ({:.1}b cl/{:.1}b qu) | mine={:.1}ms denoise={:.1}ms settle={:.1}ms (probes={}, m61={}) dec={:.1}ms total={:.1}ms | mism={mismatches} tamper_rej={rejected}",
                btm.gpu_used, btm.n_planes, btm.d_lwe, params.core_svp_classical_bits, params.core_svp_quantum_bits,
                btm.mine_ms, btm.denoise_ms, btm.settle_ms, btm.settle_probes, btm.settle_dual_m61, btm.custodian_decrypt_ms, btm.total_ms
            );
            base_runs_json.push(format!(
                "        {{\"tag\": \"{tag}\", \"weight\": \"{wname}\", \"real_bonsai_weight\": {is_real}, \"profile\": \"{}\", \"lq\": {lq}, \
                 \"n_planes\": {}, \"d_lwe\": {}, \"core_svp_classical_bits\": {:.1}, \"core_svp_quantum_bits\": {:.1}, \"bkz_beta\": {}, \
                 \"gpu_used\": {}, \"settle_probes\": {}, \"settle_dual_m61\": {}, \
                 \"encrypt_ms\": {:.2}, \"commit_ms\": {:.2}, \"prep_ms\": {:.2}, \"mine_ms\": {:.2}, \"denoise_ms\": {:.2}, \
                 \"tile_verify_ms\": {:.2}, \"settle_ms\": {:.2}, \"custodian_decrypt_ms\": {:.2}, \"joint_round_ms\": {:.2}, \"total_ms\": {:.2}, \
                 \"exact_mismatches\": {mismatches}, \"tamper_rejected_before_decrypt\": {rejected}}}",
                profile.name(), btm.n_planes, btm.d_lwe, params.core_svp_classical_bits, params.core_svp_quantum_bits, params.bkz_beta,
                btm.gpu_used, btm.settle_probes, btm.settle_dual_m61,
                btm.encrypt_ms, btm.commit_ms, btm.prep_ms, btm.mine_ms, btm.denoise_ms,
                btm.tile_verify_ms, btm.settle_ms, btm.custodian_decrypt_ms, btm.joint_round_ms, btm.total_ms
            ));
            if tag == "std128_q5_lq12" {
                saved_base_shares = Some((base_sh, w, x_safe));
            }
        }

        let (base_sh_ref, w_ref, x_ref) = saved_base_shares.take().unwrap();
        let (want_base, _, want_combined) = exact_hybrid_reference(&x_ref, &w_ref, &a_i8, &b_i8, t_tok, rank, lora_scale);

        // LPN base path check + tamper rejection
        let w_arc = Arc::new(w_ref.clone());
        let (lpn_out, lpn_tm) = run_base_lpn(Arc::clone(&w_arc), &x_ref, t_tok, &seeds, false)?;
        let lpn_mism = lpn_out.iter().zip(&want_base).filter(|(a, b)| a != b).count();
        let lpn_tamper_rej = run_base_lpn(w_arc, &x_ref, t_tok, &seeds, true).is_err();
        all_rejects_passed &= lpn_mism == 0 && lpn_tamper_rej;
        println!(
            "  [base lpn_std128    ] offline={:.1}ms mask={:.1}ms miner={:.1}ms settle={:.1}ms unmask={:.1}ms total={:.1}ms | mism={lpn_mism} tamper_rej={lpn_tamper_rej}",
            lpn_tm.offline_ms, lpn_tm.mask_ms, lpn_tm.miner_ms, lpn_tm.settle_ms, lpn_tm.unmask_ms, lpn_tm.total_ms
        );

        // 2. Private LoRA Mode B: Cached-Share 3-Custodian RSS/Beaver LoRA (0 B weight traffic/tok)
        let (mut rss_lora, rss_deal_ms) = CachedRssLora::setup(&a_i8, &b_i8, k, rank, n_out)?;
        let x_sh = share_x_rns(&x_ref, &seeds);
        let (lora_sh, mut rss_tm) = rss_lora.eval_online(&x_sh, t_tok, false)?;
        rss_tm.offline_deal_ms = rss_deal_ms;
        let comb_rss = combine_base_and_lora_shares(&base_sh_ref, &lora_sh, lora_scale);
        let rss_comb_mism = comb_rss.iter().zip(&want_combined).filter(|(a, b)| a != b).count();
        let rss_tamper_rej = rss_lora.eval_online(&x_sh, t_tok, true).is_err();
        all_rejects_passed &= rss_comb_mism == 0 && rss_tamper_rej;
        println!(
            "  [lora rss_3custodian] deal={:.2}ms | online={:.3}ms (s1={:.3}ms s2={:.3}ms verify={:.3}ms) weight_B/tok={} | combined_mism={rss_comb_mism} tamper_rej={rss_tamper_rej}",
            rss_tm.offline_deal_ms, rss_tm.online_total_ms, rss_tm.online_a_ms, rss_tm.online_b_ms,
            rss_tm.mac_verify_ms, rss_tm.weight_traffic_bytes_per_tok
        );

        // 3. Private LoRA Mode A: Zero-Trust Non-Interactive GPU Matrix-FHE (54-bit std128, 30-bit std128, 30-bit ev80)
        let (fhe54_out, mut fhe54_tm) = run_fhe54_lora_gpu(&x_ref, &a_i8, &b_i8, t_tok, k, rank, n_out, lora_backend, &seeds)?;
        let comb_fhe54 = combine_base_shares_and_fhe_lora(&base_sh_ref, &fhe54_out, lora_scale);
        fhe54_tm.exact_mismatches = comb_fhe54.iter().zip(&want_combined).filter(|(a, b)| a != b).count();
        assert_eq!(fhe54_tm.exact_mismatches, 0, "54-bit FHE LoRA combined output must be exact");
        println!(
            "  [lora fhe54_std128  ] n={} slices={} kblk={} gpu={} | server={:.1}ms (s1={:.1} relin+tr={:.1} s2={:.1}) dec={:.1}ms noise={:.1}b | combined_mism={}",
            fhe54_tm.ring_n, fhe54_tm.n_slices, fhe54_tm.n_kblocks, fhe54_tm.gpu_used, fhe54_tm.server_total_ms,
            fhe54_tm.proj_a_ms, fhe54_tm.relin_trace_ms, fhe54_tm.proj_b_ms, fhe54_tm.decrypt_ms, fhe54_tm.max_noise_bits, fhe54_tm.exact_mismatches
        );

        let (fhe30_128_out, mut fhe30_128_tm) =
            run_fhe30_lora(SecurityProfile::Standard128, &x_ref, &a_i8, &b_i8, t_tok, k, rank, n_out, lora_backend, &seeds, TensorFault::None)?;
        let comb_fhe30_128 = combine_base_shares_and_fhe_lora(&base_sh_ref, &fhe30_128_out, lora_scale);
        fhe30_128_tm.exact_mismatches = comb_fhe30_128.iter().zip(&want_combined).filter(|(a, b)| a != b).count();
        assert_eq!(fhe30_128_tm.exact_mismatches, 0, "30-bit Standard128 FHE LoRA combined output must be exact");
        println!(
            "  [lora fhe30_std128  ] n={} slices={} kblk={} gpu={} | server={:.1}ms (s1={:.1} relin+tr={:.1} s2={:.1}) dec={:.1}ms noise={:.1}b | combined_mism={}",
            fhe30_128_tm.ring_n, fhe30_128_tm.n_slices, fhe30_128_tm.n_kblocks, fhe30_128_tm.gpu_used, fhe30_128_tm.server_total_ms,
            fhe30_128_tm.proj_a_ms, fhe30_128_tm.relin_trace_ms, fhe30_128_tm.proj_b_ms, fhe30_128_tm.decrypt_ms, fhe30_128_tm.max_noise_bits, fhe30_128_tm.exact_mismatches
        );

        let (fhe30_80_out, mut fhe30_80_tm) =
            run_fhe30_lora(SecurityProfile::Everyday80, &x_ref, &a_i8, &b_i8, t_tok, k, rank, n_out, lora_backend, &seeds, TensorFault::None)?;
        let comb_fhe30_80 = combine_base_shares_and_fhe_lora(&base_sh_ref, &fhe30_80_out, lora_scale);
        fhe30_80_tm.exact_mismatches = comb_fhe30_80.iter().zip(&want_combined).filter(|(a, b)| a != b).count();
        assert_eq!(fhe30_80_tm.exact_mismatches, 0, "30-bit Everyday80 FHE LoRA combined output must be exact");

        let fhe_tamper_detected = [TensorFault::Stage1, TensorFault::Stage2].into_iter().all(|fault| {
            run_fhe30_lora(SecurityProfile::Everyday80, &x_ref, &a_i8, &b_i8, t_tok, k, rank, n_out, lora_backend, &seeds, fault).is_err()
        });
        all_rejects_passed &= fhe_tamper_detected;

        let ev80_speedup_vs_30_128 = fhe30_128_tm.server_total_ms / fhe30_80_tm.server_total_ms.max(1e-6);
        let ev80_speedup_vs_54 = fhe54_tm.server_total_ms / fhe30_80_tm.server_total_ms.max(1e-6);
        println!(
            "  [lora fhe30_ev80    ] n={} slices={} kblk={} gpu={} | server={:.1}ms (s1={:.1} relin+tr={:.1} s2={:.1}) dec={:.1}ms noise={:.1}b | combined_mism={} | speedup={:.2}x vs fhe30_128, {:.2}x vs fhe54 | tamper_det={fhe_tamper_detected}",
            fhe30_80_tm.ring_n, fhe30_80_tm.n_slices, fhe30_80_tm.n_kblocks, fhe30_80_tm.gpu_used, fhe30_80_tm.server_total_ms,
            fhe30_80_tm.proj_a_ms, fhe30_80_tm.relin_trace_ms, fhe30_80_tm.proj_b_ms, fhe30_80_tm.decrypt_ms,
            fhe30_80_tm.max_noise_bits, fhe30_80_tm.exact_mismatches, ev80_speedup_vs_30_128, ev80_speedup_vs_54
        );

        let fmt_fhe = |tm: &dark_pouw::private_finetune::FheLoraTiming, sp: dark_pouw::private_finetune::FheLoraSecurityParams| -> String {
            format!(
                "{{\"datapath\": \"{}\", \"profile\": \"{}\", \"ring_n\": {}, \"ring_dim\": {}, \"prime_bits\": {}, \"l_data\": {}, \"l_special\": {}, \
                 \"log2_qp\": {:.1}, \"core_svp_classical_bits\": {:.1}, \"core_svp_quantum_bits\": {:.1}, \"bkz_beta\": {}, \
                 \"n_slices\": {}, \"n_kblocks\": {}, \"n_plaintext_primes\": {}, \"gpu_used\": {}, \
                 \"keygen_ms\": {:.2}, \"encrypt_adapter_ms\": {:.2}, \"encrypt_x_ms\": {:.2}, \
                 \"proj_a_ms\": {:.2}, \"relin_trace_ms\": {:.2}, \"proj_b_ms\": {:.2}, \"server_total_ms\": {:.2}, \"decrypt_ms\": {:.2}, \
                 \"max_noise_bits\": {:.2}, \"combined_exact_mismatches\": {}}}",
                tm.datapath, tm.profile.name(), tm.ring_n, sp.ring_dim, sp.prime_bits, sp.l_data, sp.l_special,
                sp.log2_qp, sp.core_svp_classical_bits, sp.core_svp_quantum_bits, sp.bkz_beta,
                tm.n_slices, tm.n_kblocks, tm.n_plaintext_primes, tm.gpu_used,
                tm.keygen_ms, tm.encrypt_adapter_ms, tm.encrypt_x_ms,
                tm.proj_a_ms, tm.relin_trace_ms, tm.proj_b_ms, tm.server_total_ms, tm.decrypt_ms,
                tm.max_noise_bits, tm.exact_mismatches
            )
        };

        let mut sj = String::new();
        let _ = writeln!(sj, "    {{");
        let _ = writeln!(sj, "      \"projection\": \"{label}\", \"k\": {k}, \"n_out\": {n_out}, \"t_tok\": {t_tok}, \"rank\": {rank}, \"lora_scale\": {lora_scale},");
        let _ = writeln!(sj, "      \"real_bonsai_weights\": {real_weights_used}, \"base_flop_pct\": {base_frac_pct:.3}, \"lora_flop_pct\": {lora_frac_pct:.3},");
        let _ = writeln!(sj, "      \"base_dark_pouw\": [\n{}\n      ],", base_runs_json.join(",\n"));
        let _ = writeln!(
            sj,
            "      \"base_lpn\": {{\"profile\": \"standard_128\", \"dual_bits\": 130.0, \"offline_ms\": {:.2}, \"mask_ms\": {:.2}, \"miner_ms\": {:.2}, \"settle_ms\": {:.2}, \"unmask_ms\": {:.2}, \"total_ms\": {:.2}, \"exact_mismatches\": {lpn_mism}, \"tamper_rejected\": {lpn_tamper_rej}}},",
            lpn_tm.offline_ms, lpn_tm.mask_ms, lpn_tm.miner_ms, lpn_tm.settle_ms, lpn_tm.unmask_ms, lpn_tm.total_ms
        );
        let _ = writeln!(
            sj,
            "      \"lora_rss_3custodian\": {{\"offline_deal_ms\": {:.2}, \"online_a_ms\": {:.3}, \"online_b_ms\": {:.3}, \"mac_verify_ms\": {:.3}, \"online_total_ms\": {:.3}, \"weight_traffic_bytes_per_tok\": {}, \"online_act_bytes_per_custodian\": {}, \"combined_exact_mismatches\": {rss_comb_mism}, \"tamper_rejected_before_release\": {rss_tamper_rej}}},",
            rss_tm.offline_deal_ms, rss_tm.online_a_ms, rss_tm.online_b_ms, rss_tm.mac_verify_ms,
            rss_tm.online_total_ms, rss_tm.weight_traffic_bytes_per_tok, rss_tm.online_act_bytes_per_custodian
        );
        let _ = writeln!(sj, "      \"lora_fhe54_std128\": {},", fmt_fhe(&fhe54_tm, SecurityProfile::fhe54_lora_params()));
        let _ = writeln!(sj, "      \"lora_fhe30_std128\": {},", fmt_fhe(&fhe30_128_tm, SecurityProfile::Standard128.fhe30_lora_params()));
        let _ = writeln!(sj, "      \"lora_fhe30_ev80\": {},", fmt_fhe(&fhe30_80_tm, SecurityProfile::Everyday80.fhe30_lora_params()));
        let _ = writeln!(
            sj,
            "      \"fhe_ev80_speedup_vs_fhe30_128\": {ev80_speedup_vs_30_128:.3}, \"fhe_ev80_speedup_vs_fhe54_128\": {ev80_speedup_vs_54:.3},");
        let _ = writeln!(
            sj,
            "      \"rejects_checks\": {{\"base_128_tamper_rejected\": {base_tamper_rejected_128}, \"base_80_tamper_rejected\": {base_tamper_rejected_80}, \"lpn_tamper_rejected\": {lpn_tamper_rej}, \"rss_lora_tamper_rejected\": {rss_tamper_rej}, \"fhe_lora_tamper_detected\": {fhe_tamper_detected}}}"
        );
        let _ = write!(sj, "    }}");
        shape_jsons.push(sj);
    }

    assert!(all_rejects_passed, "every adversarial rejection check must pass");
    println!("\nALL HYBRID BASE + PRIVATE-LORA EXACTNESS & REJECTION CHECKS PASSED!");

    let full_json = format!(
        "{{\n  \"what\": \"Hybrid Open-Base Dark-PoUW + Encrypted Private-LoRA Finetune on Ternary-Bonsai-2.5-27B Layer-0 shapes (Standard128 vs Everyday80)\",\n  \"gpu_device\": \"{gpu_device}\",\n  \"cpu_threads\": {},\n  \"t_tok\": {t_tok},\n  \"rank\": {rank},\n  \"lora_scale\": {lora_scale},\n  \"all_rejects_checks_passed\": {all_rejects_passed},\n  \"projections\": [\n{}\n  ]\n}}\n",
        dark_pouw::par::num_threads(),
        shape_jsons.join(",\n")
    );
    if let Some(p) = json_path {
        if let Some(parent) = p.parent() {
            let _ = std::fs::create_dir_all(parent);
        }
        std::fs::write(&p, &full_json).map_err(|e| format!("write {}: {e}", p.display()))?;
        println!("wrote {}", p.display());
    }
    Ok(())
}
