// SPDX-License-Identifier: AGPL-3.0-or-later
//! Three consecutive encrypted FFNs on a single Vulkan server, with identical
//! CPU ciphertext and independent clear oracles. Timings are for a full batch
//! of synthetic slots, not for autoregressive generation. No trusted helper,
//! sparse-ingress keys or client callback. Honest evaluation benchmark only.
//!
//! cargo run --release -p dark-pouw --example single_server_gpu
//! Add `-- --stream-biases` for the same workload without the resident cache.

#[cfg(not(unix))]
fn main() -> Result<(), String> {
    Err("The C127 Vulkan runtime requires Unix".into())
}

#[cfg(unix)]
fn main() -> Result<(), String> {
    use dark_pouw::{
        c127_bootstrap::IndCpaDBoundary,
        c127_coeff_gemm::CkksEngine,
        c127_gpu::GpuFhe,
        c127_gpu_uplift::GpuCkks,
        single_server_fhe::{
            server_keys_wire_bytes, AccuracyMetrics, EphemeralSessionClient, GatedFfnWeights,
            ProfilePolicy, SingleServerEvaluator, SingleServerProfile, TransformerLayerWeights,
        },
        xof::SeedSource,
    };
    use std::time::Instant;
    let millis = |start: Instant| start.elapsed().as_secs_f64() * 1e3;
    let cache = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => true,
        [flag] if flag == "--stream-biases" => false,
        _ => return Err("usage: single_server_gpu [--stream-biases]".into()),
    };
    let profile = SingleServerProfile::standard128_3layer_ffn();
    let policy = ProfilePolicy::ProductionOnly;
    profile.check_policy(policy)?;
    let ring = profile.build_ring();
    let eng = CkksEngine::new(&ring);
    let start = Instant::now();
    let mut g = GpuFhe::new(&ring)?;
    if !g.has_int_dot() {
        return Err("Vulkan device must support shaderIntegerDotProduct".into());
    }
    let startup_ms = millis(start);
    let (d_model, d_ff) = (64, 128);
    let layers: Vec<_> = (0..3)
        .map(|l| TransformerLayerWeights {
            attn: None,
            ffn: GatedFfnWeights::deterministic(
                d_model,
                d_ff,
                96.0,
                1,
                true,
                format!("bench-3ffn-l{l}").as_bytes(),
            ),
        })
        .collect();
    // Match suite 1 of single_server_fhe_bench, including its public biases.
    let mut st = 0x1024_0004u64;
    let x: Vec<_> = (0..d_model * eng.enc.slot_count())
        .map(|_| {
            st = st
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (((st >> 33) as i64 % 1001) - 500) as f64 / 1000.0 * 0.5
        })
        .collect();
    let entropy = SeedSource::OsEntropy;
    let start = Instant::now();
    let (client, keys) = EphemeralSessionClient::new(&eng, profile, policy, 1, &entropy)?;
    let keygen_ms = millis(start);
    let start = Instant::now();
    let bound = x.iter().map(|v| v.abs()).fold(0., f64::max);
    let budget = client.compute_circuit_budget(&layers, bound, &keys)?;
    let margin = budget.check_fits(&ring, eng.enc.phi_inv_inf_norm())?;
    let budget_ms = millis(start);
    let start = Instant::now();
    let ct = client.encrypt_input(&x, d_model, eng.enc.seq_cap(), &entropy);
    let encrypt_ms = millis(start);
    let drop = profile.limbs_per_rescale();
    println!("device={} cpu_threads={} profile={profile:?} slots={} d_model={d_model} d_ff={d_ff} layers=3",g.device_name(),dark_pouw::par::num_threads(),eng.enc.slot_count());
    let start = Instant::now();
    let (expected, tel) = SingleServerEvaluator::new(&eng, &keys, drop).eval_stack(&ct, &layers)?;
    let cpu_ms = millis(start);
    println!(
        "cpu_ms={cpu_ms:.3} layers_ms={:?}",
        tel.iter().map(|r| r.wall_ms).collect::<Vec<_>>()
    );
    let start = Instant::now();
    let mut dev = GpuCkks::new(&mut g, &eng, &keys)?;
    if cache {
        dev.set_bias_cache_limit(1 << 20)?;
    }
    let params = layers
        .iter()
        .map(|l| dev.upload_ffn(&mut g, &l.ffn))
        .collect::<Result<Vec<_>, _>>()?;
    let setup_ms = millis(start);
    let params_bytes = g.uploaded_bytes;
    let start = Instant::now();
    let input = dev.upload_ct(&mut g, &ct)?;
    let input_ms = millis(start);
    let input_bytes = g.uploaded_bytes - params_bytes;
    println!("init_ms={startup_ms:.3} keygen_ms={keygen_ms:.3} encrypt_ms={encrypt_ms:.3} gpu_setup_ms={setup_ms:.3} gpu_input_ms={input_ms:.3} gpu_key_weight_bytes={params_bytes} gpu_input_bytes={input_bytes}");
    println!(
        "request_bytes={} eval_key_bytes={} reply_bytes={}",
        ct.ct.wire_bytes(&ring),
        server_keys_wire_bytes(&ring, &keys),
        expected.ct.wire_bytes(&ring)
    );

    // Use fresh output buffers and the same encrypted input on every timing
    // repeat. There is only one encryption and a single final decryption.
    let mut result = None;
    let mut costs = Vec::new();
    for trial in ["cold", "warm", "repeat"] {
        let before = g.uploaded_bytes;
        let start = Instant::now();
        g.begin_batch()?;
        let mut cur = None;
        for (idx, w) in params.iter().enumerate() {
            let y = dev.eval_ffn_layer(&mut g, cur.as_ref().unwrap_or(&input), w, drop)?;
            if let Some(old) = cur.replace(y) {
                dev.free_ct(&mut g, old);
            }
            let meta = &cur.as_ref().unwrap().meta;
            if meta.level != tel[idx].level_out
                || meta.scale != tel[idx].scale_out
                || eng.check_meta_budget(meta)? != tel[idx].worst_case_headroom_bits
            {
                return Err(format!("bookkeeping mismatch at layer {idx}"));
            }
        }
        let times = g.end_batch()?;
        let wall = millis(start);
        let y = cur.unwrap();
        let start = Instant::now();
        let out = dev.download_ct(&mut g, &y)?;
        let download_ms = millis(start);
        dev.free_ct(&mut g, y);
        if out.meta() != expected.meta() || out.ct.b != expected.ct.b || out.ct.a != expected.ct.a {
            return Err(format!(
                "GPU result differs from CPU after all three layers ({trial})"
            ));
        }
        let checked = out
            .ct
            .b
            .iter()
            .chain(&out.ct.a)
            .map(Vec::len)
            .sum::<usize>();
        println!("trial={trial} gpu_stack_wall_ms={wall:.3} gpu_compute_ms={:.3} gpu_download_ms={download_ms:.3} dispatch_submissions={} barriers={} public_upload_bytes={} exact_residues={checked}",times.gpu_ms,times.submissions,times.barriers,g.uploaded_bytes-before);
        if cache && trial != "cold" && g.uploaded_bytes != before {
            return Err("resident stack unexpectedly transmitted additional public data".into());
        }
        costs.push(wall + download_ms);
        result = Some(out);
    }
    println!("resident_bias_bytes={}", dev.bias_cache_bytes());
    dev.free_ct(&mut g, input);
    for w in params {
        dev.free_ffn(&mut g, w);
    }
    dev.free(&mut g);
    let out = result.unwrap();
    let clear = layers
        .iter()
        .fold(x, |v, l| l.forward_clear(&v, eng.enc.seq_cap()));
    let start = Instant::now();
    let slots =
        client.decrypt_once_indcpad(&out, &budget, IndCpaDBoundary::OneShotEphemeral, &entropy)?;
    let decrypt_ms = millis(start);
    if slots.len() != clear.len() || !slots.iter().all(|v| v.is_finite()) {
        return Err("bad decoded shape or nonfinite result".into());
    }
    let accuracy = AccuracyMetrics::compute(&slots, &clear);
    if !(accuracy.max_abs_err < 0.01 && accuracy.cosine_similarity > 0.9999) {
        return Err(format!("decryption accuracy failed: {accuracy:?}"));
    }
    // Includes transfers and the client stages for this one-shot request.
    // Excludes the CPU verification oracle, clear reference and VK driver startup.
    for (trial, eval) in ["cold", "warm", "repeat"].into_iter().zip(costs) {
        let sum = keygen_ms + budget_ms + encrypt_ms + setup_ms + input_ms + eval + decrypt_ms;
        println!("trial={trial} measured_stage_sum_ms={sum:.3}");
    }
    println!("PASS level={} -> {} margin_bits={margin:.3} decrypt_ms={decrypt_ms:.3} accuracy={accuracy:?}",ct.level(),out.level());
    Ok(())
}
