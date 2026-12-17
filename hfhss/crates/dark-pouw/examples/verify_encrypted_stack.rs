//! Public weights, private CPU verifier, one ciphertext per block.
//! Use a fresh encrypted input per process. No partial decryption.
use dark_pouw::{
    c127_bootstrap::IndCpaDBoundary,
    c127_coeff_gemm::CkksEngine,
    single_server_fhe::{
        AccuracyMetrics, EphemeralSessionClient, GatedFfnWeights, ProfilePolicy,
        SingleServerEvaluator, SingleServerProfile, TransformerLayerWeights,
    },
    xof::SeedSource,
};
use std::time::Instant;

fn main() -> Result<(), String> {
    // Snapshot the allocation before any per-thread CPU pinning.
    dark_pouw::par::set_num_threads(std::thread::available_parallelism().map_or(1, usize::from));
    let millis = |t: Instant| t.elapsed().as_secs_f64() * 1000.;
    let args: Vec<_> = std::env::args().skip(1).collect();
    if args
        .iter()
        .any(|s| !matches!(s.as_str(), "--gpu" | "--smoke" | "--tamper"))
    {
        return Err("usage: verify_encrypted_stack [--smoke] [--gpu] [--tamper]".into());
    }
    #[cfg(not(unix))]
    if args.iter().any(|s| s == "--gpu") {
        return Err("Vulkan requires Unix".into());
    }
    let smoke = args.iter().any(|s| s == "--smoke");
    let (profile, policy, d_model, d_ff) = if smoke {
        (
            SingleServerProfile::SmokeTestOnly {
                ring_n: 16,
                l_data: 10,
                l_special: 1,
                limbs_per_rescale: 1,
            },
            ProfilePolicy::AllowNonProductionForTestsAndBenchmarks,
            4,
            8,
        )
    } else {
        (
            SingleServerProfile::standard128_3layer_ffn(),
            ProfilePolicy::ProductionOnly,
            64,
            128,
        )
    };
    let ring = profile.build_ring();
    let eng = CkksEngine::new(&ring);
    let layers: Vec<_> = (0..3)
        .map(|l| TransformerLayerWeights {
            attn: None,
            ffn: GatedFfnWeights::deterministic(
                d_model,
                d_ff,
                96.,
                1,
                true,
                format!("bench-3ffn-l{l}").as_bytes(),
            ),
        })
        .collect();
    let mut st = 0x1024_0004u64;
    let x: Vec<_> = (0..d_model * eng.enc.slot_count())
        .map(|_| {
            st = st
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (((st >> 33) as i64 % 1001) - 500) as f64 / 1000. * 0.5
        })
        .collect();
    let entropy = SeedSource::OsEntropy;
    let t = Instant::now();
    let (client, keys) = EphemeralSessionClient::new(&eng, profile, policy, 1, &entropy)?;

    let ct = client.encrypt_input(&x, d_model, eng.enc.seq_cap(), &entropy);
    let setup_ms = millis(t);
    let server = SingleServerEvaluator::new(&eng, &keys, 1);
    let t = Instant::now();
    let mut trace = Vec::new();
    for l in &layers {
        let out = server.eval_ffn_layer(trace.last().unwrap_or(&ct), &l.ffn)?;
        trace.push(out);
    }
    let eval_ms = millis(t);
    println!(
        "profile={profile:?} threads={} setup_ms={setup_ms:.2} eval_ms={eval_ms:.2} bytes={:?}",
        dark_pouw::par::num_threads(),
        trace
            .iter()
            .map(|c| c.ct.wire_bytes(&ring))
            .collect::<Vec<_>>()
    );
    let t = Instant::now();
    let checked = client.check_ffn_stack(&ct, &keys, &layers, &trace)?;
    let verify_ms = millis(t);
    let t = Instant::now();
    server.verify_ffn_final(&ct, &layers, trace.last().unwrap())?;
    let final_only_ms = millis(t);
    println!(
        "final_only_verify_ms={final_only_ms:.2} final_only_ratio={:.4}",
        1. + final_only_ms / eval_ms
    );
    #[cfg(unix)]
    if std::env::args().any(|s| s == "--gpu") {
        gpu_check(&eng, &keys, &ct, &layers, &trace)?;
    }
    if args.iter().any(|s| s == "--tamper") {
        // The third block genuinely descends from the altered second block.
        // A last-edge checker accepts it, the full checker must reject.
        let mut alternate = trace[1].clone();
        let j = alternate.level() - 1;
        let word = alternate.ct.a[j].last_mut().unwrap();
        *word = (*word + 1) % ring.pr[j].p;
        let end = server.eval_ffn_layer(&alternate, &layers[2].ffn)?;
        server.verify_ffn_stack(&alternate, &layers[2..], std::slice::from_ref(&end))?;
        let splice = [trace[0].clone(), alternate, end];
        let err = server.verify_ffn_stack(&ct, &layers, &splice).unwrap_err();
        assert!(err.contains("layer 1: folded FFN relation"), "{err}");
        println!("changed_middle_word=reject consistent_suffix=pass");
    }
    if let Some(dir) = std::env::var_os("VFHE_EXPORT_DIGITS") {
        if smoke {
            return Err("digit fixture expects full profile".into());
        }
        export_digits(std::path::Path::new(&dir), &server, &layers, &ct, &trace)?;
    }
    let t = Instant::now();
    let clear = layers
        .iter()
        .fold(x, |v, l| l.forward_clear(&v, eng.enc.seq_cap()));
    let clear_ms = millis(t);
    let t = Instant::now();
    let slots = checked.decrypt_once(IndCpaDBoundary::OneShotEphemeral, &entropy)?;
    let decrypt_ms = millis(t);
    let accuracy = AccuracyMetrics::compute(&slots, &clear);
    assert!(accuracy.max_abs_err < 0.01 && accuracy.cosine_similarity > 0.9999);
    println!("verify_ms={verify_ms:.2} decrypt_ms={decrypt_ms:.2} clear_reference_ms={clear_ms:.2} eval_plus_verify_ratio={:.4} accuracy={accuracy:?}",1.+verify_ms/eval_ms);
    Ok(())
}

#[cfg(unix)]
fn gpu_check(
    eng: &CkksEngine<'_>,
    keys: &dark_pouw::c127_coeff_gemm::CkksServerKeys,
    ct: &dark_pouw::c127_coeff_gemm::CkksChannelCt,
    layers: &[TransformerLayerWeights],
    cpu: &[dark_pouw::c127_coeff_gemm::CkksChannelCt],
) -> Result<(), String> {
    use dark_pouw::{c127_gpu::GpuFhe, c127_gpu_uplift::GpuCkks};
    let mut g = GpuFhe::new(eng.ring)?;
    if !g.has_int_dot() {
        return Err("Vulkan device must support shaderIntegerDotProduct".into());
    }
    let mut dev = GpuCkks::new(&mut g, eng, keys)?;
    dev.set_bias_cache_limit(1 << 20)?;
    let params = layers
        .iter()
        .map(|l| dev.upload_ffn(&mut g, &l.ffn))
        .collect::<Result<Vec<_>, _>>()?;
    let input = dev.upload_ct(&mut g, ct)?;
    let millis = |t: Instant| t.elapsed().as_secs_f64() * 1e3;
    for trial in ["cold", "warm"] {
        let mut states = vec![];
        let t = Instant::now();
        g.begin_batch()?;
        for w in &params {
            let y = dev.eval_ffn_layer(&mut g, states.last().unwrap_or(&input), w, 1)?;
            states.push(y);
        }
        g.end_batch()?;
        let eval_ms = millis(t);
        let t = Instant::now();
        let ys = states
            .iter()
            .map(|y| dev.download_ct(&mut g, y))
            .collect::<Result<Vec<_>, _>>()?;
        let download_ms = millis(t);
        for y in states {
            dev.free_ct(&mut g, y);
        }
        let t = Instant::now();
        SingleServerEvaluator::new(eng, keys, 1).verify_ffn_stack(ct, layers, &ys)?;
        let check_ms = millis(t);
        for (got, want) in ys.iter().zip(cpu) {
            if got.meta() != want.meta() || got.ct.b != want.ct.b || got.ct.a != want.ct.a {
                return Err("device and CPU disagree on encrypted layer".into());
            }
        }
        println!("gpu={trial} eval_ms={eval_ms:.3} all_download_ms={download_ms:.3} verify_ms={check_ms:.3} eval_plus_verify_ratio={:.4}",1.+check_ms/eval_ms);
    }
    for w in params {
        dev.free_ffn(&mut g, w);
    }
    dev.free_ct(&mut g, input);
    dev.free(&mut g);
    Ok(())
}

// Optional export for an external channel-fold cross-check. These are synthetic
// encrypted tensor digits, never keys, probes or user inputs. Keep local.
fn export_digits(
    dir: &std::path::Path,
    server: &SingleServerEvaluator<'_>,
    layers: &[TransformerLayerWeights],
    ct: &dark_pouw::c127_coeff_gemm::CkksChannelCt,
    trace: &[dark_pouw::c127_coeff_gemm::CkksChannelCt],
) -> Result<(), String> {
    use std::{fs, io::Write};
    let eng = server.eng;
    let ring = eng.ring;
    fs::create_dir(dir).map_err(|e| e.to_string())?;
    for (i, l) in layers.iter().enumerate() {
        let x = if i == 0 { ct } else { &trace[i - 1] };
        let w = &l.ffn;
        // The bias changes b only. d2 uses a_u and a_v.
        let u = eng.matmul_plain_grafted(x, &w.w1_i8, w.d_ff, w.w_quant, None);
        let v = eng.matmul_plain_grafted(x, &w.w2_i8, w.d_ff, w.w_quant, None);
        fs::write(
            dir.join(format!("{i}.weights")),
            w.w_out_i8.iter().map(|x| *x as u8).collect::<Vec<_>>(),
        )
        .map_err(|e| e.to_string())?;
        for j in 0..x.level() {
            let pr = &ring.pr[j];
            let mut f = std::io::BufWriter::new(
                fs::File::create_new(dir.join(format!("{i}-{j}.digits")))
                    .map_err(|e| e.to_string())?,
            );
            for (a, b) in u.ct.a[j]
                .chunks_exact(ring.rlen())
                .zip(v.ct.a[j].chunks_exact(ring.rlen()))
            {
                let mut digit: Vec<_> =
                    a.iter().zip(b).map(|(&x, &y)| pr.ctx().mul(x, y)).collect();
                ring.inv_r(j, &mut digit);
                let bytes: Vec<_> = digit
                    .into_iter()
                    .flat_map(|d| (pr.centered(d) as i32).to_le_bytes())
                    .collect();
                f.write_all(&bytes).map_err(|e| e.to_string())?;
            }
            f.flush().map_err(|e| e.to_string())?;
        }
    }
    Ok(())
}
