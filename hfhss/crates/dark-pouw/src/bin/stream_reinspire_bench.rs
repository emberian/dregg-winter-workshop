// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `StreamReinsPIRe-PTQ1` end to end on real Ternary Bonsai 27B layer-0 `mlp.gate_proj` (`K = 5120`, `lq = 12`):
//! public setup, session upload, query, the miner's scan and block-streamed packing, both public checks, the
//! decryption, all against an independent integer product. Both shipping profiles in one run.
//!
//! Usage: `stream_reinspire_bench [--profile ev80|std128|both] [--cols N] [--rows 1,4] [--k K] [--synthetic]
//! [--threads N] [--json PATH]` (`BONSAI27B_DIR` for the real weights).
//!
//! `--decoder L` instead registers `L` synthetic decoder layers of a 2B-class model (hidden 2048, MLP 5632:
//! `q, k, v, o, gate, up, down` = `7 L` matrices) and times what one session costs the miner before its first
//! query: the prestage of every matrix, one call per matrix and all of them in one batched call.

use dark_pouw::bonsai_ternary_pouw::{BonsaiPacked, IntWeight};
use dark_pouw::par::{num_threads, set_num_threads};
use dark_pouw::proof_freivalds::exact_int_gemm;
use dark_pouw::stream_reinspire::{
    DirectStreamSketch, SketchBundle, StreamLayerParams, StreamParams, StreamReinsPireProfile, StreamServerLayer, StreamSession,
};
use dark_pouw::xof::{from_os_rng, SeedSource};
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use hfhss_benches::SplitMix64;
use std::path::PathBuf;
use std::time::Instant;

const LQ: u32 = 12;
const LAYER: &str = "language_model.model.layers.0.";

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn load_real(name: &str, rows: usize, cols: usize, keep: usize) -> Result<IntWeight, String> {
    let dir = std::env::var("BONSAI27B_DIR")
        .map_err(|_| "set BONSAI27B_DIR to a directory containing layer0_real.safetensors (or pass --synthetic)".to_string())?;
    let sh = SafetensorsShard::open(&PathBuf::from(dir).join("layer0_real.safetensors"))?;
    let rd = |s: &str| sh.read_raw(&format!("{LAYER}{name}.{s}"));
    let u32s = |b: Vec<u8>| b.chunks_exact(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect::<Vec<_>>();
    let u16s = |b: Vec<u8>| b.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect::<Vec<_>>();
    let (words, scales, biases) = (u32s(rd("weight")?), u16s(rd("scales")?), u16s(rd("biases")?));
    let (codes, sc) = BonsaiPacked { rows, cols, words: &words, scales: &scales, biases: &biases }.ternary()?;
    let groups = sc.len() / rows;
    Ok(IntWeight::from_ternary(name, &codes[..keep * cols], &sc[..keep * groups], keep, cols, LQ))
}

fn synthetic(k: usize, n: usize) -> IntWeight {
    let mut rng = SplitMix64::new(0xB0A5);
    let codes: Vec<i8> = (0..n * k).map(|_| if rng.next_u64() % 1000 < 672 { if rng.next_u64() & 1 == 0 { 1 } else { -1 } } else { 0 }).collect();
    let scales: Vec<f32> = (0..n * k / 128).map(|_| 0.01 * (0.86 + 0.28 * (rng.next_u64() % 1000) as f32 / 1000.0)).collect();
    IntWeight::from_ternary("synthetic", &codes, &scales, n, k, LQ)
}

fn run(profile: StreamReinsPireProfile, w: &IntWeight, rows_list: &[usize]) -> Result<serde_json::Value, String> {
    let p: StreamParams = profile.params();
    let seed = from_os_rng();
    let layer = 7u64;
    let max_rows = *rows_list.iter().max().unwrap_or(&1);

    let t = Instant::now();
    let (server, mask) = StreamServerLayer::setup(&p, &seed, layer, w, max_rows).map_err(|e| format!("setup: {e:?}"))?;
    let setup_ms = ms(t);
    let lp: StreamLayerParams = server.public;

    let t = Instant::now();
    let sk_entropy = SeedSource::OsEntropy;
    let sketch = DirectStreamSketch::build(&lp, w, &sk_entropy).map_err(|e| format!("sketch: {e:?}"))?;
    let sketch_ms = ms(t);

    // dense reference: the hint A * W of `dense_cols` columns for the same layer, scaled to the block width
    let dense_cols = 8usize.min(w.n);
    let t = Instant::now();
    let a: Vec<i64> = {
        let mut rng = SplitMix64::new(3);
        (0..p.n * w.k).map(|_| (rng.next_u64() % (1 << 30)) as i64 - (1 << 29)).collect()
    };
    let sub: Vec<i8> = (0..w.k).flat_map(|k| w.w[k * w.n..k * w.n + dense_cols].to_vec()).collect();
    let _ = exact_int_gemm(&a, &sub, p.n, w.k, dense_cols);
    let dense_block_ms = ms(t) * (p.n as f64 / dense_cols as f64);

    let mut points = Vec::new();
    for &rows in rows_list {
        let entropy = SeedSource::OsEntropy;
        let t = Instant::now();
        let session = StreamSession::new(&p, &seed, rows, &entropy).map_err(|e| format!("session: {e:?}"))?;
        let keygen_ms = ms(t);
        let mut rng = SplitMix64::new(rows as u64 + 17);
        let amp = lp.x_abs_max().max(1);
        let x: Vec<i8> = (0..rows * w.k).map(|_| ((rng.next_u64() % (2 * amp as u64 + 1)) as i64 - amp) as i8).collect();
        let t = Instant::now();
        let (query, pending) = session.encrypt(&lp, &x).map_err(|e| format!("encrypt: {e:?}"))?;
        let encrypt_ms = ms(t);
        let t = Instant::now();
        let pre = server.prestage_mask(w, session.upload()).map_err(|e| format!("prestage: {e:?}"))?;
        let prestage_ms = ms(t);
        let t = Instant::now();
        let (resp, _record) = server.apply_prestaged_scan(w, &query, &pre).ok_or("online scan")?;
        let online_ms = ms(t);
        let mask_pub = &pre.public;
        let t = Instant::now();
        let ok = (0..rows).all(|r| sketch.verify_row(&lp, &pending.centered()[r * w.k..(r + 1) * w.k], &resp.b_star[r * w.n..(r + 1) * w.n], &session.upload()[r]));
        let direct_verify_ms = ms(t);
        if !ok {
            return Err("direct verification rejected an honest response".into());
        }
        let t = Instant::now();
        let got = session.verify_and_decrypt(pending, &lp, &resp, mask_pub, &sketch).map_err(|e| format!("verify: {e:?}"))?;
        let verify_decrypt_ms = ms(t);
        let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
        let want: Vec<i64> = exact_int_gemm(&xi, &w.w, rows, w.k, w.n).into_iter().map(|v| v as i64).collect();
        let noise = session.unsafe_unverified_bench_noise_max(&lp, &resp, mask_pub, &want);
        let phases = server.block_phase_ms(w, 0, session.upload());
        if got != want {
            return Err(format!("{}: decryption differs from the integer product at rows={rows}", profile.name()));
        }
        points.push(serde_json::json!({
            "rows": rows,
            "exact": true,
            "keygen_ms": keygen_ms, "encrypt_ms": encrypt_ms,
            "prestage_ms_off_critical_path": prestage_ms, "online_scan_ms": online_ms,
            "online_ntts": 0, "direct_verify_ms_all_rows": direct_verify_ms,
            "verify_and_decrypt_ms": verify_decrypt_ms,
            "session_upload_bytes": session.upload_bytes(),
            "query_bytes": query.wire_bytes(),
            "response_bytes": resp.wire_bytes(),
            "response_bytes_per_output_column": resp.wire_bytes() as f64 / (rows * w.n) as f64,
            "unpacked_y5_z_b_star_bytes_per_output_column": 5.0 + 3.0 + dark_pouw::stream_reinspire::STREAM_Q_BITS as f64 / 8.0,
            "sk_reads": session.sk_reads(),
            "measured_max_phase_error_bits": (noise.max(1) as f64).log2(),
            "delta_half_bits": (lp.delta_bits - 1),
            "block0_mask_polys_ms": phases.mask_polys, "block0_chain_inputs_ms": phases.chain_inputs, "block0_chains_ms": phases.chains,
            "block0_rows_ms": phases.rows,
        }));
    }
    let sketch_state = sketch.state_bytes();
    let sec = profile.security();
    Ok(serde_json::json!({
        "profile": profile.name(),
        "n": p.n, "q_bits": p.q_bits, "z_bits": p.z_bits, "ell": p.ell,
        "delta_bits": lp.delta_bits, "plaintext_window_abs_max": lp.msg_abs_max,
        "k": w.k, "n_cols": w.n, "blocks": lp.blocks(),
        "security_core_svp_classical": sec.classical_bits, "security_core_svp_quantum": sec.quantum_bits,
        "upload_bytes_per_row": p.upload_bytes_per_row(),
        "mask_public_bytes": p.mask_public_bytes(w.n),
        "sketch_bytes_per_layer": sketch_state,
        "sketch_bundle_bytes": SketchBundle::new(lp, sketch).encoded_len(),
        "block_scratch_bytes": p.block_scratch_bytes(),
        "permanent_hint_bytes": 0,
        "mask_public_cached_bytes": mask.a1.iter().chain(&mask.a2).map(|v| 8 * v.len()).sum::<usize>(),
        "setup_ms_whole_layer": setup_ms, "sketch_build_ms": sketch_ms,
        "dense_hint_block_ms_extrapolated": dense_block_ms,
        "points": points,
    }))
}

/// `(K, N)` of the seven projections of one decoder layer, hidden 2048, MLP 5632, grouped-query `k`/`v` of 512.
const DECODER_SHAPES: [(&str, usize, usize); 7] =
    [("q", 2048, 2048), ("k", 2048, 512), ("v", 2048, 512), ("o", 2048, 2048), ("gate", 2048, 5632), ("up", 2048, 5632), ("down", 5632, 2048)];

fn run_decoder(profile: StreamReinsPireProfile, layers: usize, rows: usize) -> Result<serde_json::Value, String> {
    let p: StreamParams = profile.params();
    let seed = from_os_rng();
    let weights: Vec<IntWeight> = DECODER_SHAPES.iter().map(|&(_, k, n)| synthetic(k, n)).collect();
    let regs: Vec<(u64, &IntWeight)> = (0..layers).flat_map(|li| weights.iter().enumerate().map(move |(j, w)| ((li * 8 + j) as u64, w))).collect();
    let t = Instant::now();
    let servers: Vec<StreamServerLayer> =
        StreamServerLayer::setup_layers(&p, &seed, &regs, rows).map_err(|e| format!("setup: {e:?}"))?.into_iter().map(|(s, _)| s).collect();
    let setup_ms = ms(t);
    let items: Vec<(&StreamServerLayer, &IntWeight)> = servers.iter().enumerate().map(|(i, s)| (s, &weights[i % weights.len()])).collect();
    let blocks: usize = items.iter().map(|(s, _)| s.public.blocks()).sum();
    let session = StreamSession::new(&p, &seed, rows, &SeedSource::OsEntropy).map_err(|e| format!("session: {e:?}"))?;
    let t = Instant::now();
    let batched = StreamServerLayer::prestage_masks(&items, session.upload()).map_err(|e| format!("prestage_masks: {e:?}"))?;
    let batched_ms = ms(t);
    let t = Instant::now();
    let mut same = true;
    for (&(s, w), b) in items.iter().zip(&batched) {
        let one = s.prestage_mask(w, session.upload()).map_err(|e| format!("prestage: {e:?}"))?;
        same &= one.live_mask(w.n, p.n) == b.live_mask(w.n, p.n) && one.public == b.public;
    }
    let per_call_ms = ms(t);
    if !same {
        return Err("batched prestage differs from the per-matrix prestage".into());
    }
    Ok(serde_json::json!({
        "profile": profile.name(), "n": p.n, "decoder_layers": layers, "matrices": items.len(), "blocks": blocks, "rows": rows,
        "shapes": DECODER_SHAPES.iter().map(|&(name, k, n)| serde_json::json!({"name": name, "k": k, "n_cols": n})).collect::<Vec<_>>(),
        "setup_ms_all_matrices_batched": setup_ms,
        "prestage_ms_per_matrix_calls": per_call_ms,
        "prestage_ms_batched": batched_ms,
        "batched_equals_per_matrix": same,
        "session_upload_bytes": session.upload_bytes(),
    }))
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let arg = |flag: &str| args.iter().position(|a| a == flag).and_then(|i| args.get(i + 1)).cloned();
    if let Some(t) = arg("--threads").and_then(|t| t.parse().ok()) {
        set_num_threads(t);
    }
    let which = arg("--profile").unwrap_or_else(|| "both".into());
    let rows_list: Vec<usize> = arg("--rows").unwrap_or_else(|| "1".into()).split(',').filter_map(|v| v.parse().ok()).collect();
    let k: usize = arg("--k").and_then(|v| v.parse().ok()).unwrap_or(5120);
    let profiles: Vec<StreamReinsPireProfile> = match which.as_str() {
        "ev80" => vec![StreamReinsPireProfile::Everyday80],
        "std128" => vec![StreamReinsPireProfile::Standard128],
        _ => vec![StreamReinsPireProfile::Everyday80, StreamReinsPireProfile::Standard128],
    };
    let mut results = Vec::new();
    if let Some(layers) = arg("--decoder").and_then(|v| v.parse().ok()) {
        for profile in profiles {
            let r = run_decoder(profile, layers, rows_list[0])?;
            println!("{}", serde_json::to_string_pretty(&r).map_err(|e| e.to_string())?);
            results.push(r);
        }
        let report = serde_json::json!({"bench": "stream_reinspire_bench --decoder", "threads": num_threads(), "weights": "synthetic ternary lq=12", "results": results});
        if let Some(path) = arg("--json") {
            std::fs::write(&path, serde_json::to_string_pretty(&report).map_err(|e| e.to_string())? + "\n").map_err(|e| e.to_string())?;
        }
        return Ok(());
    }
    for profile in profiles {
        let cols: usize = arg("--cols").and_then(|v| v.parse().ok()).unwrap_or(profile.params().n);
        let w = if args.iter().any(|a| a == "--synthetic") { synthetic(k, cols) } else { load_real("mlp.gate_proj", 17408, k, cols)? };
        let r = run(profile, &w, &rows_list)?;
        println!("{}", serde_json::to_string_pretty(&r).map_err(|e| e.to_string())?);
        results.push(r);
    }
    let report = serde_json::json!({
        "bench": "stream_reinspire_bench", "threads": num_threads(),
        "weights": if args.iter().any(|a| a == "--synthetic") { "synthetic ternary lq=12" } else { "layer0_real mlp.gate_proj lq=12" },
        "results": results,
    });
    if let Some(path) = arg("--json") {
        std::fs::write(&path, serde_json::to_string_pretty(&report).map_err(|e| e.to_string())? + "\n").map_err(|e| e.to_string())?;
    }
    Ok(())
}
