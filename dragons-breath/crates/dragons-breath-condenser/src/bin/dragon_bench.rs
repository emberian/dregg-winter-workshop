//! Benchmark of four tensor programs run through the sprayed fleet, each checked against the clear
//! reference: a 30-layer SmolLM2 Q&A, a private LoRA step with VJP and SGD, a 2D PDE stencil, and a
//! private biometric batch search with dead-drop PIR pickup.
//!
//! `dragon_bench [--out PATH] [--skip-llm] [--max-new N] [--workers HOST:PORT@HEX_VK,...] [--spawn-local-workers N]`
//!
//! With `--workers` or `--spawn-local-workers` the SmolLM2 Q&A runs its sprayed side against real
//! `dragon_worker` processes (silent and corrupting workers as `loss` and `byzantine` of the spawned
//! fleet); the other programs keep the in-process simulated fleet.

use std::collections::HashMap;
use std::time::Instant;

use dark_pouw::stream_reinspire::StreamReinsPireProfile;
use dragons_breath_condenser::backend::{SprayConfig, SprayStats, SprayedBackend, SprayOutsourcer};
use dragons_breath_condenser::net_pool::{parse_pinned_endpoint, spawn_local_pool, PoolOptions, TcpStripPool, WorkerFaults};
use dragons_breath_condenser::dead_drop::{
    pickup_dpf, pickup_stream_rlwe, post_matches, quantize_embeddings, stream_pir_seed, Board,
    BiometricSearch, Match, StreamReinsPirePirClient, StreamReinsPirePirServer,
};
use dragons_breath_condenser::program::{classifier, lora_step, run_clear, run_private, stencil, Demo, IMat};
use dragons_breath_condenser::tiny_llm::{default_model_dir, ClearBackend, QuantConfig, QuantLinear, SmolLm};
use dragons_breath_core::field::Xof;
use serde_json::{json, Value};

fn stats_json(s: &SprayStats) -> Value {
    json!({
        "projections": s.calls,
        "upload_bytes": s.upload_bytes,
        "signed_return_bytes": s.return_bytes,
        "return_over_clear": s.return_bytes as f64 / s.clear_response_bytes.max(1) as f64,
        "bad_answers_caught": s.slash_certs,
        "honest_devices_blamed": s.honest_blamed,
        "max_coded_strip_bytes": s.max_strip_bytes,
    })
}

fn llm(max_new: usize, cfg: &SprayConfig, pool: Option<TcpStripPool>) -> Result<Value, String> {
    let dir = default_model_dir().map_err(|e| e.to_string())?;
    let m = SmolLm::load(&dir).map_err(|e| e.to_string())?;
    let qw = m.quantize(QuantConfig::default()).map_err(|e| e.to_string())?;
    let table: Vec<Value> = qw
        .strip_table()
        .iter()
        .map(|(p, strips, max, total, layers)| json!({"proj": p.name(), "strips_per_layer": strips, "max_strip_bytes": max, "bytes_per_layer": total, "layers": layers}))
        .collect();
    let prompts = ["What is the capital of France? Answer in one short sentence.", "How many r's are in strawberry?"];
    let mut clear = QuantLinear { weights: &qw, backend: ClearBackend::new(&qw) };
    let backend = match pool {
        Some(p) => SprayedBackend::with_provider(&qw, cfg.clone(), Box::new(p)),
        None => SprayedBackend::new_simulated(&qw, cfg.clone()),
    };
    let mut spray = QuantLinear { weights: &qw, backend };
    let mut runs = Vec::new();
    for p in prompts {
        let t = Instant::now();
        let (ct, cids) = m.chat(&mut clear, p, max_new, |_, _| {}).map_err(|e| e.to_string())?;
        let clear_s = t.elapsed().as_secs_f64();
        let t = Instant::now();
        let (st, sids) = m.chat(&mut spray, p, max_new, |_, _| {}).map_err(|e| e.to_string())?;
        let spray_s = t.elapsed().as_secs_f64();
        eprintln!("llm  {p:?}\n     clear  {ct:?}\n     sprayed {st:?}  token-for-token: {}", cids == sids);
        runs.push(json!({"prompt": p, "clear_text": ct, "sprayed_text": st, "clear_ids": cids, "sprayed_ids": sids,
            "token_for_token_equal": cids == sids, "clear_seconds": clear_s, "sprayed_seconds": spray_s}));
        if cids != sids {
            return Err("sprayed run diverged from the clear quantized run".into());
        }
    }
    Ok(json!({"model": "HuggingFaceTB/SmolLM2-135M-Instruct", "quant": "int6 weights / int8 activations, per-column scales",
        "strip_table": table, "runs": runs, "spray": stats_json(&spray.backend.stats())}))
}

/// Run `steps` iterations of a demo clear and sprayed, comparing every node value.
fn demo(name: &str, d: Demo, steps: usize, cfg: &SprayConfig) -> Result<Value, String> {
    let mut leaves: HashMap<_, IMat> = d.leaves.clone();
    let mut out = SprayOutsourcer::from_leaves_simulated(&d.prog, &leaves, cfg.clone()).map_err(|e| e.to_string())?;
    let (contracts, barriers) = d.prog.counts();
    let (mut clear_s, mut spray_s) = (0.0, 0.0);
    let mut losses = Vec::new();
    for step in 0..steps {
        let t = Instant::now();
        let want = run_clear(&d.prog, &leaves).map_err(|e| e.to_string())?;
        clear_s += t.elapsed().as_secs_f64();
        let t = Instant::now();
        let got = run_private(&d.prog, &leaves, &mut out).map_err(|e| e.to_string())?;
        spray_s += t.elapsed().as_secs_f64();
        if got != want {
            return Err(format!("{name}: sprayed run differs from clear at step {step}"));
        }
        if let Some(l) = d.loss_value(&want) {
            losses.push(l);
        }
        d.advance(&mut leaves, &want);
    }
    eprintln!("{name}: {steps} step(s) exact; contractions {contracts}, barriers {barriers}; clear {clear_s:.3}s sprayed {spray_s:.3}s");
    Ok(json!({"steps": steps, "contractions": contracts, "barriers": barriers, "exact_match_all_nodes": true,
        "losses": losses, "clear_seconds": clear_s, "sprayed_seconds": spray_s, "spray": stats_json(&out.engine.stats)}))
}

fn biometric(cfg: &SprayConfig) -> Result<Value, String> {
    let (batch, dim, gallery) = (8usize, 256usize, 1536usize);
    let mut x = Xof::new(&[b"dragon-bench", b"biometric"]);
    let g_rows: Vec<Vec<f64>> = (0..gallery).map(|_| (0..dim).map(|_| x.unit_f64() * 2.0 - 1.0).collect()).collect();
    let norm = |v: &Vec<f64>| v.iter().map(|a| a * a).sum::<f64>().sqrt();
    let g_unit: Vec<Vec<f64>> = g_rows.iter().map(|v| { let n = norm(v); v.iter().map(|a| a / n).collect() }).collect();
    let g = quantize_embeddings(&g_unit); // gallery x dim
    let mut gt = IMat::zeros(dim, gallery);
    for i in 0..gallery { for j in 0..dim { gt.d[j * gallery + i] = g.d[i * dim + j]; } }
    let planted: Vec<usize> = (0..batch).map(|i| (i * 191 + 17) % gallery).collect();
    let queries: Vec<Vec<f64>> = planted.iter().map(|&p| {
        let v: Vec<f64> = g_unit[p].iter().map(|a| a + (x.unit_f64() - 0.5) * 0.1).collect();
        let n = norm(&v);
        v.iter().map(|a| a / n).collect()
    }).collect();
    let q = quantize_embeddings(&queries);
    let b = BiometricSearch::new(batch, dim, gallery).map_err(|e| e.to_string())?;
    let leaves = HashMap::from([(b.queries, q.clone()), (b.gallery.0, gt)]);
    let mut out = SprayOutsourcer::from_leaves_simulated(&b.prog, &leaves, cfg.clone()).map_err(|e| e.to_string())?;
    let t = Instant::now();
    let matches: Vec<Match> = b.search(&mut out, &q, 0, 128).map_err(|e| e.to_string())?;
    let search_s = t.elapsed().as_secs_f64();
    let hits = matches.iter().zip(&planted).filter(|(m, p)| m.gallery_index as usize == **p).count();
    if hits != batch {
        return Err(format!("biometric search found {hits}/{batch} planted identities"));
    }
    // Results go on an epoch board; each user picks up only their slot, privately.
    let mut board = Board::new(1, 64, 64).map_err(|e| e.to_string())?;
    let receipts = post_matches(&mut board, &matches).map_err(|e| e.to_string())?;
    let mut rng = Xof::new(&[b"dragon-bench", b"pir"]);
    let (server, hint) = StreamReinsPirePirServer::new(
        &board,
        stream_pir_seed(1, 64, 64),
        StreamReinsPireProfile::Everyday80.params(),
    )
    .map_err(|e| e.to_string())?;
    let client = StreamReinsPirePirClient::new(hint);
    let t = Instant::now();
    for (r, m) in receipts.iter().zip(&matches) {
        let rlwe = pickup_stream_rlwe(&server, &client, r, &mut rng).map_err(|e| e.to_string())?;
        let dpf = pickup_dpf([&board, &board], r, &mut rng).map_err(|e| e.to_string())?;
        if rlwe != m.to_payload() || dpf != m.to_payload() {
            return Err("PIR pickup returned the wrong slot".into());
        }
    }
    let pickup_s = t.elapsed().as_secs_f64();
    eprintln!("biometric: {hits}/{batch} identities matched through the fleet; {} PIR pickups ok", receipts.len());
    Ok(json!({"batch": batch, "embedding_dim": dim, "gallery": gallery, "identities_matched": hits,
        "search_seconds": search_s, "pir_pickups": receipts.len() * 2, "pir_seconds": pickup_s, "spray": stats_json(&out.engine.stats)}))
}

fn main() {
    let mut path = "validation/results/dragons_breath_benchmarks.json".to_string();
    let (mut skip_llm, mut max_new) = (false, 16usize);
    let (mut endpoints, mut spawn_local) = (Vec::<String>::new(), 0usize);
    let mut it = std::env::args().skip(1);
    while let Some(a) = it.next() {
        match a.as_str() {
            "--out" => path = it.next().expect("--out needs a value"),
            "--skip-llm" => skip_llm = true,
            "--workers" => endpoints = it.next().expect("--workers needs a value").split(',').map(str::to_string).collect(),
            "--spawn-local-workers" => spawn_local = it.next().and_then(|v| v.parse().ok()).expect("--spawn-local-workers needs a number"),
            "--max-new" => max_new = it.next().and_then(|v| v.parse().ok()).expect("--max-new needs a number"),
            other => { eprintln!("unknown argument {other}"); std::process::exit(2); }
        }
    }
    let mut cfg = SprayConfig::default();
    let mut results = serde_json::Map::new();
    let mut run = |name: &str, r: Result<Value, String>| match r {
        Ok(v) => { results.insert(name.to_string(), v); }
        Err(e) => { eprintln!("{name} FAILED: {e}"); std::process::exit(1); }
    };
    if !skip_llm {
        // Child workers live until the end of this block.
        let mut _local = None;
        let pool = if spawn_local > 0 {
            let silent = (cfg.loss * spawn_local as f64).round() as usize;
            let corrupt = (cfg.byzantine * spawn_local as f64).round() as usize;
            let faults: Vec<WorkerFaults> = (0..spawn_local)
                .map(|i| match i {
                    i if i < silent => WorkerFaults { drop_prob: 1.0, ..Default::default() },
                    i if i < silent + corrupt => WorkerFaults { corrupt_prob: 1.0, ..Default::default() },
                    _ => WorkerFaults::default(),
                })
                .collect();
            let (workers, pool) = spawn_local_pool(&faults, PoolOptions::default()).unwrap_or_else(|e| { eprintln!("{e}"); std::process::exit(1) });
            eprintln!("spawned {spawn_local} local workers: pids {:?}", workers.pids());
            _local = Some(workers);
            Some(pool)
        } else if !endpoints.is_empty() {
            let pinned: Vec<_> = endpoints
                .iter()
                .map(|s| parse_pinned_endpoint(s).unwrap_or_else(|e| { eprintln!("bad --workers entry {s:?}: {e}"); std::process::exit(2) }))
                .collect();
            Some(TcpStripPool::connect_pinned(&pinned, PoolOptions::default()).unwrap_or_else(|e| { eprintln!("connecting to workers: {e}"); std::process::exit(1) }))
        } else {
            None
        };
        if let Some(p) = &pool {
            cfg.devices = p.len();
        }
        run("tiny_llm_30_layer_sprayed_qa", llm(max_new, &cfg, pool));
    }
    run("private_lora_forward_vjp_sgd", lora_step(4, 128, 8, 6).map_err(|e| e.to_string()).and_then(|d| demo("lora", d, 6, &cfg)));
    run("pde_stencil_2d", stencil(2, 12, 12, 4).map_err(|e| e.to_string()).and_then(|d| demo("stencil", d, 1, &cfg)));
    run("biometric_batch_search_dead_drop", biometric(&cfg));
    // a small classifier chain as an extra consistency check of RmsNorm/SiLU barriers between sprayed stages
    run("mlp_classifier_chain", classifier(4, 128, 128, 16).map_err(|e| e.to_string()).and_then(|d| demo("classifier", d, 1, &cfg)));
    let doc = json!({
        "protocol": "DRGBRTH1", "security_tier": format!("{:?}", cfg.tier),
        "fleet": {"devices": cfg.devices, "loss": cfg.loss, "byzantine": cfg.byzantine, "ramp_t": cfg.ramp_t, "droplets_per_call": cfg.droplets},
        "programs": results,
    });
    if let Some(dir) = std::path::Path::new(&path).parent() { let _ = std::fs::create_dir_all(dir); }
    std::fs::write(&path, serde_json::to_string_pretty(&doc).unwrap() + "\n").expect("write results");
    eprintln!("wrote {path}");
}
