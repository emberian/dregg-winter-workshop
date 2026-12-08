// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-custodian `Dark-PoUW` on real Ternary Bonsai 27B layer-0 projections: `mlp.gate_proj`
//! (`K 5120 x N 17408`) and the first 5120 outputs of `linear_attn.in_proj_qkv` (`K 5120 x N 5120`), `lq = 12`.
//!
//! Per profile and weight: the one-time public setup, then for each batch size `M` one fresh session
//! (OS entropy), its upload, one query, the miner's product and mask evaluation, both client-side
//! settlements and the decryption, checked exact against an independent integer product. Upload rows are
//! streamed (generated, evaluated, dropped), so the process never holds more than one row of ciphertexts.
//!
//! Usage: `zero_custodian_bench [--profile ev80|std128|both] [--rows 1,4,16,64,128] [--weights gate,qkv]
//! [--threads N] [--json PATH]` (`BONSAI27B_DIR`).

use dark_pouw::bonsai_ternary_pouw::{settle_q5_lift, BonsaiPacked, IntWeight};
use dark_pouw::par::{num_threads, par_map, set_num_threads};
use dark_pouw::xof::{from_os_rng, SeedSource};
use dark_pouw::zero_custodian_pouw::{settle_mask, verify_setup, ClientSettledSketch, ZcParams, ZcResponse, ZcServerLayer, ZcSession};
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use hfhss_benches::SplitMix64;
use std::path::PathBuf;
use std::time::Instant;

const D: usize = 5120;
const I: usize = 17408;
const LQ: u32 = 12;
const LAYER: &str = "language_model.model.layers.0.";

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

/// The first `keep` output rows of a packed Bonsai projection as an integer weight (`K = cols`, `N = keep`).
fn load(sh: &SafetensorsShard, name: &str, rows: usize, cols: usize, keep: usize) -> Result<IntWeight, String> {
    let rd = |s: &str| sh.read_raw(&format!("{LAYER}{name}.{s}"));
    let u32s = |b: Vec<u8>| b.chunks_exact(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect::<Vec<_>>();
    let u16s = |b: Vec<u8>| b.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect::<Vec<_>>();
    let (words, scales, biases) = (u32s(rd("weight")?), u16s(rd("scales")?), u16s(rd("biases")?));
    let (codes, sc) = BonsaiPacked { rows, cols, words: &words, scales: &scales, biases: &biases }.ternary()?;
    let groups = sc.len() / rows;
    Ok(IntWeight::from_ternary(name, &codes[..keep * cols], &sc[..keep * groups], keep, cols, LQ))
}

fn exact(x: &[i8], rows: usize, w: &IntWeight) -> Vec<i64> {
    let (k, n) = (w.k, w.n);
    par_map(rows, |i| {
        let mut row = vec![0i64; n];
        for kk in 0..k {
            let xv = x[i * k + kk] as i64;
            for (o, &wv) in row.iter_mut().zip(&w.w[kk * n..(kk + 1) * n]) {
                *o += xv * wv as i64;
            }
        }
        row
    })
    .concat()
}

/// Peak resident set of this process in bytes (Linux `VmHWM`), if the platform reports it.
fn peak_rss_bytes() -> Option<u64> {
    let status = std::fs::read_to_string("/proc/self/status").ok()?;
    let line = status.lines().find(|l| l.starts_with("VmHWM:"))?;
    line.split_whitespace().nth(1)?.parse::<u64>().ok().map(|kb| kb * 1024)
}

fn run(profile: &str, params: &ZcParams, w: &IntWeight, layer: u64, rows_list: &[usize]) -> Result<serde_json::Value, String> {
    let seed = from_os_rng();
    let max_rows = *rows_list.iter().max().expect("at least one batch size");
    let t0 = Instant::now();
    let (server, claim) = ZcServerLayer::setup(params, &seed, layer, w, max_rows).ok_or("setup did not settle")?;
    let setup_ms = ms(t0);
    let t0 = Instant::now();
    let checked = verify_setup(params, &seed, layer, w, &claim).ok_or("setup claim rejected")?;
    let verify_setup_ms = ms(t0);
    if checked.digest() != server.public.hint_digest {
        return Err("setup verifier derived another hint".into());
    }
    drop((checked, claim));
    let lp = server.public;
    let (n, blocks) = (params.ring_n, params.blocks(w.n));
    println!(
        "[{profile}] {} K={} N={}: D={} ring_n={} blocks={} Delta=2^{} x_abs_max={} | setup {:.1} s, setup verify {:.1} s, hint {:.2} GiB",
        w.name, w.k, w.n, params.d, n, blocks, lp.delta_bits, lp.x_abs_max(), setup_ms / 1e3, verify_setup_ms / 1e3,
        server.hint.bytes() as f64 / (1u64 << 30) as f64
    );

    let mut points = Vec::new();
    for &rows in rows_list {
        let mut session = ZcSession::new(params, &seed, rows, &SeedSource::OsEntropy);
        let mut rng = SplitMix64::new(0xB0_5A1 + rows as u64);
        let amp = lp.x_abs_max().max(1) as u64;
        let x: Vec<i8> = (0..rows * w.k).map(|_| ((rng.next_u64() % (2 * amp + 1)) as i64 - amp as i64) as i8).collect();

        let (mut upload_ms, mut mask_ms, mut public_mask_ms) = (0.0, 0.0, 0.0);
        let (mut b_star, mut a_prime) = (Vec::with_capacity(rows * blocks * n), Vec::with_capacity(rows * blocks * n));
        for m in 0..rows {
            let t = Instant::now();
            let row = session.upload_row(m);
            upload_ms += ms(t);
            let t = Instant::now();
            b_star.extend(server.eval_mask_row(&row));
            mask_ms += ms(t);
            drop(row);
            let t = Instant::now();
            a_prime.extend(server.public_mask_row(m));
            public_mask_ms += ms(t);
        }
        let t = Instant::now();
        let (query, pending) = session.encrypt(&lp, &x).map_err(|e| format!("encrypt: {e:?}"))?;
        let encrypt_ms = ms(t);
        let t = Instant::now();
        let (y5, z) = server.product(w, &query).ok_or("malformed query")?;
        let product_ms = ms(t);
        let resp = ZcResponse { y5, z, b_star };

        let ctx = lp.query_context(rows);
        let digests = session.upload_digests().ok_or("upload incomplete")?;
        let t = Instant::now();
        let y_tok = settle_q5_lift(pending.centered(), w, &resp.y5, &resp.z, rows, &ctx).ok_or("product settlement rejected")?;
        let settle_product_ms = ms(t);
        let t = Instant::now();
        let mask_tok = settle_mask(&server.hint, rows, &digests, &|m, r, out| session.upload_poly(m, r, out), &a_prime, &resp.b_star, &ctx)
            .ok_or("mask settlement rejected")?;
        let settle_mask_ms = ms(t);
        // Client sketch: built once while `W` is at hand, then the product is settled without reading `W`.
        let t = Instant::now();
        let mut sketch = ClientSettledSketch::build(&lp, w, &SeedSource::OsEntropy).ok_or("sketch build refused")?;
        let sketch_build_ms = ms(t);
        let reps = 20;
        let mut sketch_ms = f64::MAX;
        for _ in 0..reps {
            let mut sk = ClientSettledSketch::build(&lp, w, &SeedSource::OsEntropy).ok_or("sketch build refused")?;
            let t = Instant::now();
            sk.settle(&pending, &lp, &resp.y5, &resp.z).map_err(|e| format!("sketch rejected honest answer: {e:?}"))?;
            sketch_ms = sketch_ms.min(ms(t));
        }
        let sketch_state = sketch.state_bytes();
        let t = Instant::now();
        let got_sketched = session.verify_and_decrypt_sketched(&mut sketch, &pending, &lp, &server.hint, &a_prime, &resp).map_err(|e| format!("sketched path: {e:?}"))?;
        let sketched_total_ms = ms(t);
        let t = Instant::now();
        let got = session.decrypt(&pending, &lp, &y_tok, &mask_tok).map_err(|e| format!("decrypt: {e:?}"))?;
        let decrypt_ms = ms(t);
        if got != got_sketched {
            return Err("sketched and public paths decrypted differently".into());
        }
        if got != exact(&x, rows, w) {
            return Err(format!("decryption is not the exact product ({profile}, {}, M={rows})", w.name));
        }

        let miner_ms = product_ms + mask_ms;
        let upload_bytes = rows * params.upload_bytes_per_row();
        let mask_row_bytes = params.mask_bytes_per_row(w.n);
        println!(
            "  M={rows:>3}: upload {:.2} s ({:.1} MiB) | encrypt {:.0} ms ({} B) | miner product {:.0} ms + mask {:.0} ms = {:.2} rows/s | \
             settle product {:.0} ms (sketch {:.3} ms, {} B), mask {:.1} s, decrypt {:.0} ms | response {} B, public mask {} B | client state {} B",
            upload_ms / 1e3, upload_bytes as f64 / (1u64 << 20) as f64, encrypt_ms, query.wire_bytes(), product_ms, mask_ms,
            rows as f64 / (miner_ms / 1e3), settle_product_ms, sketch_ms, sketch_state, settle_mask_ms / 1e3, decrypt_ms, resp.wire_bytes(), rows * mask_row_bytes,
            session.state_bytes()
        );
        points.push(serde_json::json!({
            "rows": rows,
            "exact": true,
            "client": {
                "state_bytes": session.state_bytes(),
                "transient_upload_row_buffer_bytes": 8 * params.ct_per_row() * n,
                "upload_generate_ms": upload_ms,
                "encrypt_ms": encrypt_ms,
                "settle_product_ms": settle_product_ms,
                "sketch_settle_product_ms_min_of_20": sketch_ms,
                "sketch_build_ms": sketch_build_ms,
                "sketch_state_bytes": sketch_state,
                "sketched_verify_and_decrypt_total_ms": sketched_total_ms,
                "settle_mask_ms": settle_mask_ms,
                "decrypt_ms": decrypt_ms,
            },
            "miner": {
                "product_ms": product_ms,
                "mask_eval_ms": mask_ms,
                "rows_per_s": rows as f64 / (miner_ms / 1e3),
                "public_mask_precompute_ms": public_mask_ms,
            },
            "wire_bytes": {
                "session_upload": upload_bytes,
                "query": query.wire_bytes(),
                "response": resp.wire_bytes(),
                "public_mask_cacheable": rows * mask_row_bytes,
            },
        }));
    }
    Ok(serde_json::json!({
        "profile": profile,
        "weight": w.name,
        "k": w.k,
        "n": w.n,
        "d_lwe": params.d,
        "ring_n": n,
        "delta_bits": lp.delta_bits,
        "x_abs_max": lp.x_abs_max(),
        "setup_ms": setup_ms,
        "verify_setup_ms": verify_setup_ms,
        "hint_ntt_bytes": server.hint.bytes(),
        "points": points,
    }))
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let arg = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    if let Some(t) = arg("--threads") {
        set_num_threads(t.parse().map_err(|_| "--threads N")?);
    }
    let rows_list: Vec<usize> = arg("--rows").unwrap_or_else(|| "1,4,16,64,128".into()).split(',').map(|s| s.parse().map_err(|_| "--rows a,b,c")).collect::<Result<_, _>>()?;
    let profiles: Vec<(&str, ZcParams)> = match arg("--profile").as_deref().unwrap_or("both") {
        "ev80" => vec![("everyday80", ZcParams::everyday80())],
        "std128" => vec![("standard128", ZcParams::standard128())],
        "both" => vec![("everyday80", ZcParams::everyday80()), ("standard128", ZcParams::standard128())],
        other => return Err(format!("unknown profile {other}")),
    };
    let wanted = arg("--weights").unwrap_or_else(|| "gate,qkv".into());
    let dir = std::env::var("BONSAI27B_DIR").map(PathBuf::from).map_err(|_| "set BONSAI27B_DIR".to_string())?;
    let sh = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
    let mut weights = Vec::new();
    for name in wanted.split(',') {
        weights.push(match name {
            "gate" => load(&sh, "mlp.gate_proj", I, D, I)?,
            "qkv" => load(&sh, "linear_attn.in_proj_qkv", 2 * D, D, D)?,
            other => return Err(format!("unknown weight {other}")),
        });
    }
    println!("zero-custodian Dark-PoUW, {} threads, rows {:?}", num_threads(), rows_list);
    let mut runs = Vec::new();
    for (profile, params) in &profiles {
        for (layer, w) in weights.iter().enumerate() {
            runs.push(run(profile, params, w, layer as u64, &rows_list)?);
        }
    }
    let report = serde_json::json!({
        "bench": "zero_custodian_bench",
        "model": "Ternary-Bonsai-2.5-27B layer 0 (real weights, lq = 12)",
        "threads": num_threads(),
        "peak_rss_bytes_whole_process": peak_rss_bytes(),
        "note": "one process plays client, miner and setup verifier; peak RSS is dominated by the miner's NTT-domain hint",
        "runs": runs,
    });
    if let Some(path) = arg("--json") {
        std::fs::write(&path, serde_json::to_string_pretty(&report).map_err(|e| e.to_string())? + "\n").map_err(|e| e.to_string())?;
        println!("wrote {path}");
    }
    Ok(())
}
