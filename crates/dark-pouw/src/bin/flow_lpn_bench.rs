// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Per-token cost of `lpn_mask` delegation against the row count `T`, on the real weights of one single-stream block
//! of FLUX.2 [klein] 4B (a rectified-flow image transformer: `T` is the image plus text token count of one forward,
//! 1,536 at 512x512 and 4,608 at 1024x1024). The question it answers: does the delegated linear layer's cost per
//! token keep falling at image-sized `T`, or has it flattened by the `T` the language-model bench stopped at (48)?
//!
//! Weights: `single_transformer_blocks.<b>.attn.to_qkv_mlp_proj` (`K = 3072`, `N = 27648`: q, k, v and the SwiGLU
//! input, fused) and `single_transformer_blocks.<b>.attn.to_out` (`K = 12288`, `N = 3072`), read from the diffusers
//! `transformer/diffusion_pytorch_model.safetensors` (bf16) and quantized per output channel to `int8` (absmax / 127).
//! Accuracy of that quantization is not measured here; the timing and the bytes do not depend on the values.
//!
//! Stages, as in `lpn_delegate_bench`: the three custodians' input-independent `offline` (timed per custodian; the
//! slowest one is the latency), online masking, the miner's GEMM, settlement by secret probes, unmasking. Every run
//! is checked against the exact integer `X W` on 32 rows drawn from all `T` (all rows when `T <= 32`), by plain `i64`
//! loops; the binary aborts on any difference. Wire bytes per call: `12 T K` to the miner (each custodian sends its
//! `4 T K` masked share) and `4 T N` back.
//!
//! Usage: `flow_lpn_bench --weights <diffusion_pytorch_model.safetensors> [--block 0] [--t 1,48,256,1536,4608]
//! [--threads N] [--reps 3] [--json PATH]`.

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::lpn_digits::DigitWeight;
use dark_pouw::lpn_mask::{miner_product, reconstruct, share_input, LpnCustodian, LpnParams, LpnPublic, LpnSettleKey, LpnWeightHint};
use dark_pouw::par::{num_threads, par_map, set_num_threads};
use dark_pouw::xof::SeedSource;
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use std::path::PathBuf;
use std::sync::Arc;
use std::time::Instant;

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn median(mut v: Vec<f64>) -> f64 {
    v.sort_by(|a, b| a.partial_cmp(b).unwrap());
    v[v.len() / 2]
}

/// Per-output-channel symmetric `int8` of a `[N, K]` (out, in) weight, transposed to input-major `K x N`.
fn quantize(name: &str, shape: &[usize], w: &[f32]) -> Result<IntWeight, String> {
    let (n, k) = (shape[0], shape[1]);
    let scales: Vec<f32> = (0..n).map(|r| w[r * k..(r + 1) * k].iter().fold(0f32, |m, &v| m.max(v.abs())) / 127.0).collect();
    let rows = par_map(k, |kk| {
        (0..n)
            .map(|r| if scales[r] > 0.0 { (w[r * k + kk] / scales[r]).round().clamp(-127.0, 127.0) as i32 } else { 0 })
            .collect::<Vec<i32>>()
    });
    let wi: Vec<i32> = rows.concat();
    let dw = DigitWeight::from_wide(name, k, n, &wi, scales, 1).map_err(|e| format!("{name}: {e:?}"))?;
    Ok(dw.stacked)
}

/// Rounded Gaussian `int8` input, `sigma = 32`, clipped to `[-127, 127]`, deterministic.
fn input(t: usize, k: usize, seed: u64) -> Vec<i8> {
    let mut s = seed | 1;
    let mut u = move || {
        s ^= s << 13;
        s ^= s >> 7;
        s ^= s << 17;
        ((s >> 11) as f64 + 0.5) / (1u64 << 53) as f64
    };
    (0..t * k)
        .map(|_| {
            let g = (-2.0 * u().ln()).sqrt() * (2.0 * std::f64::consts::PI * u()).cos();
            (g * 32.0).round().clamp(-127.0, 127.0) as i8
        })
        .collect()
}

/// Rows of the exact `X W` checked: all when `t <= 32`, else 32 spread over `[0, t)` including the first and last.
fn check_rows(t: usize) -> Vec<usize> {
    if t <= 32 {
        (0..t).collect()
    } else {
        (0..32).map(|i| i * (t - 1) / 31).collect()
    }
}

#[derive(Default)]
struct Stages {
    offline_max_custodian: Vec<f64>,
    offline_3custodians: Vec<f64>,
    mask: Vec<f64>,
    miner: Vec<f64>,
    settle: Vec<f64>,
    unmask: Vec<f64>,
    /// Masking, settlement and unmasking of one rep, summed (its median is a median of totals).
    online_rest: Vec<f64>,
}

struct Setup {
    pubm: LpnPublic,
    hint: LpnWeightHint,
    key: LpnSettleKey,
    cust: Vec<LpnCustodian>,
}

fn run(w: &IntWeight, s: &Setup, x: &[i8], t: usize, st: &mut Stages) -> Result<(), String> {
    let t0 = Instant::now();
    let mut off_max = 0f64;
    let mut off = Vec::new();
    for c in &s.cust {
        let tc = Instant::now();
        off.push(c.offline(&s.pubm, &s.hint, t).map_err(|e| format!("{e:?}"))?);
        off_max = off_max.max(ms(tc));
    }
    st.offline_3custodians.push(ms(t0));
    st.offline_max_custodian.push(off_max);
    let t1 = Instant::now();
    let si = share_input(x, &SeedSource::OsEntropy);
    let mut msgs = Vec::new();
    let mut corr = Vec::new();
    for (o, xc) in off.into_iter().zip(&si.shares) {
        let (m, c) = o.mask(&si.call, xc);
        msgs.push(m);
        corr.push(c);
    }
    st.mask.push(ms(t1));
    let t2 = Instant::now();
    let y = miner_product([&msgs[0].data, &msgs[1].data, &msgs[2].data], t, w);
    st.miner.push(ms(t2));
    let t3 = Instant::now();
    let parts: Vec<_> = msgs.iter().map(|m| s.key.partial(m)).collect::<Result<_, _>>().map_err(|e| format!("{e:?}"))?;
    let settled = s.key.settle([&parts[0], &parts[1], &parts[2]], y, t).map_err(|e| format!("settlement rejected an honest product: {e:?}"))?;
    st.settle.push(ms(t3));
    let t4 = Instant::now();
    let shares: Vec<Vec<u32>> = corr.into_iter().map(|c| c.unmask(&settled)).collect::<Result<_, _>>().map_err(|e| format!("{e:?}"))?;
    st.unmask.push(ms(t4));
    let n = st.unmask.len() - 1;
    st.online_rest.push(st.mask[n] + st.settle[n] + st.unmask[n]);
    let got = reconstruct([&shares[0], &shares[1], &shares[2]]);
    let (k, n) = (w.k, w.n);
    for r in check_rows(t) {
        for j in 0..n {
            let mut acc = 0i64;
            for kk in 0..k {
                acc += x[r * k + kk] as i64 * w.w[kk * n + j] as i64;
            }
            if got[r * n + j] != acc {
                return Err(format!("{}: output differs from X W at row {r}, column {j}: {} vs {acc}", w.name, got[r * n + j]));
            }
        }
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let arg = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    let path = PathBuf::from(arg("--weights").ok_or("--weights <diffusion_pytorch_model.safetensors> missing")?);
    let block: usize = arg("--block").map(|s| s.parse().unwrap()).unwrap_or(0);
    let ts: Vec<usize> = arg("--t").unwrap_or_else(|| "1,48,256,1536,4608".into()).split(',').map(|s| s.trim().parse().unwrap()).collect();
    let reps: usize = arg("--reps").map(|s| s.parse().unwrap()).unwrap_or(3);
    assert!(reps >= 1, "--reps must be at least 1");
    if let Some(n) = arg("--threads") {
        set_num_threads(n.parse().unwrap());
    }
    let sh = SafetensorsShard::open(&path)?;
    let mut out = Vec::new();
    for wname in ["attn.to_qkv_mlp_proj", "attn.to_out"] {
        let full = format!("single_transformer_blocks.{block}.{wname}.weight");
        let (shape, data) = sh.read_f32(&full)?;
        let w = quantize(&full, &shape, &data)?;
        drop(data);
        let (k, n) = (w.k, w.n);
        let params = LpnParams::deployed(k);
        let tp = Instant::now();
        let pubm = LpnPublic::generate(params, &SeedSource::OsEntropy.draw(b"flow-lpn-bench/L"));
        let hint = LpnWeightHint::precompute(&pubm, Arc::new(w.clone())).map_err(|e| format!("{e:?}"))?;
        let hint_ms = ms(tp);
        let key = LpnSettleKey::generate(&hint, &SeedSource::OsEntropy);
        let cust = (0..3).map(|c| LpnCustodian::new(c, &SeedSource::OsEntropy)).collect();
        let s = Setup { pubm, hint, key, cust };
        println!("{wname}: K {k} N {n} n1 {} t {} col_l1_max {} hint {:.0} ms, threads {}", params.n1, params.t, w.col_l1_max, hint_ms, num_threads());
        for &t in &ts {
            let x = input(t, k, 0x5eed ^ (t as u64) << 8 ^ k as u64);
            let mut st = Stages::default();
            run(&w, &s, &x, t, &mut Stages::default())?; // warm-up, checked
            for _ in 0..reps {
                run(&w, &s, &x, t, &mut st)?;
            }
            let (off, miner) = (median(st.offline_max_custodian.clone()), median(st.miner.clone()));
            let rest = median(st.online_rest.clone());
            let wire = 12 * t * k + 4 * t * n;
            println!(
                "  T {t:>5}: miner {:>9.2} ms ({:>7.3} ms/tok, {:>6.1} GMAC/s)  offline max custodian {:>9.2} ms ({:>7.3} ms/tok)  online rest {:>7.2} ms  wire {:.2} MB/tok",
                miner,
                miner / t as f64,
                (t * k * n) as f64 / miner / 1e6,
                off,
                off / t as f64,
                rest,
                wire as f64 / t as f64 / 1e6
            );
            out.push(format!(
                "{{\"weight\":\"{wname}\",\"k\":{k},\"n\":{n},\"t\":{t},\"miner_ms\":{miner:.3},\"offline_max_custodian_ms\":{off:.3},\"offline_3custodians_ms\":{:.3},\"online_mask_ms\":{:.3},\"online_settle_ms\":{:.3},\"online_unmask_ms\":{:.3},\"online_rest_ms\":{rest:.3},\"wire_bytes\":{wire},\"checked_rows\":{}}}",
                median(st.offline_3custodians.clone()),
                median(st.mask.clone()),
                median(st.settle.clone()),
                median(st.unmask.clone()),
                check_rows(t).len()
            ));
        }
    }
    if let Some(p) = arg("--json") {
        let json = format!(
            "{{\n\"benchmark\":\"flow_lpn_bench\",\n\"model\":\"FLUX.2 [klein] 4B single_transformer_blocks.{block} (real weights, per-channel int8)\",\n\"threads\":{},\n\"reps\":{reps},\n\"stat\":\"median of reps after one checked warm-up; every rep checked exact against X W on the listed rows\",\n\"runs\":[\n{}\n]\n}}\n",
            num_threads(),
            out.join(",\n")
        );
        std::fs::write(&p, json).map_err(|e| e.to_string())?;
        println!("wrote {p}");
    }
    Ok(())
}
