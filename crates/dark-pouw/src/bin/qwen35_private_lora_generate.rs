// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Greedy multi-token generation with `Qwen/Qwen3.5-0.8B-Base` and a client's private rank-`r` LoRA adapter on
//! one layer's `down_proj`, evaluated under C127 `ct x ct` (`c127_ctct_lora`).
//!
//! Roles, all in this one process (see `notes/tier2-private-lora-protocol.md`):
//! - **Client**: holds the C127 secret key and the INT8 adapter `(A, B)`. Generates the keys, encrypts the
//!   adapter once ("install"), and per generated token quantizes the adapted layer's input rows to INT8,
//!   encrypts them, decrypts the returned output and dequantizes it.
//! - **Server**: holds the public model, the key-switching keys and `ct(A), ct(B)`. Per token it runs
//!   `lora_forward` (stage 1, rank-`r` relinearization, trace, stage 2, relinearization and switch to `q_out`)
//!   once per plaintext prime and returns the bit-packed output.
//! - The rest of the forward pass (all 24 layers, LM head) runs in cleartext `f32` in this driver. **This
//!   binary does not hide the activations of the other layers from anyone**: it measures the encrypted adapter
//!   inside a real generation loop. Composition with a private base forward pass is the protocol note's job.
//!
//! Decoding is incremental for the adapter: each step encrypts only the new token's row; earlier rows' adapter
//! outputs are cached by the client. The base model is re-run over the whole sequence each step (no KV cache),
//! which affects only cleartext time, reported separately.
//!
//! Gates, every step: the decrypted CRT output equals the exact integer `X_q A B` (`0` mismatches), and a
//! tampered output coefficient, a wrong secret key and a tampered `ct(A)` are each rejected by that equality.
//! Fidelity: the encrypted-adapter generation is compared with the same INT8 adapter applied in `f32` to
//! unquantized activations, and with the base model.
//!
//! Usage: `qwen35_private_lora_generate [--layer 12] [--r 32] [--steps 8] [--relin hybrid|galois] [--json PATH]`

use dark_pouw::c127_ctct_lora::{crt_t, C127CtCt, C127Ring, LoraShape, OutCt, RelinMode, RVecCt, T_PRIMES};
use dark_pouw::par::{num_threads, set_num_threads};
use dark_pouw::qwen35_clear::{proj_f32_rm, rmsnorm_zero_centred, top_k_indices, ClearLayer, EMBED_TENSOR, FINAL_NORM_TENSOR};
use dark_pouw::xof::SeedSource;
use hfhss_benches::qwen35_bridge::{
    discover_hf_cache_snapshot, snapshot_dir_from_env, QwenBpeTokenizer, SafetensorsShard, QWEN35_D_FF, QWEN35_D_MODEL,
    QWEN35_SAFETENSORS, QWEN35_TOKENIZER, QWEN35_VOCAB,
};
use std::path::Path;
use std::time::Instant;

const PROMPTS: [(&str, &str); 2] = [
    ("france_capital", "The capital of France is"),
    ("lattice", "In post-quantum cryptography, Learning With Errors relies on"),
];

fn arg(args: &[String], name: &str, default: usize) -> usize {
    args.iter().position(|a| a == name).map(|i| args[i + 1].parse().unwrap()).unwrap_or(default)
}

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn cosine(a: &[f32], b: &[f32]) -> f64 {
    let (mut ab, mut aa, mut bb) = (0.0f64, 0.0f64, 0.0f64);
    for (&x, &y) in a.iter().zip(b) {
        let (x, y) = (x as f64, y as f64);
        ab += x * y;
        aa += x * x;
        bb += y * y;
    }
    ab / (aa.sqrt() * bb.sqrt()).max(1e-30)
}

/// The client's adapter: `delta(x) = alpha * s_a * s_b * (x A) B` with INT8 `A` (`d_ff x r`), `B` (`r x d_model`).
struct Adapter {
    r: usize,
    a: Vec<i8>,
    b: Vec<i8>,
    s_a: f32,
    s_b: f32,
    alpha: f32,
}

impl Adapter {
    /// Deterministic from the client's seed (a stand-in for a trained adapter; `alpha` is set afterwards).
    fn sample(r: usize, seed: u64) -> Self {
        let mut s = seed | 1;
        let mut gen = |len: usize| -> Vec<i8> {
            (0..len)
                .map(|_| {
                    s ^= s << 13;
                    s ^= s >> 7;
                    s ^= s << 17;
                    ((s % 255) as i16 - 127) as i8
                })
                .collect()
        };
        let (a, b) = (gen(QWEN35_D_FF * r), gen(r * QWEN35_D_MODEL));
        Self { r, a, b, s_a: 1.0 / 127.0, s_b: 1.0 / 127.0, alpha: 1.0 }
    }

    /// The INT8 adapter applied in `f32` to unquantized activations (the plaintext-adapter model).
    fn delta_f32(&self, act: &[f32]) -> Vec<f32> {
        let m = act.len() / QWEN35_D_FF;
        let a_f: Vec<f32> = self.a.iter().map(|&v| v as f32 * self.s_a).collect();
        let b_f: Vec<f32> = self.b.iter().map(|&v| v as f32 * self.s_b).collect();
        let mut out = vec![0.0f32; m * QWEN35_D_MODEL];
        for i in 0..m {
            let xa: Vec<f32> = (0..self.r)
                .map(|j| (0..QWEN35_D_FF).map(|k| act[i * QWEN35_D_FF + k] * a_f[k * self.r + j]).sum())
                .collect();
            for c in 0..QWEN35_D_MODEL {
                out[i * QWEN35_D_MODEL + c] = self.alpha * (0..self.r).map(|j| xa[j] * b_f[j * QWEN35_D_MODEL + c]).sum::<f32>();
            }
        }
        out
    }
}

/// Per-row symmetric INT8 quantization of the adapter input.
fn quantize_rows(act: &[f32]) -> (Vec<i8>, Vec<f32>) {
    let mut q = Vec::with_capacity(act.len());
    let mut scales = Vec::new();
    for row in act.chunks_exact(QWEN35_D_FF) {
        let mx = row.iter().fold(0.0f32, |m, v| m.max(v.abs()));
        let s = if mx > 0.0 { mx / 127.0 } else { 1.0 };
        scales.push(s);
        q.extend(row.iter().map(|&v| (v / s).round().clamp(-127.0, 127.0) as i8));
    }
    (q, scales)
}

/// Exact integer `X_q A B` (`m x d_model`).
fn exact_xab(xq: &[i8], ad: &Adapter) -> Vec<i64> {
    let m = xq.len() / QWEN35_D_FF;
    let mut out = vec![0i64; m * QWEN35_D_MODEL];
    for i in 0..m {
        let xa: Vec<i64> = (0..ad.r)
            .map(|j| (0..QWEN35_D_FF).map(|k| xq[i * QWEN35_D_FF + k] as i64 * ad.a[k * ad.r + j] as i64).sum())
            .collect();
        for c in 0..QWEN35_D_MODEL {
            out[i * QWEN35_D_MODEL + c] = (0..ad.r).map(|j| xa[j] * ad.b[j * QWEN35_D_MODEL + c] as i64).sum();
        }
    }
    out
}

/// One plaintext prime's client and server state.
struct PrimeParty<'r> {
    fhe: C127CtCt<'r>,
    ct_a: RVecCt,
    ct_b: RVecCt,
}

#[derive(Default, Clone)]
struct StepCost {
    rows: usize,
    client_quant_enc_ms: f64,
    server_ms: f64,
    client_dec_ms: f64,
    upload_bytes: usize,
    download_bytes: usize,
}

struct Model {
    layers: Vec<ClearLayer>,
    embed: Vec<f32>,
    final_norm: Vec<f32>,
}

impl Model {
    /// Last-row logits; at `l_adapt` the MLP output gets `+ delta(act)` from `hook`.
    fn last_logits(&self, ids: &[u32], l_adapt: usize, hook: &mut dyn FnMut(&[f32]) -> Option<Vec<f32>>) -> Vec<f32> {
        let m = ids.len();
        let seg = [(0, m)];
        let mut h: Vec<f32> = ids
            .iter()
            .flat_map(|&id| self.embed[id as usize * QWEN35_D_MODEL..(id as usize + 1) * QWEN35_D_MODEL].iter().copied())
            .collect();
        for (li, layer) in self.layers.iter().enumerate() {
            if li == l_adapt {
                let h1 = layer.forward_mixer(&h, &seg);
                let act = layer.mlp_act(&h1);
                let y = layer.down(&act);
                let d = hook(&act);
                h = h1.iter().zip(&y).enumerate().map(|(i, (a, b))| a + b + d.as_ref().map_or(0.0, |d| d[i])).collect();
            } else {
                h = layer.forward_full(&h, &seg);
            }
        }
        let last = &h[(m - 1) * QWEN35_D_MODEL..m * QWEN35_D_MODEL];
        proj_f32_rm(&rmsnorm_zero_centred(last, &self.final_norm, QWEN35_D_MODEL), 1, &self.embed, QWEN35_VOCAB, QWEN35_D_MODEL)
    }
}

fn main() -> Result<(), String> {
    set_num_threads(0);
    let args: Vec<String> = std::env::args().collect();
    let (l_adapt, r, steps) = (arg(&args, "--layer", 12), arg(&args, "--r", 32), arg(&args, "--steps", 8));
    let mode = match args.iter().position(|a| a == "--relin").map_or("hybrid", |i| args[i + 1].as_str()) {
        "hybrid" => RelinMode::HybridR2,
        "galois" => RelinMode::GaloisBsgs,
        other => return Err(format!("unknown --relin {other}")),
    };
    let json = args.iter().position(|a| a == "--json").map(|i| args[i + 1].clone());
    let snap = snapshot_dir_from_env().or_else(discover_hf_cache_snapshot).ok_or("Qwen3.5-0.8B-Base snapshot not found")?;
    let tok = QwenBpeTokenizer::from_file(&Path::new(&snap).join(QWEN35_TOKENIZER))?;
    let shard = SafetensorsShard::open(&Path::new(&snap).join(QWEN35_SAFETENSORS))?;
    let model = Model {
        layers: (0..24).map(|l| ClearLayer::load(&shard, l)).collect::<Result<_, _>>()?,
        embed: shard.read_f32(EMBED_TENSOR)?.1,
        final_norm: shard.read_f32(FINAL_NORM_TENSOR)?.1,
    };
    println!("Qwen3.5-0.8B-Base | adapter on layers.{l_adapt}.mlp.down_proj, r = {r} | {mode:?} | threads = {}", num_threads());

    // Client: adapter, with `alpha` set on public calibration text so that `|delta| ~ 0.5 |down|` there.
    let mut adapter = Adapter::sample(r, 0x5eed_a11e_0f_c11e);
    let calib = tok.encode("Public calibration sentence for the adapter scale.")?;
    let mut calib_ratio = 0.0;
    model.last_logits(&calib, l_adapt, &mut |act| {
        let y = model.layers[l_adapt].down(act);
        let d = adapter.delta_f32(act);
        let n = |v: &[f32]| v.iter().map(|x| (*x as f64).powi(2)).sum::<f64>().sqrt();
        calib_ratio = n(&d) / n(&y);
        None
    });
    adapter.alpha = (0.5 / calib_ratio) as f32;
    println!("adapter alpha = {:.4e} (|delta| / |down| = 0.5 on calibration text)", adapter.alpha);

    // Client key generation and adapter install, per plaintext prime.
    let ring = C127Ring::new(512);
    let seeds = SeedSource::OsEntropy;
    let sh_adapter = LoraShape::new(ring.n, 1, QWEN35_D_FF, r, QWEN35_D_MODEL);
    let t0 = Instant::now();
    let parties: Vec<PrimeParty> = T_PRIMES
        .iter()
        .map(|&t| {
            let fhe = C127CtCt::keygen(&ring, t, mode, &seeds);
            let ct_a = fhe.encrypt(&fhe.encode_a(&adapter.a, &sh_adapter), sh_adapter.k1, &seeds);
            let ct_b = fhe.encrypt(&fhe.encode_b(&adapter.b, &sh_adapter), r, &seeds);
            PrimeParty { fhe, ct_a, ct_b }
        })
        .collect();
    let setup_ms = ms(t0);
    let ksk_bytes: usize = parties.iter().map(|p| { let (a, b, c) = p.fhe.keys.bytes(&ring); a + b + c }).sum();
    let adapter_bytes: usize = parties.iter().map(|p| p.ct_a.wire_bytes(&ring) + p.ct_b.wire_bytes(&ring)).sum();
    println!("setup (keygen + adapter encryption, 2 primes): {setup_ms:.0} ms | keys {ksk_bytes} B | ct(A)+ct(B) {adapter_bytes} B");

    // Encrypted adapter on `rows` new rows: returns the dequantized delta and the cost; asserts exactness.
    let mut tooth_done = false;
    let mut encrypted_delta = |act_rows: &[f32], cost: &mut StepCost| -> Vec<f32> {
        let m = act_rows.len() / QWEN35_D_FF;
        assert!(m <= ring.n, "chunking above n rows is not implemented");
        let sh = LoraShape::new(ring.n, m, QWEN35_D_FF, r, QWEN35_D_MODEL);
        let t0 = Instant::now();
        let (xq, xs) = quantize_rows(act_rows);
        let cts: Vec<RVecCt> = parties.iter().map(|p| p.fhe.encrypt(&p.fhe.encode_x(&xq, &sh), sh.k1, &seeds)).collect();
        cost.client_quant_enc_ms += ms(t0);
        cost.upload_bytes += cts.iter().map(|c| c.wire_bytes(&ring)).sum::<usize>();
        let mut wires = Vec::new();
        for (p, ct) in parties.iter().zip(&cts) {
            let t0 = Instant::now();
            let out = p.fhe.lora_forward(ct, &p.ct_a, &p.ct_b, &sh);
            let w = out.to_wire();
            cost.server_ms += ms(t0);
            cost.download_bytes += w.len();
            wires.push(w);
        }
        let t0 = Instant::now();
        let per_t: Vec<Vec<i64>> = parties
            .iter()
            .zip(&wires)
            .map(|(p, w)| {
                let out = OutCt::from_wire(w, ring.r2len()).expect("well-formed output");
                let (slots, _) = p.fhe.decrypt_out(&out);
                p.fhe.decode_out(&slots, &sh)
            })
            .collect();
        let got = crt_t(&per_t[0], &per_t[1]);
        cost.client_dec_ms += ms(t0);
        cost.rows += m;
        let want = exact_xab(&xq, &adapter);
        let mism = got.iter().zip(&want).filter(|(g, w)| g != w).count();
        assert_eq!(mism, 0, "encrypted adapter output differs from X_q A B in {mism} entries");
        if !tooth_done {
            tooth_done = true;
            // #tooth: a changed output coefficient, a wrong secret key, a tampered `ct(A)`.
            let p = &parties[0];
            let honest = &per_t[0];
            let mut bad = OutCt::from_wire(&wires[0], ring.r2len()).unwrap();
            bad.d[1][11] = (bad.d[1][11] + (1 << 20)) % dark_pouw::c127_ctct_lora::Q_OUT;
            let (s, _) = p.fhe.decrypt_out(&bad);
            assert_ne!(&p.fhe.decode_out(&s, &sh), honest, "tampered output accepted");
            let other = C127CtCt::keygen(&ring, T_PRIMES[0], mode, &seeds);
            let (s, _) = other.decrypt_out(&OutCt::from_wire(&wires[0], ring.r2len()).unwrap());
            assert_ne!(&other.decode_out(&s, &sh), honest, "wrong key accepted");
            let mut ct_a_bad = RVecCt { k: p.ct_a.k, b: p.ct_a.b.clone(), a: p.ct_a.a.clone(), seed_a: p.ct_a.seed_a };
            ct_a_bad.b[0][5] ^= 1;
            let (s, _) = p.fhe.decrypt_out(&p.fhe.lora_forward(&cts[0], &ct_a_bad, &p.ct_b, &sh));
            assert_ne!(&p.fhe.decode_out(&s, &sh), honest, "tampered ct(A) accepted");
            println!("  teeth: tampered output coefficient, wrong secret key and tampered ct(A) all change the result");
        }
        got.iter()
            .enumerate()
            .map(|(i, &v)| adapter.alpha * xs[i / QWEN35_D_MODEL] * adapter.s_a * adapter.s_b * v as f32)
            .collect()
    };

    let mut prompt_json = Vec::new();
    for &(name, prompt) in &PROMPTS {
        let ids0 = tok.encode(prompt)?;
        println!("\n[{name}] {prompt:?} ({} tokens)", ids0.len());
        let (mut ids_enc, mut ids_ref, mut ids_base) = (ids0.clone(), ids0.clone(), ids0.clone());
        let mut cache: Vec<f32> = Vec::new();
        let mut step_json = Vec::new();
        let (mut agree_ref, mut agree_base) = (0usize, 0usize);
        for step in 0..=steps {
            // Encrypted adapter: only rows without a cached delta are sent.
            let mut cost = StepCost::default();
            let t_clear = Instant::now();
            let mut server_wall = 0.0;
            let logits_enc = model.last_logits(&ids_enc, l_adapt, &mut |act| {
                let have = cache.len() / QWEN35_D_MODEL;
                let tw = Instant::now();
                let d = encrypted_delta(&act[have * QWEN35_D_FF..], &mut cost);
                server_wall += ms(tw);
                cache.extend_from_slice(&d);
                Some(cache.clone())
            });
            let clear_ms = ms(t_clear) - server_wall;
            let logits_ref = model.last_logits(&ids_ref, l_adapt, &mut |act| Some(adapter.delta_f32(act)));
            let logits_base = model.last_logits(&ids_base, l_adapt, &mut |_| None);
            let (te, tr, tb) = (top_k_indices(&logits_enc, 1)[0].0, top_k_indices(&logits_ref, 1)[0].0, top_k_indices(&logits_base, 1)[0].0);
            let cos_ref = cosine(&logits_enc, &logits_ref);
            agree_ref += usize::from(te == tr);
            agree_base += usize::from(te == tb);
            println!(
                "  step {step}: +{} rows | enc {:?} ref {:?} base {:?} | logit cos(enc, ref) {cos_ref:.6} | client {:.0}+{:.0} ms, \
                 server {:.0} ms, up {} B, down {} B | cleartext model {clear_ms:.0} ms",
                cost.rows, tok.token_text(te as u32), tok.token_text(tr as u32), tok.token_text(tb as u32),
                cost.client_quant_enc_ms, cost.client_dec_ms, cost.server_ms, cost.upload_bytes, cost.download_bytes
            );
            step_json.push(format!(
                "{{\"step\": {step}, \"rows\": {}, \"tok_enc\": {te}, \"tok_ref\": {tr}, \"tok_base\": {tb}, \"logit_cos_enc_ref\": {cos_ref:.8}, \
                 \"client_quant_enc_ms\": {:.1}, \"server_ms\": {:.1}, \"client_dec_ms\": {:.1}, \"upload_bytes\": {}, \"download_bytes\": {}, \
                 \"cleartext_model_ms\": {clear_ms:.1}, \"exact_mismatches\": 0}}",
                cost.rows, cost.client_quant_enc_ms, cost.server_ms, cost.client_dec_ms, cost.upload_bytes, cost.download_bytes
            ));
            ids_enc.push(te as u32);
            ids_ref.push(tr as u32);
            ids_base.push(tb as u32);
        }
        let text = |ids: &[u32]| ids[ids0.len()..].iter().map(|&i| tok.token_text(i)).collect::<String>();
        println!("  encrypted adapter: {:?}\n  plaintext adapter: {:?}\n  base model:        {:?}", text(&ids_enc), text(&ids_ref), text(&ids_base));
        println!("  top-1 agreement over {} steps: with plaintext adapter {agree_ref}, with base {agree_base}", steps + 1);
        prompt_json.push(format!(
            "  {{\"name\": \"{name}\", \"prompt_tokens\": {}, \"gen_enc\": {:?}, \"gen_ref\": {:?}, \"gen_base\": {:?}, \
             \"agree_ref\": {agree_ref}, \"agree_base\": {agree_base}, \"steps\": [\n    {}\n  ]}}",
            ids0.len(), &ids_enc[ids0.len()..], &ids_ref[ids0.len()..], &ids_base[ids0.len()..], step_json.join(",\n    ")
        ));
    }
    if let Some(p) = json {
        let body = format!(
            "{{\n \"what\": \"greedy generation with Qwen3.5-0.8B-Base, private INT8 rank-r LoRA on one down_proj under C127 ct x ct (adapter rows of each new token only; base model cleartext in the driver)\",\n \
             \"layer\": {l_adapt}, \"r\": {r}, \"relin_mode\": \"{mode:?}\", \"threads\": {}, \"alpha\": {:.6e},\n \
             \"setup_ms\": {setup_ms:.1}, \"ksk_bytes\": {ksk_bytes}, \"adapter_bytes\": {adapter_bytes},\n \"prompts\": [\n{}\n ]\n}}\n",
            num_threads(), adapter.alpha, prompt_json.join(",\n")
        );
        std::fs::write(&p, body).map_err(|e| e.to_string())?;
        println!("wrote {p}");
    }
    Ok(())
}
