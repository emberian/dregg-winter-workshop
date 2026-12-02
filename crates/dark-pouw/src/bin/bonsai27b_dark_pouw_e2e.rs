// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `Ternary Bonsai 2.5 27B` layer-0 SwiGLU block (`5120 -> 17408 -> 5120`) under 3-custodian `Dark-PoUW`.
//!
//! Real weights (`layer0_real.safetensors`, `embed_tokens.safetensors`), real chat-templated prompts through the
//! repository's byte-level BPE tokenizer, real embedding rows (inverse-rotated as the Bonsai runtime does).
//! The residual entering the MLP is the token embedding: the Gated-DeltaNet mixer is not evaluated here.
//!
//! Dark path per token batch `T`:
//!   client `Q20` shares -> 3PC `RMSNorm` -> local signed `H_1024` on every share -> exact rescale to integers
//!   -> 5-plane `Q5` Matrix-LWE (`d = 2048`) -> ONE stacked `[W_gate | W_up]` (`5120 x 34816`) `Dark-PoUW` job
//!   (5 planes, winning-tile proof, quotient lift, dual-prime Freivalds settlement) -> 3-custodian decryption
//!   -> 64-bucket cubic `SiLU` (batched 4-key `EvalFull`) -> 3PC product with `up` -> local `H_1024` (17 blocks)
//!   -> encrypt -> `W_down` (`17408 x 5120`) job -> decryption -> client opens `y`.
//!
//! Usage: `bonsai27b_dark_pouw_e2e [--t 40,512] [--lq 12] [--threads N] [--unstacked-at 40] [--json PATH]`
//! Model directory: `$BONSAI27B_DIR`, else `$HOME/hfhss/models/Ternary-Bonsai-2.5-27B`.

use dark_nonlin::convert::{fp61_to_z128_3pc, rescale_fp61_3pc, rescale_fp61_to_i128_3pc};
use dark_nonlin::dpf::{dpf_eval_full_batch4, dpf_eval_full_into, dpf_gen};
use dark_nonlin::field61::{fp61_add, fp61_mul};
use dark_nonlin::prg::DealerPrg;
use dark_nonlin::rmsnorm::{eval_rmsnorm_3pc, mul_fp61_3pc_with_triple, share_f64_vec_q20};
use dark_nonlin::spline3pc::{eval_quad_spline_layer_3pc, eval_spline_layer_3pc, FaultInjection, SpdzLayerContext};
use dark_nonlin::spline64::{
    eval_cubic64_spline_layer_3pc, share_u18_3pc, SplineTable64Cubic, DPF_KEY_BYTES64, ONLINE_BYTES_PER_GATE64, RING_BITS64,
};
use dark_nonlin::tables::{share_u22_3pc, share_u32_3pc, SplineTable256Quad, SplineTable4096};
use dark_nonlin::turboshake::keccak_x4_backend;
use dark_pouw::bonsai_ternary_pouw::*;
use dark_pouw::par::{num_threads, par_map, set_num_threads};
use dark_pouw::xof::{from_os_rng, SeedSource};
use hfhss_benches::qwen35_bridge::{QwenBpeTokenizer, SafetensorsShard};
use hfhss_benches::P61;
use std::path::PathBuf;
use std::time::Instant;

const D: usize = 5120;
const I: usize = 17408;
const RMS_EPS: f64 = 1e-6;
/// Public power-of-two prescale bringing residual rows into the `rsqrt` table domain.
const RMS_PRESCALE: f64 = 64.0;
const LAYER: &str = "language_model.model.layers.0.";
const SILU_CHUNK: usize = 1 << 20;
const EMBED: &str = "language_model.model.embed_tokens.";

const XHIGH: &str = "Reasoning effort is set to xhigh. Please think carefully through the task, validate key assumptions, consider plausible alternatives, and prioritize correctness, consistency, and clarity in the final answer.";
const PROMPT_SHORT: &str = "In two sentences, explain why a language model whose weights are only minus one, zero, or plus one is cheaper to run on encrypted activations than a model with sixteen-bit floating point weights.";
const PROMPT_LONG: &str = "I run a small clinic and want to use a language model to summarize patient intake notes without letting the \
model provider see the notes. A colleague suggested splitting every note between three independent custodians so that no single \
company ever holds the plaintext, and paying an untrusted GPU miner to do the heavy matrix multiplications on encrypted data. \
Please explain, step by step, how such a system could work in practice. Cover how the text would be turned into numbers, which \
parts of the network could run on the encrypted values directly and which parts need the custodians to cooperate, what the miner \
would actually see, how anyone could check that the miner did the multiplication honestly without redoing all of it, how much \
slower this would be than running the model normally, and what could go wrong if one custodian were dishonest or careless. I am \
not a cryptographer, so define every technical term the first time you use it, and give me a short checklist I can bring to a \
vendor meeting. Also explain whether a heavily quantized model, for example one whose weights are only minus one, zero, or plus \
one with a shared scale per group, would be easier or harder to protect this way, and why. Finally, tell me which numbers in a \
vendor's benchmark I should be suspicious of, such as speedups measured on toy sizes, accuracy reported only on random inputs, \
security levels that ignore how many samples one key encrypts, or end-to-end latency that leaves out the network round trips \
between the custodians. If there are tradeoffs between privacy, cost, and the quality of the summaries, lay them out in a table \
with one row per design choice and one column per concern, and say which choice you would make for a clinic with about forty \
patients a day, two staff members who are comfortable with spreadsheets but not with servers, and a budget of a few hundred \
dollars a month. Assume the notes are typed in English, average about three hundred words, and sometimes include medication \
names, dosages, and short family histories that must never leave the clinic in readable form. One more constraint: our \
internet connection is an ordinary office line, so if the custodians have to talk to each other many times per word of output, \
tell me roughly how many megabytes would cross the network for one summary and whether that is practical, and suggest what to \
ask the vendor if they claim the network cost is negligible.";
const PROMPT_CALIB: &str = "Calibration text for public activation bounds: The quick brown fox jumps over the lazy dog while a \
committee of engineers reviews quarterly budgets, renewable energy contracts, and the maintenance schedule for regional rail \
lines, then drafts a memo summarizing risks, open questions, and next steps for each department.";

fn ms_since(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

fn chat_render(system: Option<&str>, user: &str) -> String {
    let mut s = String::new();
    if let Some(sys) = system {
        s.push_str("<|im_start|>system\n");
        s.push_str(sys);
        s.push_str("<|im_end|>\n");
    }
    s.push_str("<|im_start|>user\n");
    s.push_str(user);
    s.push_str("<|im_end|>\n<|im_start|>assistant\n<think>\n");
    s
}

fn f32s(raw: &[u8]) -> Vec<f32> {
    raw.chunks_exact(4).map(|b| f32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect()
}

fn u16s(raw: &[u8]) -> Vec<u16> {
    raw.chunks_exact(2).map(|b| u16::from_le_bytes([b[0], b[1]])).collect()
}

fn u32s(raw: &[u8]) -> Vec<u32> {
    raw.chunks_exact(4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect()
}

fn signs_i8(v: &[f32]) -> Vec<i8> {
    v.iter().map(|&s| if s < 0.0 { -1 } else { 1 }).collect()
}

struct TernaryProj {
    codes: Vec<i8>,
    scales: Vec<f32>,
    signs: Vec<i8>,
    rows: usize,
    cols: usize,
}

fn load_proj(sh: &SafetensorsShard, name: &str, rows: usize, cols: usize) -> Result<TernaryProj, String> {
    let words = u32s(&sh.read_raw(&format!("{LAYER}{name}.weight"))?);
    let scales = u16s(&sh.read_raw(&format!("{LAYER}{name}.scales"))?);
    let biases = u16s(&sh.read_raw(&format!("{LAYER}{name}.biases"))?);
    let signs = signs_i8(&f32s(&sh.read_raw(&format!("{LAYER}{name}.signs"))?));
    let (codes, scales) = BonsaiPacked { rows, cols, words: &words, scales: &scales, biases: &biases }.ternary()?;
    Ok(TernaryProj { codes, scales, signs, rows, cols })
}

impl TernaryProj {
    /// Exact Bonsai `f32` weights `t * s` (row-major `rows x cols`).
    fn dense(&self) -> Vec<f32> {
        let g = self.cols / GROUP;
        par_map(self.rows, |r| {
            (0..self.cols).map(|c| self.codes[r * self.cols + c] as f32 * self.scales[r * g + c / GROUP]).collect::<Vec<f32>>()
        })
        .concat()
    }
}

/// `y = x * W^T` (`x: t x k`, `w: n x k` row-major) in `f32`, 4 rows x 1 weight row per inner step.
fn matmul_nt(x: &[f32], t: usize, w: &[f32], n: usize, k: usize) -> Vec<f32> {
    let cols = par_map(n.div_ceil(64), |cb| {
        let (n0, n1) = (cb * 64, ((cb + 1) * 64).min(n));
        let mut out = vec![0f32; t * (n1 - n0)];
        for j in n0..n1 {
            let wr = &w[j * k..(j + 1) * k];
            let mut r = 0;
            while r < t {
                let rows = (t - r).min(4);
                let mut acc = [[0f32; 8]; 4];
                for c in (0..k).step_by(8) {
                    let wv = &wr[c..c + 8];
                    for (rr, a) in acc.iter_mut().enumerate().take(rows) {
                        let xv = &x[(r + rr) * k + c..(r + rr) * k + c + 8];
                        for l in 0..8 {
                            a[l] += xv[l] * wv[l];
                        }
                    }
                }
                for (rr, a) in acc.iter().enumerate().take(rows) {
                    out[(r + rr) * (n1 - n0) + (j - n0)] = a.iter().sum();
                }
                r += rows;
            }
        }
        out
    });
    let mut y = vec![0f32; t * n];
    for (cb, blk) in cols.into_iter().enumerate() {
        let (n0, n1) = (cb * 64, ((cb + 1) * 64).min(n));
        for r in 0..t {
            y[r * n + n0..r * n + n1].copy_from_slice(&blk[r * (n1 - n0)..(r + 1) * (n1 - n0)]);
        }
    }
    y
}

fn silu(x: f32) -> f32 {
    x / (1.0 + (-x).exp())
}

struct RefOut {
    y: Vec<f32>,
    gate: Vec<f32>,
    hmid_l2: Vec<f64>,
    ms: [f64; 5], // rmsnorm, rotate, gate+up, silu*up+rotate, down
}

struct Model {
    ln_post: Vec<f32>,
    gate: TernaryProj,
    up: TernaryProj,
    down: TernaryProj,
    wg: Vec<f32>,
    wu: Vec<f32>,
    wd: Vec<f32>,
}

fn reference_forward(m: &Model, x: &[f32], t: usize) -> RefOut {
    let mut ms = [0f64; 5];
    let t0 = Instant::now();
    let mut xn = vec![0f32; t * D];
    for r in 0..t {
        let row = &x[r * D..(r + 1) * D];
        let inv = 1.0 / ((row.iter().map(|&v| (v as f64) * (v as f64)).sum::<f64>() / D as f64 + RMS_EPS).sqrt());
        for j in 0..D {
            xn[r * D + j] = (row[j] as f64 * inv) as f32 * m.ln_post[j];
        }
    }
    ms[0] = ms_since(t0);
    let t1 = Instant::now();
    for r in 0..t {
        signed_fwht_f32(&mut xn[r * D..(r + 1) * D], &m.gate.signs, HADAMARD_BLOCK);
    }
    ms[1] = ms_since(t1);
    let t2 = Instant::now();
    let gate = matmul_nt(&xn, t, &m.wg, I, D);
    let up = matmul_nt(&xn, t, &m.wu, I, D);
    ms[2] = ms_since(t2);
    let t3 = Instant::now();
    let mut h: Vec<f32> = gate.iter().zip(&up).map(|(&g, &u)| silu(g) * u).collect();
    let hmid_l2 = (0..t).map(|r| h[r * I..(r + 1) * I].iter().map(|&v| (v as f64).powi(2)).sum::<f64>().sqrt()).collect();
    for r in 0..t {
        signed_fwht_f32(&mut h[r * I..(r + 1) * I], &m.down.signs, HADAMARD_BLOCK);
    }
    ms[3] = ms_since(t3);
    let t4 = Instant::now();
    let y = matmul_nt(&h, t, &m.wd, D, I);
    ms[4] = ms_since(t4);
    RefOut { y, gate, hmid_l2, ms }
}

fn embed_rows(sh: &SafetensorsShard, ids: &[u32]) -> Result<Vec<f32>, String> {
    let rows: Vec<usize> = ids.iter().map(|&i| i as usize).collect();
    let words = u32s(&sh.read_rows_raw(&format!("{EMBED}weight"), &rows)?);
    let scales = u16s(&sh.read_rows_raw(&format!("{EMBED}scales"), &rows)?);
    let biases = u16s(&sh.read_rows_raw(&format!("{EMBED}biases"), &rows)?);
    let signs = signs_i8(&f32s(&sh.read_raw(&format!("{EMBED}signs"))?));
    let g = D / GROUP;
    let mut out = vec![0f32; ids.len() * D];
    for r in 0..ids.len() {
        let row = &mut out[r * D..(r + 1) * D];
        for (w, &word) in words[r * D / 16..(r + 1) * D / 16].iter().enumerate() {
            for lane in 0..16 {
                let c = 16 * w + lane;
                let q = ((word >> (2 * lane)) & 3) as f32;
                row[c] = q * f16_to_f32(scales[r * g + c / GROUP]) + f16_to_f32(biases[r * g + c / GROUP]);
            }
        }
        // Inverse rotation of the embedding table: `x = signs * (H row) / sqrt(1024)`.
        let ones = vec![1i8; D];
        signed_fwht_f32(row, &ones, HADAMARD_BLOCK);
        for (v, &s) in row.iter_mut().zip(&signs) {
            if s < 0 {
                *v = -*v;
            }
        }
    }
    Ok(out)
}

fn cosine(a: &[f32], b: &[f32]) -> f64 {
    let (mut ab, mut aa, mut bb) = (0f64, 0f64, 0f64);
    for (&x, &y) in a.iter().zip(b) {
        ab += x as f64 * y as f64;
        aa += (x as f64).powi(2);
        bb += (y as f64).powi(2);
    }
    ab / (aa.sqrt() * bb.sqrt())
}

fn open_fp61(s: &[u64; 3]) -> i64 {
    let v = fp61_add(fp61_add(s[0], s[1]), s[2]);
    if v > P61 / 2 { -((P61 - v) as i64) } else { v as i64 }
}

fn bits_for(x: f64) -> u32 {
    (x.max(1.0).log2().floor() as u32) + 2
}

/// Per-custodian `Fp61` share matrix rotation: each party's `T x n` share rows get `H_1024 (signs * .)`.
fn rotate_shares(sh: &mut [[u64; 3]], t: usize, n: usize, signs: &[i8]) {
    let rows = par_map(t * 3, |rp| {
        let (r, p) = (rp / 3, rp % 3);
        let mut v: Vec<u64> = sh[r * n..(r + 1) * n].iter().map(|s| s[p]).collect();
        signed_fwht_fp61(&mut v, signs, HADAMARD_BLOCK);
        v
    });
    for (rp, v) in rows.into_iter().enumerate() {
        let (r, p) = (rp / 3, rp % 3);
        for (j, val) in v.into_iter().enumerate() {
            sh[r * n + j][p] = val;
        }
    }
}

#[derive(Default)]
struct DarkReport {
    ms: Vec<(String, f64)>,
    bytes: Vec<(String, usize)>,
    proj: Vec<Proj5Stats>,
    enc_party_ms: Vec<[f64; 3]>,
    dec_party_ms: Vec<[f64; 3]>,
    plan_gu: Option<Dec5Plan>,
    plan_d: Option<Dec5Plan>,
    x_l2_ratio_gu: f64,
    x_l2_ratio_d: f64,
    msg_util_gu: f64,
    msg_util_d: f64,
    silu_domain: (f64, f64),
    gate_out_of_domain: usize,
    shift_gu: u32,
    shift_d: u32,
}

impl DarkReport {
    fn stage(&mut self, name: &str, ms: f64) {
        self.ms.push((name.to_string(), ms));
    }
    fn wan(&mut self, name: &str, b: usize) {
        self.bytes.push((name.to_string(), b));
    }
    fn total_ms(&self) -> f64 {
        self.ms.iter().map(|(_, v)| v).sum()
    }
    fn total_bytes(&self) -> usize {
        self.bytes.iter().map(|(_, v)| v).sum()
    }
}

struct Crypto {
    key_gu: Mlwe5Key,
    key_d: Mlwe5Key,
    w_gu: IntWeight,
    w_d: IntWeight,
    planes_gu: Vec<Vec<u8>>,
    planes_d: Vec<Vec<u8>>,
    hints_gu: [Hint5; 3],
    hints_d: [Hint5; 3],
}

#[allow(clippy::too_many_arguments)]
fn dark_forward(
    m: &Model,
    c: &Crypto,
    x: &[f32],
    t: usize,
    silu_tab: &SplineTable64Cubic,
    y_over_cs_cal: f64,
    reference: &RefOut,
    epoch: u64,
) -> (Vec<f32>, DarkReport) {
    let mut rep = DarkReport::default();
    let seeds = SeedSource::OsEntropy;
    let os16 = || -> [u8; 16] { from_os_rng()[..16].try_into().unwrap() };
    let prg = DealerPrg::new(os16());
    let plan_gu = Dec5Plan::for_weight(&c.w_gu, t * c.w_gu.n);
    let plan_d = Dec5Plan::for_weight(&c.w_d, t * c.w_d.n);
    rep.plan_gu = Some(plan_gu);
    rep.plan_d = Some(plan_d);

    // 1. Client shares the residual rows (`Q20`, public prescale).
    let t0 = Instant::now();
    let client_seed = from_os_rng();
    let x_q20: Vec<Vec<[i128; 3]>> = (0..t)
        .map(|r| {
            let row: Vec<f64> = x[r * D..(r + 1) * D].iter().map(|&v| v as f64 * RMS_PRESCALE).collect();
            let mut s = client_seed.to_vec();
            s.extend_from_slice(&(r as u64).to_le_bytes());
            share_f64_vec_q20(&row, &s).expect("row inside the RMSNorm input range")
        })
        .collect();
    rep.stage("client_share", ms_since(t0));
    rep.wan("client_to_custodians_shares", 3 * t * D * 16);

    // 2. 3PC RMSNorm per row.
    let t1 = Instant::now();
    let rsqrt_tab = SplineTable4096::rsqrt_range(0.04, 16.0);
    let gamma: Vec<f64> = m.ln_post.iter().map(|&g| g as f64).collect();
    let gamma_max = gamma.iter().cloned().fold(0.0, f64::max);
    let mut rms_ctx = SpdzLayerContext::new(os16());
    let mut xn_q40 = Vec::with_capacity(t * D);
    let mut rms_bytes = 0usize;
    for row in &x_q20 {
        let out = eval_rmsnorm_3pc(row, &gamma, RMS_EPS * RMS_PRESCALE * RMS_PRESCALE, &rsqrt_tab, &mut rms_ctx).expect("rmsnorm 3pc");
        rms_bytes += 2 * out.dpf_key_bytes + 8 * out.square_openings.len() * 3;
        xn_q40.extend_from_slice(&out.y_q40);
    }
    rms_ctx.verify_layer_batch(b"bonsai27b-l0-rmsnorm").expect("rmsnorm SPDZ MAC check");
    rep.stage("rmsnorm_3pc", ms_since(t1));
    rep.wan("rmsnorm_3pc", rms_bytes);

    // 3. Local signed Hadamard on every custodian's share (0 bytes), exact rescale to integers.
    let t2 = Instant::now();
    rotate_shares(&mut xn_q40, t, D, &m.gate.signs);
    rep.stage("hadamard_gu_local", ms_since(t2));
    let t3 = Instant::now();
    // `||H (s * x_n)||_2 = 32 ||x_n||_2 <= 32 * gamma_max * sqrt(D) * (1 + 1%)` in `Q40`; pick the smallest shift
    // that keeps `||X_int||_2` (plus `sqrt(D)` of rounding) inside the message window of the stacked weight.
    let l2_q40 = 32.0 * gamma_max * (D as f64).sqrt() * 1.01 * (2f64).powi(40);
    let shift_gu = (0..40u32).find(|&s| l2_q40 / (2f64).powi(s as i32) + (D as f64).sqrt() <= plan_gu.x_l2_max).expect("window");
    rep.shift_gu = shift_gu;
    let x_int = rescale_fp61_to_i128_3pc(&xn_q40, 52, shift_gu, &prg);
    let act_gu = 32.0 * (2f64).powi(40 - shift_gu as i32);
    rep.stage("rescale_gu", ms_since(t3));
    rep.wan("rescale_gu", t * D * 3 * 16);
    {
        let opened: Vec<i64> = x_int.iter().map(|s| (s[0] + s[1] + s[2]) as i64).collect();
        let worst = (0..t).map(|r| opened[r * D..(r + 1) * D].iter().map(|&v| (v as f64).powi(2)).sum::<f64>().sqrt()).fold(0.0, f64::max);
        rep.x_l2_ratio_gu = worst / plan_gu.x_l2_max;
    }

    // 4. Encrypt once for the stacked `[gate | up]` job.
    let t4 = Instant::now();
    let (ct_gu, enc_ms) = c.key_gu.encrypt_3custodian_shares(&x_int, t, &plan_gu.jr, &seeds).expect("sample cap");
    rep.stage("encrypt_gu", ms_since(t4));
    rep.enc_party_ms.push(enc_ms);
    rep.wan("custodians_to_miner_ct_gu", ct_gu.wan_upload_bytes());

    // 5. Mine + settle the stacked job.
    let t5 = Instant::now();
    let out_gu = mine_and_settle5(&ct_gu, &c.w_gu, &c.planes_gu, epoch);
    rep.stage("miner_gu_total", ms_since(t5));
    rep.wan("miner_to_custodians_y5_gu", out_gu.stats.download_y5_bytes);
    rep.wan("public_settlement_claim_gu", out_gu.stats.settle_claim_z_bytes + out_gu.stats.proof_cbor_bytes);
    rep.proj.push(out_gu.stats.clone());

    // 6. Distributed decryption.
    let t6 = Instant::now();
    let (m_gu, dec_ms, _round_ms) = distributed_decrypt5(&ct_gu, &c.hints_gu, &out_gu.settled, &c.w_gu, &plan_gu, &seeds)
        .expect("settled token matches the ciphertext");
    rep.stage("decrypt_gu_3pc", ms_since(t6));
    rep.msg_util_gu = m_gu.iter().map(|s| open_fp61(s).unsigned_abs()).max().unwrap_or(0) as f64 / plan_gu.msg_abs_max as f64;
    rep.dec_party_ms.push(dec_ms);
    rep.wan("decrypt_gu_joint_rounding", t * c.w_gu.n * 6 * 8);

    // 7. Gate columns -> `Z_{2^18}` spline ring (exact `Fp61 -> Z_2^128`, public per-column scale, local trunc).
    let t7 = Instant::now();
    let n_gu = c.w_gu.n;
    let gate_fp: Vec<[u64; 3]> = (0..t * I).map(|idx| m_gu[(idx / I) * n_gu + idx % I]).collect();
    let msg_bits = bits_for(plan_gu.msg_abs_max as f64);
    let z = fp61_to_z128_3pc(&gate_fp, msg_bits, &prg);
    let ring_scale = (1u64 << RING_BITS64) as f64 / silu_tab.width;
    let mq: Vec<u128> = (0..I).map(|j| ((c.w_gu.col_scale[j] as f64 / act_gu) * ring_scale * (2f64).powi(32)).round() as u128).collect();
    let off = ((-silu_tab.x_min * ring_scale).round() as u128) << 32 | (1u128 << 31);
    let zr = prg.reserve((t * I) as u64);
    drop(gate_fp);
    rep.stage("convert_gate_to_ring18", ms_since(t7));
    rep.wan("convert_gate_to_ring18", t * I * 3 * 16);
    rep.silu_domain = (silu_tab.x_min, silu_tab.x_min + silu_tab.width - silu_tab.width / 64.0);
    rep.gate_out_of_domain = reference.gate.iter().filter(|&&g| (g as f64) < rep.silu_domain.0 || (g as f64) >= rep.silu_domain.1).count();

    // 8. 64-bucket cubic SiLU.
    let t8 = Instant::now();
    // Chunks of 2^20 gates, each with a fresh MAC key and its own batched Fiat-Shamir check, bound the
    // per-gate SPDZ zero-check state (three `AuthShare3` per gate) to one chunk.
    let mut silu_q54 = Vec::with_capacity(z.len());
    for (chunk_index, chunk) in z.chunks(SILU_CHUNK).enumerate() {
        let mut silu_ctx = SpdzLayerContext::new(os16());
        let draws = silu_ctx.prg().reserve(chunk.len() as u64);
        let gate_ring = par_map(chunk.len(), |j| {
            let idx = chunk_index * SILU_CHUNK + j;
            let mask = zr.words::<1>(b"bonsai/gate-ring-zmask", idx as u64)[0];
            chunk[j].scale(mq[idx % I]).add_public(off).trunc(32)
                .to_authenticated_ring(RING_BITS64 as u32, mask, &silu_ctx, &draws, j as u64)
        });
        let (ys, _views, _kb) = eval_cubic64_spline_layer_3pc(silu_tab, &gate_ring, &mut silu_ctx, &FaultInjection::default()).expect("silu");
        silu_ctx.verify_layer_batch(b"bonsai27b-l0-silu64").expect("silu SPDZ MAC check");
        silu_q54.extend_from_slice(&ys);
    }
    drop(z);
    rep.stage("silu64_cubic_3pc", ms_since(t8));
    rep.wan("silu64_dpf_keys", 2 * t * I * DPF_KEY_BYTES64);
    rep.wan("silu64_online", t * I * ONLINE_BYTES_PER_GATE64);

    // 9. `silu(g) * u` (3PC Beaver), `u` scaled per column locally.
    let t9 = Instant::now();
    let silu_q20 = rescale_fp61_3pc(&silu_q54, 58, 34, &prg);
    drop(silu_q54);
    let mu: Vec<u64> = (I..2 * I).map(|j| ((c.w_gu.col_scale[j] as f64 / act_gu) * (2f64).powi(32)).round() as u64).collect();
    let mu_max = *mu.iter().max().unwrap() as f64;
    let u_fp: Vec<[u64; 3]> = (0..t * I).map(|idx| m_gu[(idx / I) * n_gu + I + idx % I].map(|v| fp61_mul(v, mu[idx % I]))).collect();
    let u_bits = bits_for(plan_gu.msg_abs_max as f64 * mu_max);
    assert!(u_bits <= 58, "u fixed-point exceeds the exact-unwrap range");
    drop(m_gu);
    let u_q20 = rescale_fp61_3pc(&u_fp, u_bits, 12, &prg);
    drop(u_fp);
    let bv_rng = prg.reserve((t * I) as u64);
    let h_q40: Vec<[u64; 3]> = par_map(t * I, |idx| mul_fp61_3pc_with_triple(silu_q20[idx], u_q20[idx], &bv_rng.fp61::<8>(b"bonsai/silu-x-up", idx as u64)));
    let h_bits = 24 + u_bits - 12 + 1;
    assert!(h_bits <= 58);
    drop((silu_q20, u_q20));
    let mut h_q30 = rescale_fp61_3pc(&h_q40, h_bits, 10, &prg);
    drop(h_q40);
    rep.stage("silu_times_up_3pc", ms_since(t9));
    rep.wan("silu_times_up_3pc", t * I * (3 * 16 + 4 * 8 + 3 * 16 + 3 * 16));

    // 10. Local signed Hadamard on the 17408-wide shares (17 blocks), rescale with the public calibrated bound.
    let t10 = Instant::now();
    rotate_shares(&mut h_q30, t, I, &m.down.signs);
    rep.stage("hadamard_down_local", ms_since(t10));
    let t11 = Instant::now();
    // Public calibration bound on the down messages `M = y * act_d / col_scale` (not a worst-case bound: the
    // Cauchy-Schwarz window `||X||_2 ||W_n||_2` is ~sqrt(K) looser here). Smallest shift with 4x headroom.
    let shift_d = (0..40u32)
        .find(|&s| 4.0 * y_over_cs_cal * 32.0 * (2f64).powi(30 - s as i32) <= plan_d.msg_abs_max as f64)
        .expect("window");
    rep.shift_d = shift_d;
    let hd_bits = (h_bits - 10 + 11).min(58);
    let xd_int = rescale_fp61_to_i128_3pc(&h_q30, hd_bits, shift_d, &prg);
    let act_d = 32.0 * (2f64).powi(30 - shift_d as i32);
    rep.stage("rescale_down", ms_since(t11));
    rep.wan("rescale_down", t * I * 3 * 16);
    {
        let opened: Vec<i64> = xd_int.iter().map(|s| (s[0] + s[1] + s[2]) as i64).collect();
        let worst = (0..t).map(|r| opened[r * I..(r + 1) * I].iter().map(|&v| (v as f64).powi(2)).sum::<f64>().sqrt()).fold(0.0, f64::max);
        rep.x_l2_ratio_d = worst / plan_d.x_l2_max;
    }

    // 11. Down projection.
    let t12 = Instant::now();
    let (ct_d, enc_d_ms) = c.key_d.encrypt_3custodian_shares(&xd_int, t, &plan_d.jr, &seeds).expect("sample cap");
    rep.stage("encrypt_down", ms_since(t12));
    rep.enc_party_ms.push(enc_d_ms);
    rep.wan("custodians_to_miner_ct_down", ct_d.wan_upload_bytes());
    let t13 = Instant::now();
    // The down projection's block extends the gate/up block: its sigma is derived from that block's hash.
    let out_d = mine_and_settle5_on(&ct_d, &c.w_d, &c.planes_d, Some(&out_gu.block), out_gu.block.template.coinbase);
    rep.stage("miner_down_total", ms_since(t13));
    rep.wan("miner_to_custodians_y5_down", out_d.stats.download_y5_bytes);
    rep.wan("public_settlement_claim_down", out_d.stats.settle_claim_z_bytes + out_d.stats.proof_cbor_bytes);
    rep.proj.push(out_d.stats.clone());
    let t14 = Instant::now();
    let (m_d, dec_d_ms, _) = distributed_decrypt5(&ct_d, &c.hints_d, &out_d.settled, &c.w_d, &plan_d, &seeds)
        .expect("settled token matches the ciphertext");
    rep.stage("decrypt_down_3pc", ms_since(t14));
    rep.msg_util_d = m_d.iter().map(|s| open_fp61(s).unsigned_abs()).max().unwrap_or(0) as f64 / plan_d.msg_abs_max as f64;
    rep.dec_party_ms.push(dec_d_ms);
    rep.wan("decrypt_down_joint_rounding", t * D * 6 * 8);

    // 12. Client opens the layer output.
    let t15 = Instant::now();
    let y: Vec<f32> = (0..t * D).map(|idx| (open_fp61(&m_d[idx]) as f64 * c.w_d.col_scale[idx % D] as f64 / act_d) as f32).collect();
    rep.stage("client_open", ms_since(t15));
    rep.wan("custodians_to_client_y", 3 * t * D * 8);
    (y, rep)
}

struct SiluBench {
    gates: usize,
    linear4096_ms: f64,
    quad256_ms: f64,
    cubic64_ms: f64,
    linear4096_key_bytes: usize,
    quad256_key_bytes: usize,
    cubic64_key_bytes: usize,
    cubic64_sup_err: f64,
    evalfull64_single_ns: f64,
    evalfull64_batch4_ns: f64,
}

fn silu_microbench(gates: usize) -> SiluBench {
    let xs: Vec<f64> = (0..gates).map(|i| -7.5 + 15.0 * ((i * 7919) % gates) as f64 / gates as f64).collect();
    let lin = SplineTable4096::silu();
    let quad = SplineTable256Quad::silu();
    let cub = SplineTable64Cubic::silu();
    let sh32: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u32_3pc(lin.encode_ring_u32(x), b"mb", i as u64)).collect();
    let sh22: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u22_3pc(quad.encode_ring_u22(x), b"mb", i as u64)).collect();
    let sh18: Vec<[u32; 3]> = xs.iter().enumerate().map(|(i, &x)| share_u18_3pc(cub.encode_ring(x), b"mb", i as u64)).collect();
    let f = FaultInjection::default();
    let os16 = || -> [u8; 16] { from_os_rng()[..16].try_into().unwrap() };
    let ta = Instant::now();
    let mut c1 = SpdzLayerContext::new(os16());
    let (_, _, kb1) = eval_spline_layer_3pc(&lin, &sh32, &mut c1, &f).unwrap();
    c1.verify_layer_batch(b"mb1").unwrap();
    let linear4096_ms = ms_since(ta);
    let tb = Instant::now();
    let mut c2 = SpdzLayerContext::new(os16());
    let (_, _, kb2) = eval_quad_spline_layer_3pc(&quad, &sh22, &mut c2, &f).unwrap();
    c2.verify_layer_batch(b"mb2").unwrap();
    let quad256_ms = ms_since(tb);
    let tc = Instant::now();
    let mut c3 = SpdzLayerContext::new(os16());
    let (_, _, kb3) = eval_cubic64_spline_layer_3pc(&cub, &sh18, &mut c3, &f).unwrap();
    c3.verify_layer_batch(b"mb3").unwrap();
    let cubic64_ms = ms_since(tc);
    // `EvalFull` on 64-leaf keys: 4 single calls vs one batched call (single thread).
    let keys: Vec<_> = (0..4).map(|i| dpf_gen(6, (i * 13) % 64, 1, P61, [i as u8; 16], [0x40 | i as u8; 16]).0).collect();
    let reps = 20000;
    let mut buf = [[0u64; 64]; 4];
    let ts = Instant::now();
    for _ in 0..reps {
        for (k, b) in keys.iter().zip(buf.iter_mut()) {
            dpf_eval_full_into(k, &mut b[..]);
        }
    }
    let single = ts.elapsed().as_nanos() as f64 / reps as f64;
    let tb4 = Instant::now();
    for _ in 0..reps {
        let [b0, b1, b2, b3] = &mut buf;
        dpf_eval_full_batch4([&keys[0], &keys[1], &keys[2], &keys[3]], [&mut b0[..], &mut b1[..], &mut b2[..], &mut b3[..]]);
    }
    let batch = tb4.elapsed().as_nanos() as f64 / reps as f64;
    std::hint::black_box(&buf);
    SiluBench {
        gates, linear4096_ms, quad256_ms, cubic64_ms,
        linear4096_key_bytes: kb1, quad256_key_bytes: kb2, cubic64_key_bytes: kb3,
        cubic64_sup_err: cub.sup_error(|x| x / (1.0 + (-x).exp())),
        evalfull64_single_ns: single, evalfull64_batch4_ns: batch,
    }
}

fn json_kv_f64(v: &[(String, f64)]) -> String {
    v.iter().map(|(k, x)| format!("\"{k}\": {x:.3}")).collect::<Vec<_>>().join(", ")
}

fn json_kv_usize(v: &[(String, usize)]) -> String {
    v.iter().map(|(k, x)| format!("\"{k}\": {x}")).collect::<Vec<_>>().join(", ")
}

fn proj_json(p: &Proj5Stats) -> String {
    format!(
        "{{\"label\": \"{}\", \"m_pad\": {}, \"k\": {}, \"n\": {}, \"expand_ms\": {:.3}, \"commit_ms\": {:.3}, \"noise_ms_sum\": {:.3}, \"mine_ms_sum\": {:.3}, \"denoise_ms_sum\": {:.3}, \"solve_wall_ms\": {:.3}, \"nonces\": {}, \"winners\": {}, \"prove_tile_ms\": {:.3}, \"verify_tile_ms\": {:.3}, \"proof_cbor_bytes\": {}, \"crt5_ms\": {:.3}, \"lift_ms\": {:.3}, \"settle_ms\": {:.3}, \"settle_ok\": {}}}",
        p.label, p.dims.0, p.dims.1, p.dims.2, p.expand_ms, p.commit_ms, p.noise_ms, p.mine_ms, p.denoise_ms, p.solve_wall_ms,
        p.nonces_tried, p.winners, p.prove_tile_ms, p.verify_tile_ms, p.proof_cbor_bytes, p.crt5_ms, p.lift_ms, p.settle_ms, p.settle_ok
    )
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let arg = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    let ts: Vec<usize> = arg("--t").unwrap_or_else(|| "40,512".into()).split(',').map(|s| s.trim().parse().unwrap()).collect();
    let lq: u32 = arg("--lq").map(|s| s.parse().unwrap()).unwrap_or(12);
    if let Some(n) = arg("--threads") {
        set_num_threads(n.parse().unwrap());
    }
    let unstacked_at: Option<usize> = arg("--unstacked-at").map(|s| s.parse().unwrap());
    let json_path = arg("--json");
    let dir = std::env::var("BONSAI27B_DIR").map(PathBuf::from).unwrap_or_else(|_| {
        PathBuf::from(std::env::var("HOME").unwrap_or_default()).join("hfhss/models/Ternary-Bonsai-2.5-27B")
    });
    println!("bonsai27b_dark_pouw_e2e: threads = {}, keccak_x4 = {}, lq = {lq}", num_threads(), keccak_x4_backend());

    let tl = Instant::now();
    let layer = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
    let embed = SafetensorsShard::open(&dir.join("embed_tokens.safetensors"))?;
    let tok = QwenBpeTokenizer::from_file(&dir.join("tokenizer.json"))?;
    let ln_post = f32s(&layer.read_raw(&format!("{LAYER}post_attention_layernorm.weight"))?);
    let gate = load_proj(&layer, "mlp.gate_proj", I, D)?;
    let up = load_proj(&layer, "mlp.up_proj", I, D)?;
    let down = load_proj(&layer, "mlp.down_proj", D, I)?;
    assert_eq!(gate.signs, up.signs, "gate and up must share the input rotation to be stacked");
    let (wg, wu, wd) = (gate.dense(), up.dense(), down.dense());
    let model = Model { ln_post, gate, up, down, wg, wu, wd };
    let load_ms = ms_since(tl);
    println!("loaded real layer-0 tensors in {load_ms:.0} ms");

    let long_ids = tok.encode_with_specials(&chat_render(Some(XHIGH), PROMPT_LONG))?;
    let short_ids = tok.encode_with_specials(&chat_render(None, PROMPT_SHORT))?;
    let calib_ids = tok.encode_with_specials(&chat_render(None, PROMPT_CALIB))?;
    println!("prompt tokens: short {}, long {}, calibration {}", short_ids.len(), long_ids.len(), calib_ids.len());

    // Public calibration (separate text): bounds for the down-projection input and the SiLU domain.
    let x_cal = embed_rows(&embed, &calib_ids)?;
    let ref_cal = reference_forward(&model, &x_cal, calib_ids.len());
    let hmid_cal = ref_cal.hmid_l2.iter().cloned().fold(0.0, f64::max);
    let gate_cal = ref_cal.gate.iter().fold(0f32, |a, &g| a.max(g.abs())) as f64;
    let width = [16.0, 24.0, 32.0].into_iter().find(|&w| 1.25 * gate_cal < w / 2.0 - w / 64.0).unwrap_or(32.0);
    let silu_tab = SplineTable64Cubic::silu_range(-width / 2.0, width);
    let silu_sup = silu_tab.sup_error(|x| x / (1.0 + (-x).exp()));
    println!("calibration: max ||h_mid||_2 = {hmid_cal:.2}, max |gate| = {gate_cal:.2} -> SiLU domain [{}, {}) sup err {silu_sup:.2e}", -width / 2.0, width / 2.0);

    // Integer weights, stacked [gate | up], keys and offline hints.
    let to = Instant::now();
    let wi_g = IntWeight::from_ternary("gate", &model.gate.codes, &model.gate.scales, I, D, lq);
    let wi_u = IntWeight::from_ternary("up", &model.up.codes, &model.up.scales, I, D, lq);
    let w_gu = IntWeight::hstack("gate|up", &[&wi_g, &wi_u]);
    let w_d = IntWeight::from_ternary("down", &model.down.codes, &model.down.scales, D, I, lq);
    let int_weight_ms = ms_since(to);
    let primes = primes5();
    if args.iter().any(|a| a == "--registry-only") {
        // Registry records of the real weights: min r x r block rank over the five planes and admissibility.
        for w in [&w_gu, &w_d] {
            let tr = Instant::now();
            let wt = dark_pouw::weight_binding::WeightTree::commit(w.k, w.n, TILE_R5, &primes, &w.residue_planes(&primes));
            let mr = wt.min_block_rank(&primes);
            println!(
                "registry {}: K = {} N = {} r = {} min_block_rank = {} every block passes = {} ({:.0} ms)",
                w.name, w.k, w.n, TILE_R5, mr, mr >= TILE_R5 - dark_pouw::weight_binding::RANK_SLACK, ms_since(tr)
            );
        }
        return Ok(());
    }
    let tp = Instant::now();
    let planes_gu = w_gu.residue_planes(&primes);
    let planes_d = w_d.residue_planes(&primes);
    let planes_ms = ms_since(tp);
    let tk = Instant::now();
    let key_gu = Mlwe5Key::keygen_3custodian(D, &SeedSource::OsEntropy);
    let key_d = Mlwe5Key::keygen_3custodian(I, &SeedSource::OsEntropy);
    let keygen_ms = ms_since(tk);
    let th = Instant::now();
    let hints_gu: [Hint5; 3] = std::array::from_fn(|p| Hint5::precompute(&key_gu, p, &w_gu));
    let hints_d: [Hint5; 3] = std::array::from_fn(|p| Hint5::precompute(&key_d, p, &w_d));
    let hints_ms = ms_since(th);
    let hint_bytes = hints_gu.iter().chain(&hints_d).map(Hint5::bytes).sum::<usize>();
    println!(
        "offline: int weights {int_weight_ms:.0} ms (scale-ratio rms err gu {:.4}, down {:.4}; wmax {} / {}), planes {planes_ms:.0} ms, keygen {keygen_ms:.0} ms, hints {hints_ms:.0} ms ({:.1} MB total)",
        w_gu.scale_rel_err_rms, w_d.scale_rel_err_rms, w_gu.wmax, w_d.wmax, hint_bytes as f64 / 1e6
    );
    let y_over_cs_cal = (0..ref_cal.y.len()).map(|i| (ref_cal.y[i] as f64).abs() / w_d.col_scale[i % D] as f64).fold(0.0, f64::max);
    let crypto = Crypto { key_gu, key_d, w_gu, w_d, planes_gu, planes_d, hints_gu, hints_d };

    // Cleartext references (and native timings) for every batch first, then free the dense f32 weights.
    let mut refs = Vec::new();
    for &t in &ts {
        let src = if t <= short_ids.len() { &short_ids } else { &long_ids };
        assert!(src.len() >= t, "prompt has only {} tokens < T = {t}", src.len());
        let x = embed_rows(&embed, &src[..t])?;
        let _warm = reference_forward(&model, &x, t.min(8));
        let tn = Instant::now();
        let reference = reference_forward(&model, &x, t);
        let native_ms = ms_since(tn);
        refs.push((x, reference, native_ms, std::ptr::eq(src, &short_ids)));
    }
    let mut model = model;
    model.wg = Vec::new();
    model.wu = Vec::new();
    model.wd = Vec::new();

    let mut runs_json = Vec::new();
    for (ri, (&t, (x, reference, native_ms, is_short))) in ts.iter().zip(refs).enumerate() {
        let src = if is_short { &short_ids } else { &long_ids };
        let native_gflop = 2.0 * t as f64 * (2.0 * (D * I) as f64 + (I * D) as f64) / 1e9;
        let (y_dark, rep) = dark_forward(&model, &crypto, &x, t, &silu_tab, y_over_cs_cal, &reference, 100 + 2 * ri as u64);
        let cos_y = cosine(&y_dark, &reference.y);
        let res_dark: Vec<f32> = x.iter().zip(&y_dark).map(|(a, b)| a + b).collect();
        let res_ref: Vec<f32> = x.iter().zip(&reference.y).map(|(a, b)| a + b).collect();
        let cos_res = cosine(&res_dark, &res_ref);
        let max_abs = y_dark.iter().zip(&reference.y).map(|(a, b)| (a - b).abs()).fold(0f32, f32::max);
        let dark_ms = rep.total_ms();
        println!("\n=== T = {t} ({} prompt) ===", if std::ptr::eq(src, &short_ids) { "short" } else { "long" });
        for (k, v) in &rep.ms {
            println!("  {k:<32} {v:>12.1} ms");
        }
        for p in &rep.proj {
            println!(
                "  [{}] m_pad {} k {} n {}: commit {:.0} ms, solve wall {:.0} ms (noise {:.0} / mine {:.0} / denoise {:.0} summed over planes), nonces {}, winners {}, tile prove {:.1} / verify {:.1} ms, CBOR {} B, crt5 {:.0} ms, lift {:.0} ms, settle {:.0} ms ok={}",
                p.label, p.dims.0, p.dims.1, p.dims.2, p.commit_ms, p.solve_wall_ms, p.noise_ms, p.mine_ms, p.denoise_ms, p.nonces_tried,
                p.winners, p.prove_tile_ms, p.verify_tile_ms, p.proof_cbor_bytes, p.crt5_ms, p.lift_ms, p.settle_ms, p.settle_ok
            );
        }
        let (pg, pd) = (rep.plan_gu.unwrap(), rep.plan_d.unwrap());
        println!(
            "  plans: gu Delta 2^{} fail 2^{:.1} |m| <= {} ; down Delta 2^{} fail 2^{:.1} |m| <= {} ; shifts {} / {} ; ||X||_2 / CS bound: gu {:.3}, down {:.3} ; max|M| / window: gu {:.4}, down {:.4}",
            pg.jr.delta_bits, pg.fail_log2, pg.msg_abs_max, pd.jr.delta_bits, pd.fail_log2, pd.msg_abs_max, rep.shift_gu, rep.shift_d,
            rep.x_l2_ratio_gu, rep.x_l2_ratio_d, rep.msg_util_gu, rep.msg_util_d
        );
        println!("  gate entries outside SiLU domain [{:.2}, {:.2}): {}", rep.silu_domain.0, rep.silu_domain.1, rep.gate_out_of_domain);
        println!("  native f32 {native_ms:.1} ms ({:.1} GFLOP/s) | dark {dark_ms:.1} ms | slowdown {:.1}x | WAN {:.2} MB", native_gflop / (native_ms * 1e-3), dark_ms / native_ms, rep.total_bytes() as f64 / 1e6);
        println!("  cos(y_mlp) = {cos_y:.6}, cos(x + y) = {cos_res:.8}, max |dy| = {max_abs:.4e}");

        let mut unstacked_json = String::from("null");
        if unstacked_at == Some(t) {
            // Same encrypted activation, gate and up mined and settled as two separate jobs.
            let plan_g = Dec5Plan::for_weight(&wi_g, t * I);
            let x_dummy: Vec<[i128; 3]> = vec![[0, 0, 0]; t * D];
            let (ct, _) = crypto.key_gu.encrypt_3custodian_shares(&x_dummy, t, &plan_g.jr, &SeedSource::OsEntropy).expect("cap");
            let pl_g = wi_g.residue_planes(&primes);
            let pl_u = wi_u.residue_planes(&primes);
            let tu = Instant::now();
            let og = mine_and_settle5(&ct, &wi_g, &pl_g, 900);
            let ou = mine_and_settle5(&ct, &wi_u, &pl_u, 901);
            let sep_ms = ms_since(tu);
            let ts2 = Instant::now();
            let os = mine_and_settle5(&ct, &crypto.w_gu, &crypto.planes_gu, 902);
            let stk_ms = ms_since(ts2);
            println!("  stacking: separate gate+up jobs {sep_ms:.0} ms vs stacked {stk_ms:.0} ms ({:.2}x)", sep_ms / stk_ms);
            unstacked_json = format!("{{\"separate_ms\": {sep_ms:.3}, \"stacked_ms\": {stk_ms:.3}, \"separate\": [{}, {}], \"stacked\": {}}}", proj_json(&og.stats), proj_json(&ou.stats), proj_json(&os.stats));
        }
        runs_json.push(format!(
            "{{\"t\": {t}, \"prompt\": \"{}\", \"native_f32_ms\": {native_ms:.3}, \"native_f32_stage_ms\": [{:.3}, {:.3}, {:.3}, {:.3}, {:.3}], \"native_gflops\": {:.3}, \"dark_total_ms\": {dark_ms:.3}, \"slowdown\": {:.3}, \"stage_ms\": {{{}}}, \"wan_bytes\": {{{}}}, \"wan_total_bytes\": {}, \"projections\": [{}], \"encrypt_custodian_ms\": {:?}, \"decrypt_custodian_ms\": {:?}, \"cos_mlp_out\": {cos_y:.8}, \"cos_residual_out\": {cos_res:.10}, \"max_abs_err\": {max_abs:.6e}, \"plan_gu\": {{\"delta_bits\": {}, \"fail_log2\": {:.2}, \"msg_abs_max\": {}, \"x_l2_max\": {:.1}}}, \"plan_down\": {{\"delta_bits\": {}, \"fail_log2\": {:.2}, \"msg_abs_max\": {}, \"x_l2_max\": {:.1}}}, \"act_shift_gu\": {}, \"act_shift_down\": {}, \"x_l2_over_bound_gu\": {:.4}, \"x_l2_over_bound_down\": {:.4}, \"msg_over_window_gu\": {:.5}, \"msg_over_window_down\": {:.5}, \"gate_out_of_silu_domain\": {}, \"unstacked_comparison\": {unstacked_json}}}",
            if std::ptr::eq(src, &short_ids) { "short" } else { "long" },
            reference.ms[0], reference.ms[1], reference.ms[2], reference.ms[3], reference.ms[4],
            native_gflop / (native_ms * 1e-3), dark_ms / native_ms, json_kv_f64(&rep.ms), json_kv_usize(&rep.bytes), rep.total_bytes(),
            rep.proj.iter().map(proj_json).collect::<Vec<_>>().join(", "), rep.enc_party_ms, rep.dec_party_ms,
            pg.jr.delta_bits, pg.fail_log2, pg.msg_abs_max, pg.x_l2_max, pd.jr.delta_bits, pd.fail_log2, pd.msg_abs_max, pd.x_l2_max,
            rep.shift_gu, rep.shift_d, rep.x_l2_ratio_gu, rep.x_l2_ratio_d, rep.msg_util_gu, rep.msg_util_d, rep.gate_out_of_domain
        ));
    }

    let sb = silu_microbench(arg("--silu-gates").map(|s| s.parse().unwrap()).unwrap_or(65536));
    println!(
        "\nSiLU layer ({} gates): linear-4096 {:.0} ms ({} B keys) | quad-256 {:.0} ms ({} B) | cubic-64 {:.0} ms ({} B, sup err {:.2e}); EvalFull(64 leaves) x4 single {:.0} ns vs batch4 {:.0} ns",
        sb.gates, sb.linear4096_ms, sb.linear4096_key_bytes, sb.quad256_ms, sb.quad256_key_bytes, sb.cubic64_ms, sb.cubic64_key_bytes,
        sb.cubic64_sup_err, sb.evalfull64_single_ns, sb.evalfull64_batch4_ns
    );

    if let Some(path) = json_path {
        let w = &crypto.w_gu;
        let json = format!(
            "{{\n  \"model\": \"prism-ml/Ternary-Bonsai-2.5-27B-mlx-2bit\",\n  \"layer\": 0,\n  \"block\": \"SwiGLU MLP 5120 -> 17408 -> 5120 (residual input = token embedding; Gated-DeltaNet mixer not evaluated)\",\n  \"threads\": {},\n  \"keccak_x4_backend\": \"{}\",\n  \"primes\": {:?},\n  \"q5\": {Q5},\n  \"d_lwe\": {D_LWE5},\n  \"sample_cap\": {SAMPLE_CAP5},\n  \"lq\": {lq},\n  \"weights\": {{\"gate_up_stacked\": [{}, {}], \"down\": [{}, {}], \"wmax_gu\": {}, \"wmax_down\": {}, \"col_l2sq_max_gu\": {}, \"col_l2sq_max_down\": {}, \"scale_ratio_rms_err_gu\": {:.6}, \"scale_ratio_rms_err_down\": {:.6}}},\n  \"offline_ms\": {{\"load\": {load_ms:.1}, \"int_weights\": {int_weight_ms:.1}, \"planes\": {planes_ms:.1}, \"keygen\": {keygen_ms:.1}, \"hints\": {hints_ms:.1}}},\n  \"hint_bytes\": {hint_bytes},\n  \"calibration\": {{\"tokens\": {}, \"max_hmid_l2\": {hmid_cal:.4}, \"max_abs_y_down_over_col_scale\": {y_over_cs_cal:.4}, \"max_abs_gate\": {gate_cal:.4}, \"silu_domain\": [{}, {}], \"silu_sup_err\": {silu_sup:.4e}}},\n  \"runs\": [\n    {}\n  ],\n  \"silu_microbench\": {{\"gates\": {}, \"linear4096_ms\": {:.3}, \"quad256_ms\": {:.3}, \"cubic64_ms\": {:.3}, \"linear4096_key_bytes\": {}, \"quad256_key_bytes\": {}, \"cubic64_key_bytes\": {}, \"cubic64_sup_err\": {:.4e}, \"evalfull64_4x_single_ns\": {:.1}, \"evalfull64_batch4_ns\": {:.1}}}\n}}\n",
            num_threads(), keccak_x4_backend(), PRIMES5, w.k, w.n, crypto.w_d.k, crypto.w_d.n, w.wmax, crypto.w_d.wmax, w.col_l2sq_max,
            crypto.w_d.col_l2sq_max, w.scale_rel_err_rms, crypto.w_d.scale_rel_err_rms, calib_ids.len(), -width / 2.0, width / 2.0,
            runs_json.join(",\n    "), sb.gates, sb.linear4096_ms, sb.quad256_ms, sb.cubic64_ms, sb.linear4096_key_bytes,
            sb.quad256_key_bytes, sb.cubic64_key_bytes, sb.cubic64_sup_err, sb.evalfull64_single_ns, sb.evalfull64_batch4_ns
        );
        std::fs::write(&path, json).map_err(|e| format!("write {path}: {e}"))?;
        println!("wrote {path}");
    }
    Ok(())
}
