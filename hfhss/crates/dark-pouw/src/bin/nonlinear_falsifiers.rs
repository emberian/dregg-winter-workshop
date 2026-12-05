// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Cleartext falsifiers (no cryptography) for two proposed changes to the dark forward pass.
//!
//! `--mode lut`: the wrap-free faithful-LUT SwiGLU. Each MLP is evaluated four ways:
//!
//! * `ref`: the `f32` model;
//! * `int8`: the MLP input `x = RMSNorm(h)` quantized to `int8` at a static per-layer scale from a separate
//!   calibration text (`s_x = max|x| / 127`, clamped), integer weights (Qwen: `int8` per output channel; Bonsai: the
//!   `IntWeight` the dark path uses, `lq = 12`), exact integer `g = x W_g`, `u = x W_u`, then `silu(g) u` in `f32`;
//! * `lut{63,511}/{2049,4097}b`: as `int8`, but `silu(g)` comes from the table of the proposed gate. Per column `j`,
//!   the public scale `2^c_j` is the largest with `128 ||W_g[:, j]||_1 2^c_j < 2^30`, so `g' = g 2^c_j + 2^30` is in
//!   `[0, 2^31)` for every `int8` input. With bucket shift `s` (20 for 2,049 buckets, 19 for 4,097) the index is
//!   `floor(g' / 2^s)` plus the carry of `(g' mod 2^s) + (r mod 2^s)` for a uniform mask `r`, the
//!   `floor(g_hat / 2^s) - floor(r / 2^s)` the masked opening yields after a no-wrap test. The retry on a wrapped
//!   opening (probability about `2^-30`) is not modelled. Shift 20 is the gate of `dark-nonlin/src/wrapfree_lut.rs`
//!   and `lean/Hfhss/WrapFreeLut.lean` (12-bit DPF domain, mask split `2^20 / 2^12`); shift 19 needs a 13-bit domain
//!   and the split `2^19 / 2^13`, which neither file implements. Entry `b` is `silu` at `g' = b 2^s`, quantized to
//!   `[-63, 63]` or `[-511, 511]` at a static per-layer output scale (calibration max of `|silu(g)|`, clamped), and
//!   multiplies the exact `u`.
//!
//!   Inputs above the calibration range are clamped and counted (`x_clamped`). In the protocol each one is a
//!   range-check abort, so the accuracy of a configuration with `x_clamped > 0` is not reachable as reported: only
//!   the headroom-2 rows (`x_clamped = 0`) describe runs the protocol completes. Bonsai layer 0 runs the MLP on token
//!   embeddings (the shard has no mixer weights evaluated here); Qwen runs the real mixers.
//!
//!   Qwen3.5-0.8B (all 24 MLPs replaced): teacher-forced next-token agreement with `ref` and perplexity on held-out
//!   passages. Bonsai 27B layer 0 (the only layer in the shard): cosine and relative error of the MLP output against
//!   `ref` on real token embeddings.
//!
//! `--mode picard` (Qwen; the dark-picard lane owns this question now and runs its own harness): Jacobi/Picard iteration over the layer trajectory `H = (h_1..h_24)`,
//! `H^(k+1)_l = layer_l(H^(k)_{l-1})` for all `l` at once, against the sequential forward. Cold start: every layer
//! initialized to the embeddings. Warm start: the previous token's trajectory for the old rows (which are already
//! exact, by causality) and the previous row's states for the new row. Anderson acceleration (`m = 4`) on the
//! warm-started new row. For each greedy step it reports the first iteration from which the last-row argmax equals
//! the sequential greedy token at every later iteration, and the iteration at which the trajectory is exact.
//!
//! Usage: `nonlinear_falsifiers --mode lut --model qwen|bonsai [--threads N] [--json PATH]`,
//! `nonlinear_falsifiers --mode picard [--prompts 2] [--tokens 6] [--threads N] [--json PATH]`.
//! Qwen from `QWEN35_SNAPSHOT_DIR` or the HF cache; Bonsai from `BONSAI27B_DIR`.

use dark_pouw::bonsai_ternary_pouw::{f16_to_f32, signed_fwht_f32, BonsaiPacked, IntWeight, GROUP, HADAMARD_BLOCK};
use dark_pouw::limb_gemm::{gemm_at_w, transpose};
use dark_pouw::par::{num_threads, par_map, set_num_threads};
use dark_pouw::qwen35_clear::{proj_f32_rm, rmsnorm_zero_centred, silu, ClearLayer, EMBED_TENSOR, FINAL_NORM_TENSOR};
use hfhss_benches::qwen35_bridge::{
    discover_hf_cache_snapshot, snapshot_dir_from_env, QwenBpeTokenizer, SafetensorsShard, QWEN35_D_FF, QWEN35_D_MODEL,
    QWEN35_SAFETENSORS, QWEN35_TOKENIZER, QWEN35_VOCAB,
};
use std::path::{Path, PathBuf};
use std::time::Instant;

const CALIB_TEXT: &str = "The committee reviewed the quarterly budget, the maintenance schedule for the regional rail \
lines, and three proposals for renewable energy contracts. After a long discussion about costs and risks, it asked \
each department to write a short memo listing open questions, expected savings, and the next steps it would take \
before the end of the year. Several members noted that the weather had delayed construction twice.";

const EVAL_TEXTS: [&str; 10] = [
    "A river begins as rain that falls on high ground. The water gathers in small streams, which join to form larger \
ones, and the larger streams carry sand and stones down toward the valley. Over thousands of years the moving water \
cuts a channel into the rock, and the shape of the valley records how much water has passed through it.",
    "To bake bread, mix flour, water, salt and yeast, then knead the dough until it is smooth and elastic. Let it rise \
in a warm place for about an hour, shape it into a loaf, and let it rise again. Bake it in a hot oven until the crust \
is brown and the loaf sounds hollow when you tap the bottom.",
    "def fibonacci(n):\n    \"\"\"Return the n-th Fibonacci number using iteration.\"\"\"\n    a, b = 0, 1\n    for _ in range(n):\n        a, b = b, a + b\n    return a\n\n\nprint([fibonacci(i) for i in range(10)])\n",
    "The library opens at nine in the morning and closes at six in the evening on weekdays. On Saturdays it opens at \
ten and closes at four, and it is closed on Sundays and public holidays. Members may borrow up to eight books at a \
time for three weeks, and they can renew a loan twice unless another member has reserved the book.",
    "Photosynthesis takes place mainly in the leaves of a plant. Chlorophyll absorbs light, mostly in the red and \
blue parts of the spectrum, and the plant uses that energy to turn carbon dioxide and water into sugar, releasing \
oxygen as a by-product. The sugar is used for growth or stored as starch in roots, seeds and stems.",
    "When the train left the station, Maria realized she had forgotten her umbrella on the bench. She looked out of \
the window at the grey sky and sighed. By the time they reached the coast it was raining hard, and she had to run \
from the platform to the small cafe across the street, where an old man was reading a newspaper by the door.",
    "SELECT customer_id, COUNT(*) AS orders, SUM(total) AS revenue\nFROM orders\nWHERE created_at >= '2024-01-01'\nGROUP BY customer_id\nHAVING COUNT(*) > 3\nORDER BY revenue DESC\nLIMIT 20;\n",
    "The bridge was designed to carry both road and rail traffic. Its main span is supported by two steel towers, \
and the deck hangs from cables that are anchored in concrete blocks on each bank. Engineers inspect the cables \
every year, measuring corrosion and tension, and replace sections when the measurements cross a safety limit.",
    "Prime numbers have exactly two divisors: one and themselves. The first few are two, three, five, seven, eleven \
and thirteen. Euclid proved that there are infinitely many of them: if there were only finitely many, multiplying \
them all together and adding one would give a number that none of them divides.",
    "Before the meeting, please read the attached report and note any figures that look wrong. We will discuss the \
budget first, then the hiring plan for the spring, and finally the schedule for moving the office. If you cannot \
attend, send your comments by email before Thursday so that we can include them in the minutes.",
];

const PICARD_PROMPTS: [&str; 3] = [
    "The capital of France is Paris, and the capital of Italy is",
    "def add(a, b):\n    return a +",
    "Water boils at one hundred degrees Celsius at sea level, but on a high mountain it boils at a",
];

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Variant {
    Ref,
    Int8,
    /// `(output bound, bucket shift)`: entries in `[-bound, bound]`, buckets of `2^shift` in `g'`
    /// (`2^(31 - shift) + 1` buckets).
    Lut(i32, u32),
}

impl Variant {
    fn name(&self) -> String {
        match self {
            Variant::Ref => "ref".into(),
            Variant::Int8 => "int8".into(),
            Variant::Lut(m, sh) => format!("lut{m}/{}b", (1u64 << (31 - sh)) + 1),
        }
    }
}

/// Per-matrix integer gate/up weights in the `gemm_at_w` layout (`K x N` input-major) with per-column real scales,
/// and the per-column `L1` norms of the gate weight.
struct IntMlp {
    k: usize,
    n: usize,
    wg: Vec<i8>,
    sg: Vec<f32>,
    wu: Vec<i8>,
    su: Vec<f32>,
    g_l1: Vec<u64>,
}

impl IntMlp {
    fn new(k: usize, n: usize, wg: Vec<i8>, sg: Vec<f32>, wu: Vec<i8>, su: Vec<f32>) -> Self {
        let g_l1 = par_map(n, |j| (0..k).map(|kk| wg[kk * n + j].unsigned_abs() as u64).sum());
        Self { k, n, wg, sg, wu, su, g_l1 }
    }
}

/// Per-output-channel symmetric `int8` of a row-major `n x k` matrix, returned input-major `k x n`.
fn quantize_rows_int8(w_rm: &[f32], n: usize, k: usize) -> (Vec<i8>, Vec<f32>) {
    let rows: Vec<(Vec<i8>, f32)> = par_map(n, |j| {
        let r = &w_rm[j * k..(j + 1) * k];
        let m = r.iter().fold(0f32, |a, &v| a.max(v.abs())).max(1e-30);
        let s = m / 127.0;
        (r.iter().map(|&v| (v / s).round().clamp(-127.0, 127.0) as i8).collect(), s)
    });
    let mut wt = vec![0i8; k * n];
    for (j, (r, _)) in rows.iter().enumerate() {
        for kk in 0..k {
            wt[kk * n + j] = r[kk];
        }
    }
    (wt, rows.iter().map(|r| r.1).collect())
}

#[derive(Default, Clone)]
struct LutStats {
    elements: u64,
    x_clamped: u64,
    s_clamped: u64,
    /// Sum over elements of the bucket width in real gate units, and of `|g|` (to report width / typical |g|).
    width_sum: f64,
    absg_sum: f64,
}

/// The MLP activation `silu(g) u` (`T x N`, real units) of one variant from the real MLP input `x` (`T x K`).
fn mlp_act(x: &[f32], t: usize, m: &IntMlp, s_x: f32, s_s: f32, var: Variant, rng: &mut Rng, st: &mut LutStats) -> Vec<f32> {
    let (k, n) = (m.k, m.n);
    let xq: Vec<i32> = x
        .iter()
        .map(|&v| {
            let q = (v / s_x).round();
            if q.abs() > 127.0 {
                st.x_clamped += 1;
            }
            q.clamp(-127.0, 127.0) as i32
        })
        .collect();
    let xt = transpose(&xq, t, k);
    let g: Vec<i32> = gemm_at_w(&xt, t, k, &m.wg, n);
    let u: Vec<i32> = gemm_at_w(&xt, t, k, &m.wu, n);
    let mut out = vec![0f32; t * n];
    for i in 0..t {
        for j in 0..n {
            let gi = g[i * n + j] as i64;
            let ureal = u[i * n + j] as f32 * s_x * m.su[j];
            let per_unit = s_x as f64 * m.sg[j] as f64;
            let s = match var {
                Variant::Ref => unreachable!(),
                Variant::Int8 => silu((gi as f64 * per_unit) as f32),
                Variant::Lut(omax, sh) => {
                    let bound = 128 * m.g_l1[j].max(1);
                    let mut c = 0u32;
                    while (bound << (c + 1)) < (1u64 << 30) {
                        c += 1;
                    }
                    assert!(bound << c < 1u64 << 30, "column bound {bound} exceeds 2^30");
                    let gp = ((gi << c) + (1i64 << 30)) as u64;
                    assert!(gp < 1u64 << 31);
                    let lo = (1u64 << sh) - 1;
                    let carry = ((gp & lo) + ((rng.next() >> 11) & lo)) >> sh;
                    let idx = (gp >> sh) + carry;
                    debug_assert!(idx <= 1 << (31 - sh));
                    let g_at = ((idx << sh) as f64 - (1u64 << 30) as f64) / (1u64 << c) as f64 * per_unit;
                    let q = (silu(g_at as f32) / s_s).round();
                    if q.abs() > omax as f32 {
                        st.s_clamped += 1;
                    }
                    st.width_sum += (1u64 << sh) as f64 / (1u64 << c) as f64 * per_unit;
                    st.absg_sum += (gi as f64 * per_unit).abs();
                    q.clamp(-omax as f32, omax as f32) * s_s
                }
            };
            st.elements += 1;
            out[i * n + j] = s * ureal;
        }
    }
    out
}

// ------------------------------------------------------------------------------------------------------------------
// Qwen3.5-0.8B
// ------------------------------------------------------------------------------------------------------------------

struct Qwen {
    layers: Vec<ClearLayer>,
    embed: Vec<f32>,
    final_norm: Vec<f32>,
    int: Vec<IntMlp>,
    /// `down_proj` with `int8` per-channel weights, dequantized (row-major `D x D_FF`).
    down_q: Vec<Vec<f32>>,
    tok: QwenBpeTokenizer,
}

#[derive(Clone, Default)]
struct Cal {
    s_x: Vec<f32>,
    s_s: Vec<f32>,
}

impl Qwen {
    fn load() -> Result<Self, String> {
        let snap = snapshot_dir_from_env().or_else(discover_hf_cache_snapshot).ok_or("Qwen3.5-0.8B-Base snapshot not found")?;
        let tok = QwenBpeTokenizer::from_file(&Path::new(&snap).join(QWEN35_TOKENIZER))?;
        let shard = SafetensorsShard::open(&Path::new(&snap).join(QWEN35_SAFETENSORS))?;
        let layers: Vec<ClearLayer> = (0..24).map(|l| ClearLayer::load(&shard, l)).collect::<Result<_, _>>()?;
        let mut int = Vec::new();
        let mut down_q = Vec::new();
        for l in &layers {
            let (_, gw, uw, dw) = l.mlp_weights();
            let (wg, sg) = quantize_rows_int8(gw, QWEN35_D_FF, QWEN35_D_MODEL);
            let (wu, su) = quantize_rows_int8(uw, QWEN35_D_FF, QWEN35_D_MODEL);
            int.push(IntMlp::new(QWEN35_D_MODEL, QWEN35_D_FF, wg, sg, wu, su));
            let (wd, sd) = quantize_rows_int8(dw, QWEN35_D_MODEL, QWEN35_D_FF);
            let mut deq = vec![0f32; QWEN35_D_MODEL * QWEN35_D_FF];
            for kk in 0..QWEN35_D_FF {
                for j in 0..QWEN35_D_MODEL {
                    deq[j * QWEN35_D_FF + kk] = wd[kk * QWEN35_D_MODEL + j] as f32 * sd[j];
                }
            }
            down_q.push(deq);
        }
        Ok(Self { layers, embed: shard.read_f32(EMBED_TENSOR)?.1, final_norm: shard.read_f32(FINAL_NORM_TENSOR)?.1, int, down_q, tok })
    }

    fn embed_ids(&self, ids: &[u32]) -> Vec<f32> {
        ids.iter().flat_map(|&id| self.embed[id as usize * QWEN35_D_MODEL..(id as usize + 1) * QWEN35_D_MODEL].iter().copied()).collect()
    }

    /// One layer under a variant. `rec` receives `(layer, x, silu(g) of the int8 path)` during calibration.
    #[allow(clippy::too_many_arguments)]
    fn layer(&self, li: usize, h: &[f32], seg: &[(usize, usize)], var: Variant, cal: &Cal, rng: &mut Rng, st: &mut LutStats, rec: &mut Option<&mut Vec<(f32, f32)>>) -> Vec<f32> {
        let layer = &self.layers[li];
        if var == Variant::Ref && rec.is_none() {
            return layer.forward_full(h, seg);
        }
        let h1 = layer.forward_mixer(h, seg);
        let t = h1.len() / QWEN35_D_MODEL;
        let (post_ln, ..) = layer.mlp_weights();
        let x = rmsnorm_zero_centred(&h1, post_ln, QWEN35_D_MODEL);
        let y = match var {
            Variant::Ref => {
                // Calibration of the input scale on the reference forward.
                let xm = x.iter().fold(0f32, |a, &v| a.max(v.abs()));
                if let Some(r) = rec.as_mut() {
                    r[li].0 = r[li].0.max(xm);
                }
                return layer.forward_full(h, seg);
            }
            _ => {
                let act = mlp_act(&x, t, &self.int[li], cal.s_x[li], cal.s_s.get(li).copied().unwrap_or(1.0), var, rng, st);
                if let Some(r) = rec.as_mut() {
                    // `silu(g)` magnitude for the output scale: act / u is not available, so recompute g's range.
                    let xq: Vec<i32> = x.iter().map(|&v| (v / cal.s_x[li]).round().clamp(-127.0, 127.0) as i32).collect();
                    let g: Vec<i32> = gemm_at_w(&transpose(&xq, t, QWEN35_D_MODEL), t, QWEN35_D_MODEL, &self.int[li].wg, QWEN35_D_FF);
                    let sm = g.iter().enumerate().fold(0f32, |a, (e, &gi)| a.max(silu(gi as f32 * cal.s_x[li] * self.int[li].sg[e % QWEN35_D_FF]).abs()));
                    r[li].1 = r[li].1.max(sm);
                }
                proj_f32_rm(&act, t, &self.down_q[li], QWEN35_D_MODEL, QWEN35_D_FF)
            }
        };
        h1.iter().zip(&y).map(|(a, b)| a + b).collect()
    }

    fn logits_rows(&self, h: &[f32], rows: std::ops::Range<usize>) -> Vec<f32> {
        let sel: Vec<f32> = h[rows.start * QWEN35_D_MODEL..rows.end * QWEN35_D_MODEL].to_vec();
        let n = rows.len();
        proj_f32_rm(&rmsnorm_zero_centred(&sel, &self.final_norm, QWEN35_D_MODEL), n, &self.embed, QWEN35_VOCAB, QWEN35_D_MODEL)
    }

    fn forward(&self, ids: &[u32], var: Variant, cal: &Cal, rng: &mut Rng, st: &mut LutStats, mut rec: Option<&mut Vec<(f32, f32)>>) -> Vec<f32> {
        let seg = [(0, ids.len())];
        let mut h = self.embed_ids(ids);
        for li in 0..self.layers.len() {
            h = self.layer(li, &h, &seg, var, cal, rng, st, &mut rec);
        }
        h
    }
}

fn argmax(v: &[f32]) -> usize {
    v.iter().enumerate().fold((0, f32::NEG_INFINITY), |a, (i, &x)| if x > a.1 { (i, x) } else { a }).0
}

fn log_softmax_at(v: &[f32], i: usize) -> f64 {
    let m = v.iter().fold(f32::NEG_INFINITY, |a, &x| a.max(x)) as f64;
    let s: f64 = v.iter().map(|&x| ((x as f64) - m).exp()).sum();
    v[i] as f64 - m - s.ln()
}

/// `(variant, input headroom)`: `s_x = headroom * max|x| / 127` over the calibration text. With headroom 1 an
/// evaluation input above the calibration max is clamped here; in the protocol its range check would abort.
const CONFIGS: [(Variant, f32); 7] = [
    (Variant::Ref, 1.0),
    (Variant::Int8, 1.0),
    (Variant::Int8, 2.0),
    (Variant::Lut(511, 20), 1.0),
    (Variant::Lut(511, 20), 2.0),
    (Variant::Lut(511, 19), 2.0),
    (Variant::Lut(63, 19), 2.0),
];

fn qwen_lut(json: &mut Vec<String>) -> Result<(), String> {
    let tl = Instant::now();
    let q = Qwen::load()?;
    println!("Qwen3.5-0.8B-Base loaded in {:.0} ms, threads {}", ms(tl), num_threads());
    let calib = q.tok.encode(CALIB_TEXT)?;
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    // Pass 1: input scales from the reference forward; pass 2: output scales from the int8 forward.
    let mut rec = vec![(0f32, 0f32); 24];
    q.forward(&calib, Variant::Ref, &Cal::default(), &mut rng, &mut LutStats::default(), Some(&mut rec));
    let xmax: Vec<f32> = rec.iter().map(|r| r.0).collect();
    println!("calibration ({} tokens): max|x| by layer {:?}", calib.len(), xmax.iter().map(|v| format!("{v:.3}")).collect::<Vec<_>>());
    // Output scales per headroom, from the int8 forward at that input scale.
    let cal_for = |hr: f32, rng: &mut Rng| -> (Cal, Vec<f32>) {
        let cal = Cal { s_x: xmax.iter().map(|m| hr * m / 127.0).collect(), s_s: Vec::new() };
        let mut r2 = vec![(0f32, 0f32); 24];
        q.forward(&calib, Variant::Int8, &cal, rng, &mut LutStats::default(), Some(&mut r2));
        (cal, r2.iter().map(|r| r.1).collect())
    };
    let mut ref_argmax: Vec<Vec<usize>> = Vec::new();
    for (var, hr) in CONFIGS {
        let (mut c, smax) = if var == Variant::Ref { (Cal::default(), Vec::new()) } else { cal_for(hr, &mut rng) };
        if let Variant::Lut(om, _) = var {
            c.s_s = smax.iter().map(|&m| m / om as f32).collect();
        }
        let (mut nll, mut cnt, mut agree, mut tot) = (0f64, 0usize, 0usize, 0usize);
        let mut st = LutStats::default();
        let tv = Instant::now();
        for (pi, text) in EVAL_TEXTS.iter().enumerate() {
            let ids = q.tok.encode(text)?;
            let h = q.forward(&ids, var, &c, &mut rng, &mut st, None);
            let lg = q.logits_rows(&h, 0..ids.len());
            let am: Vec<usize> = (0..ids.len()).map(|t| argmax(&lg[t * QWEN35_VOCAB..(t + 1) * QWEN35_VOCAB])).collect();
            for t in 0..ids.len() - 1 {
                nll -= log_softmax_at(&lg[t * QWEN35_VOCAB..(t + 1) * QWEN35_VOCAB], ids[t + 1] as usize);
                cnt += 1;
            }
            if var == Variant::Ref {
                ref_argmax.push(am);
            } else {
                agree += am.iter().zip(&ref_argmax[pi]).filter(|(a, b)| a == b).count();
                tot += am.len();
            }
        }
        let ppl = (nll / cnt as f64).exp();
        let agr = if tot > 0 { agree as f64 / tot as f64 } else { 1.0 };
        let width = if st.absg_sum > 0.0 { st.width_sum / st.absg_sum } else { 0.0 };
        println!(
            "qwen {:>12} headroom {hr}: ppl {ppl:8.3} over {cnt} tokens | top-1 agreement with ref {:.4} ({agree}/{tot}) | x clamped (protocol aborts) {} / s clamped {} of {} | bucket width / mean|g| {width:.3} | {:.0} ms",
            var.name(), agr, st.x_clamped, st.s_clamped, st.elements, ms(tv)
        );
        json.push(format!(
            "{{\"model\": \"qwen3.5-0.8b\", \"variant\": \"{}\", \"headroom\": {hr}, \"ppl\": {ppl:.4}, \"tokens\": {cnt}, \"top1_agreement\": {agr:.5}, \"agree\": {agree}, \"positions\": {tot}, \"x_clamped\": {}, \"s_clamped\": {}, \"elements\": {}, \"bucket_width_over_mean_abs_g\": {width:.4}}}",
            var.name(), st.x_clamped, st.s_clamped, st.elements
        ));
    }
    Ok(())
}

// ------------------------------------------------------------------------------------------------------------------
// Bonsai 27B layer 0
// ------------------------------------------------------------------------------------------------------------------

const BD: usize = 5120;
const BI: usize = 17408;
const BLAYER: &str = "language_model.model.layers.0.";
const BEMBED: &str = "language_model.model.embed_tokens.";

fn u32s(b: &[u8]) -> Vec<u32> {
    b.chunks_exact(4).map(|c| u32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect()
}
fn u16s(b: &[u8]) -> Vec<u16> {
    b.chunks_exact(2).map(|c| u16::from_le_bytes([c[0], c[1]])).collect()
}
fn f32s(b: &[u8]) -> Vec<f32> {
    b.chunks_exact(4).map(|c| f32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect()
}

struct BProj {
    codes: Vec<i8>,
    scales: Vec<f32>,
    signs: Vec<i8>,
    rows: usize,
    cols: usize,
}

impl BProj {
    fn load(sh: &SafetensorsShard, name: &str, rows: usize, cols: usize) -> Result<Self, String> {
        let rd = |s: &str| sh.read_raw(&format!("{BLAYER}{name}.{s}"));
        let (words, scales, biases) = (u32s(&rd("weight")?), u16s(&rd("scales")?), u16s(&rd("biases")?));
        let signs = f32s(&rd("signs")?).iter().map(|&s| if s < 0.0 { -1 } else { 1 }).collect();
        let (codes, scales) = BonsaiPacked { rows, cols, words: &words, scales: &scales, biases: &biases }.ternary()?;
        Ok(Self { codes, scales, signs, rows, cols })
    }
    fn dense(&self) -> Vec<f32> {
        let g = self.cols / GROUP;
        par_map(self.rows, |r| (0..self.cols).map(|c| self.codes[r * self.cols + c] as f32 * self.scales[r * g + c / GROUP]).collect::<Vec<f32>>()).concat()
    }
}

fn bonsai_embed(sh: &SafetensorsShard, ids: &[u32]) -> Result<Vec<f32>, String> {
    let rows: Vec<usize> = ids.iter().map(|&i| i as usize).collect();
    let words = u32s(&sh.read_rows_raw(&format!("{BEMBED}weight"), &rows)?);
    let scales = u16s(&sh.read_rows_raw(&format!("{BEMBED}scales"), &rows)?);
    let biases = u16s(&sh.read_rows_raw(&format!("{BEMBED}biases"), &rows)?);
    let signs: Vec<i8> = f32s(&sh.read_raw(&format!("{BEMBED}signs"))?).iter().map(|&s| if s < 0.0 { -1 } else { 1 }).collect();
    let g = BD / GROUP;
    let mut out = vec![0f32; ids.len() * BD];
    let ones = vec![1i8; BD];
    for r in 0..ids.len() {
        let row = &mut out[r * BD..(r + 1) * BD];
        for (w, &word) in words[r * BD / 16..(r + 1) * BD / 16].iter().enumerate() {
            for lane in 0..16 {
                let c = 16 * w + lane;
                let q = ((word >> (2 * lane)) & 3) as f32;
                row[c] = q * f16_to_f32(scales[r * g + c / GROUP]) + f16_to_f32(biases[r * g + c / GROUP]);
            }
        }
        signed_fwht_f32(row, &ones, HADAMARD_BLOCK);
        for (v, &s) in row.iter_mut().zip(&signs) {
            if s < 0 {
                *v = -*v;
            }
        }
    }
    Ok(out)
}

fn cos_rel(a: &[f32], b: &[f32]) -> (f64, f64) {
    let (mut ab, mut aa, mut bb, mut dd) = (0f64, 0f64, 0f64, 0f64);
    for (&x, &y) in a.iter().zip(b) {
        ab += x as f64 * y as f64;
        aa += (x as f64).powi(2);
        bb += (y as f64).powi(2);
        dd += (x as f64 - y as f64).powi(2);
    }
    (ab / (aa * bb).sqrt(), (dd / bb).sqrt())
}

fn bonsai_lut(json: &mut Vec<String>) -> Result<(), String> {
    let dir = std::env::var("BONSAI27B_DIR").map(PathBuf::from).map_err(|_| "set BONSAI27B_DIR".to_string())?;
    let sh = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
    let esh = SafetensorsShard::open(&dir.join("embed_tokens.safetensors"))?;
    let tok = QwenBpeTokenizer::from_file(&dir.join("tokenizer.json"))?;
    let ln_post = f32s(&sh.read_raw(&format!("{BLAYER}post_attention_layernorm.weight"))?);
    let (gate, up, down) = (BProj::load(&sh, "mlp.gate_proj", BI, BD)?, BProj::load(&sh, "mlp.up_proj", BI, BD)?, BProj::load(&sh, "mlp.down_proj", BD, BI)?);
    let (wg, wu, wd) = (gate.dense(), up.dense(), down.dense());
    let lq = 12;
    let ig = IntWeight::from_ternary("gate", &gate.codes, &gate.scales, BI, BD, lq);
    let iu = IntWeight::from_ternary("up", &up.codes, &up.scales, BI, BD, lq);
    let idn = IntWeight::from_ternary("down", &down.codes, &down.scales, BD, BI, lq);
    let int = IntMlp::new(BD, BI, ig.w.clone(), ig.col_scale.clone(), iu.w.clone(), iu.col_scale.clone());
    // `x = RMSNorm(h) * ln_post`, rotated into the weights' Hadamard basis.
    let norm_rot = |h: &[f32], t: usize| -> Vec<f32> {
        let mut xn = vec![0f32; t * BD];
        for r in 0..t {
            let row = &h[r * BD..(r + 1) * BD];
            let inv = 1.0 / ((row.iter().map(|&v| (v as f64).powi(2)).sum::<f64>() / BD as f64 + 1e-6).sqrt());
            for j in 0..BD {
                xn[r * BD + j] = (row[j] as f64 * inv) as f32 * ln_post[j];
            }
            signed_fwht_f32(&mut xn[r * BD..(r + 1) * BD], &gate.signs, HADAMARD_BLOCK);
        }
        xn
    };
    let down_of = |act: &[f32], t: usize, int_down: bool| -> Vec<f32> {
        let mut a = act.to_vec();
        for r in 0..t {
            signed_fwht_f32(&mut a[r * BI..(r + 1) * BI], &down.signs, HADAMARD_BLOCK);
        }
        if int_down {
            par_map(t, |r| {
                let mut y = vec![0f32; BD];
                for kk in 0..BI {
                    let av = a[r * BI + kk];
                    for (o, &w) in y.iter_mut().zip(&idn.w[kk * BD..(kk + 1) * BD]) {
                        *o += av * w as f32;
                    }
                }
                y.iter().zip(&idn.col_scale).map(|(v, s)| v * s).collect::<Vec<f32>>()
            })
            .concat()
        } else {
            proj_f32_rm(&a, t, &wd, BD, BI)
        }
    };
    let calib = tok.encode(CALIB_TEXT)?;
    let xc = norm_rot(&bonsai_embed(&esh, &calib)?, calib.len());
    let xmax = xc.iter().fold(0f32, |a, &v| a.max(v.abs()));
    let mut rng = Rng(0x2545_f491_4f6c_dd1d);
    let smax_for = |s_x: f32| -> f32 {
        let xqc: Vec<i32> = xc.iter().map(|&v| (v / s_x).round().clamp(-127.0, 127.0) as i32).collect();
        let gc: Vec<i32> = gemm_at_w(&transpose(&xqc, calib.len(), BD), calib.len(), BD, &int.wg, BI);
        gc.iter().enumerate().fold(0f32, |a, (e, &g)| a.max(silu(g as f32 * s_x * int.sg[e % BI]).abs()))
    };
    println!("bonsai layer 0: calibration {} tokens, max|x| {xmax:.4}", calib.len());
    let ids: Vec<u32> = EVAL_TEXTS.iter().map(|t| tok.encode(t)).collect::<Result<Vec<_>, _>>()?.concat();
    let t = ids.len();
    let x = norm_rot(&bonsai_embed(&esh, &ids)?, t);
    let g = proj_f32_rm(&x, t, &wg, BI, BD);
    let u = proj_f32_rm(&x, t, &wu, BI, BD);
    let act_ref: Vec<f32> = g.iter().zip(&u).map(|(&a, &b)| silu(a) * b).collect();
    let y_ref = down_of(&act_ref, t, false);
    for (var, hr) in CONFIGS.into_iter().filter(|c| c.0 != Variant::Ref) {
        let s_x = hr * xmax / 127.0;
        let s_s = match var { Variant::Lut(om, _) => smax_for(s_x) / om as f32, _ => 1.0 };
        let mut st = LutStats::default();
        let act = mlp_act(&x, t, &int, s_x, s_s, var, &mut rng, &mut st);
        let y = down_of(&act, t, true);
        let (c, rel) = cos_rel(&y, &y_ref);
        let row_cos: Vec<f64> = (0..t).map(|r| cos_rel(&y[r * BD..(r + 1) * BD], &y_ref[r * BD..(r + 1) * BD]).0).collect();
        let min_row = row_cos.iter().cloned().fold(1.0, f64::min);
        let (ca, rela) = cos_rel(&act, &act_ref);
        let width = if st.absg_sum > 0.0 { st.width_sum / st.absg_sum } else { 0.0 };
        println!(
            "bonsai {:>12} headroom {hr}: MLP output cos {c:.6} rel err {rel:.4} (min row cos {min_row:.5}) | activation cos {ca:.6} rel {rela:.4} | x clamped (protocol aborts) {} / s clamped {} of {} | bucket width / mean|g| {width:.3}",
            var.name(), st.x_clamped, st.s_clamped, st.elements
        );
        json.push(format!(
            "{{\"model\": \"bonsai27b-layer0-mlp\", \"variant\": \"{}\", \"headroom\": {hr}, \"tokens\": {t}, \"y_cos\": {c:.7}, \"y_rel_err\": {rel:.5}, \"y_min_row_cos\": {min_row:.6}, \"act_cos\": {ca:.7}, \"act_rel_err\": {rela:.5}, \"x_clamped\": {}, \"s_clamped\": {}, \"elements\": {}, \"bucket_width_over_mean_abs_g\": {width:.4}}}",
            var.name(), st.x_clamped, st.s_clamped, st.elements
        ));
    }
    Ok(())
}

// ------------------------------------------------------------------------------------------------------------------
// Picard / Anderson over the layer trajectory (Qwen)
// ------------------------------------------------------------------------------------------------------------------

/// `states[l]` = input of layer `l` (`states[0]` = embeddings, `states[24]` = final hidden), each `T x D`.
fn sequential(q: &Qwen, ids: &[u32]) -> Vec<Vec<f32>> {
    let seg = [(0, ids.len())];
    let mut s = vec![q.embed_ids(ids)];
    for l in &q.layers {
        let next = l.forward_full(s.last().unwrap(), &seg);
        s.push(next);
    }
    s
}

/// One Jacobi sweep: every layer from the previous iterate's input.
fn sweep(q: &Qwen, x: &[Vec<f32>], seg: &[(usize, usize)]) -> Vec<Vec<f32>> {
    let mut out = vec![x[0].clone()];
    let nexts = (0..q.layers.len()).map(|l| q.layers[l].forward_full(&x[l], seg)).collect::<Vec<_>>();
    out.extend(nexts);
    out
}

struct PicardOut {
    k_token: usize,
    k_exact: usize,
    k_rel1e3: usize,
}

/// Iterates `step` up to `kmax` times; `k_token` = first `k` with the last-row argmax equal to `want` at `k` and every
/// later `k` (`kmax + 1` if never), `k_exact` = first `k` with the iterate equal to `seq` (`kmax + 1` if never).
fn run_iter(q: &Qwen, seq: &[Vec<f32>], mut x: Vec<Vec<f32>>, want: usize, kmax: usize, mut step: impl FnMut(&[Vec<f32>], usize) -> Vec<Vec<f32>>) -> PicardOut {
    let t = seq[0].len() / QWEN35_D_MODEL;
    let mut tok_ok = Vec::new();
    let (mut k_exact, mut k_rel) = (kmax + 1, kmax + 1);
    let fin_norm: f64 = seq[24].iter().map(|&v| (v as f64).powi(2)).sum::<f64>().sqrt();
    for k in 1..=kmax {
        x = step(&x, k);
        let lg = q.logits_rows(&x[24], t - 1..t);
        tok_ok.push(argmax(&lg) == want);
        let diff: f64 = x[24].iter().zip(&seq[24]).map(|(&a, &b)| ((a - b) as f64).powi(2)).sum::<f64>().sqrt();
        if k_rel > kmax && diff <= 1e-3 * fin_norm {
            k_rel = k;
        }
        if x.iter().zip(seq).all(|(a, b)| a == b) {
            k_exact = k;
            break;
        }
    }
    let mut k_token = kmax + 1;
    for k in (1..=tok_ok.len()).rev() {
        if tok_ok[k - 1] {
            k_token = k;
        } else {
            break;
        }
    }
    if k_exact <= kmax && k_token > k_exact {
        k_token = k_exact;
    }
    PicardOut { k_token, k_exact, k_rel1e3: k_rel }
}

/// Anderson type-II mixing (`m` most recent residuals) on the new row's trajectory; old rows are already exact.
fn anderson(q: &Qwen, seq: &[Vec<f32>], x0: Vec<Vec<f32>>, want: usize, kmax: usize, m: usize) -> PicardOut {
    let t = seq[0].len() / QWEN35_D_MODEL;
    let seg = [(0, t)];
    let d = QWEN35_D_MODEL;
    let row = |x: &[Vec<f32>]| -> Vec<f64> { (1..=24).flat_map(|l| x[l][(t - 1) * d..t * d].iter().map(|&v| v as f64).collect::<Vec<_>>()).collect() };
    let set_row = |x: &mut Vec<Vec<f32>>, v: &[f64]| {
        for l in 1..=24 {
            for j in 0..d {
                x[l][(t - 1) * d + j] = v[(l - 1) * d + j] as f32;
            }
        }
    };
    let (mut xs, mut gs): (Vec<Vec<f64>>, Vec<Vec<f64>>) = (Vec::new(), Vec::new());
    run_iter(q, seq, x0, want, kmax, |x, _| {
        let gx = sweep(q, x, &seg);
        let (xv, gv) = (row(x), row(&gx));
        xs.push(xv);
        gs.push(gv.clone());
        if xs.len() > m + 1 {
            xs.remove(0);
            gs.remove(0);
        }
        let n = xs.len();
        if n < 2 {
            return gx;
        }
        let f: Vec<Vec<f64>> = (0..n).map(|i| gs[i].iter().zip(&xs[i]).map(|(a, b)| a - b).collect()).collect();
        // Minimize || f_n - sum_i gamma_i (f_{i+1} - f_i) || over the last n - 1 differences.
        let df: Vec<Vec<f64>> = (0..n - 1).map(|i| f[i + 1].iter().zip(&f[i]).map(|(a, b)| a - b).collect()).collect();
        let dg: Vec<Vec<f64>> = (0..n - 1).map(|i| gs[i + 1].iter().zip(&gs[i]).map(|(a, b)| a - b).collect()).collect();
        let p = n - 1;
        let mut a = vec![vec![0f64; p + 1]; p];
        for i in 0..p {
            for j in 0..p {
                a[i][j] = df[i].iter().zip(&df[j]).map(|(x, y)| x * y).sum();
            }
            a[i][i] += 1e-10 * (1.0 + a[i][i]);
            a[i][p] = df[i].iter().zip(&f[n - 1]).map(|(x, y)| x * y).sum();
        }
        for c in 0..p {
            let piv = (c..p).max_by(|&i, &j| a[i][c].abs().total_cmp(&a[j][c].abs())).unwrap();
            a.swap(c, piv);
            if a[c][c].abs() < 1e-300 {
                return gx;
            }
            for r in 0..p {
                if r != c {
                    let fct = a[r][c] / a[c][c];
                    for cc in c..=p {
                        a[r][cc] -= fct * a[c][cc];
                    }
                }
            }
        }
        let gamma: Vec<f64> = (0..p).map(|i| a[i][p] / a[i][i]).collect();
        let mut next = gs[n - 1].clone();
        for (i, gm) in gamma.iter().enumerate() {
            for (v, dv) in next.iter_mut().zip(&dg[i]) {
                *v -= gm * dv;
            }
        }
        let mut out = gx;
        set_row(&mut out, &next);
        out
    })
}

fn picard(json: &mut Vec<String>, prompts: usize, tokens: usize) -> Result<(), String> {
    let q = Qwen::load()?;
    let seg_of = |t: usize| [(0usize, t)];
    let mut all: Vec<(String, PicardOut)> = Vec::new();
    for p in PICARD_PROMPTS.iter().take(prompts) {
        let mut ids = q.tok.encode(p)?;
        let mut prev: Option<Vec<Vec<f32>>> = None;
        for step in 0..tokens {
            let t = ids.len();
            let seq = sequential(&q, &ids);
            let want = argmax(&q.logits_rows(&seq[24], t - 1..t));
            let cold: Vec<Vec<f32>> = (0..=24).map(|_| seq[0].clone()).collect();
            let seg = seg_of(t);
            let oc = run_iter(&q, &seq, cold, want, 24, |x, _| sweep(&q, x, &seg));
            let mut line = format!("prompt {:?} step {step} (T {t}, token {want}): cold k_token {} k_1e-3 {} k_exact {}", &p[..p.len().min(24)], oc.k_token, oc.k_rel1e3, oc.k_exact);
            all.push(("cold".into(), oc));
            if let Some(pv) = prev.as_ref() {
                let d = QWEN35_D_MODEL;
                let warm: Vec<Vec<f32>> = (0..=24)
                    .map(|l| {
                        if l == 0 {
                            return seq[0].clone();
                        }
                        let mut v = pv[l].clone();
                        let last = pv[l][(t - 2) * d..(t - 1) * d].to_vec();
                        v.extend_from_slice(&last);
                        v
                    })
                    .collect();
                let ow = run_iter(&q, &seq, warm.clone(), want, 24, |x, _| sweep(&q, x, &seg));
                let oa = anderson(&q, &seq, warm, want, 24, 4);
                line.push_str(&format!(
                    " | warm k_token {} k_1e-3 {} k_exact {} | anderson k_token {} k_1e-3 {}",
                    ow.k_token, ow.k_rel1e3, ow.k_exact, oa.k_token, oa.k_rel1e3
                ));
                all.push(("warm".into(), ow));
                all.push(("anderson".into(), oa));
            }
            println!("{line}");
            prev = Some(seq);
            ids.push(want as u32);
        }
    }
    for mode in ["cold", "warm", "anderson"] {
        let v: Vec<&PicardOut> = all.iter().filter(|a| a.0 == mode).map(|a| &a.1).collect();
        if v.is_empty() {
            continue;
        }
        let ks: Vec<usize> = v.iter().map(|o| o.k_token).collect();
        let kr: Vec<usize> = v.iter().map(|o| o.k_rel1e3).collect();
        let ke: Vec<usize> = v.iter().map(|o| o.k_exact).collect();
        let mean = |x: &[usize]| x.iter().sum::<usize>() as f64 / x.len() as f64;
        println!(
            "picard {mode:>8}: {} steps, k_token mean {:.2} max {} | k_1e-3 mean {:.2} max {} | k_exact mean {:.2} max {}",
            v.len(), mean(&ks), ks.iter().max().unwrap(), mean(&kr), kr.iter().max().unwrap(), mean(&ke), ke.iter().max().unwrap()
        );
        json.push(format!(
            "{{\"mode\": \"{mode}\", \"steps\": {}, \"k_token\": {ks:?}, \"k_rel_1e3\": {kr:?}, \"k_exact\": {ke:?}, \"layers\": 24, \"never\": 25}}",
            v.len()
        ));
    }
    Ok(())
}

fn main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    let arg = |name: &str| args.iter().position(|a| a == name).and_then(|i| args.get(i + 1)).cloned();
    set_num_threads(arg("--threads").map(|s| s.parse().unwrap()).unwrap_or(0));
    let mode = arg("--mode").ok_or("--mode lut|picard")?;
    let mut json = Vec::new();
    match mode.as_str() {
        "lut" => match arg("--model").as_deref() {
            Some("qwen") => qwen_lut(&mut json)?,
            Some("bonsai") => bonsai_lut(&mut json)?,
            _ => return Err("--model qwen|bonsai".into()),
        },
        "picard" => picard(&mut json, arg("--prompts").map(|s| s.parse().unwrap()).unwrap_or(2), arg("--tokens").map(|s| s.parse().unwrap()).unwrap_or(6))?,
        m => return Err(format!("unknown --mode {m}")),
    }
    if let Some(path) = arg("--json") {
        std::fs::write(&path, format!("{{\n  \"benchmark\": \"nonlinear_falsifiers\",\n  \"mode\": \"{mode}\",\n  \"results\": [\n    {}\n  ]\n}}\n", json.join(",\n    ")))
            .map_err(|e| format!("write {path}: {e}"))?;
        println!("wrote {path}");
    }
    Ok(())
}
