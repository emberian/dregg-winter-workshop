// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Cleartext falsifiers (no cryptography) for a max-free softmax in the full-attention layers of
//! `Qwen/Qwen3.5-0.8B-Base` (layers 3, 7, 11, 15, 19, 23: 8 query heads and 2 KV heads of dimension 256, `q_norm`
//! and `k_norm` RMSNorms, RoPE on 64 of the 256 dimensions, score scale `1/16`).
//!
//! A dark softmax cannot take the row maximum without a comparison tree. The proposal, as `dark_attention_3proc`
//! builds it: subtract a public constant `c_l` instead and evaluate `exp(min(s - c_l, 0))` with the protocol's
//! 2,048-bucket quadratic spline (`Shift`: the same table, built for the layer's bound `B`, domain
//! `[-(B + c), B - c]`), round each weight to `2^-frac` (the protocol's weight scale `2^-28` by default), and divide
//! by the row sum. This binary measures what that does to the model, against exact softmax:
//!
//! * **The logit bound.** After the RMSNorms `q = D_q u`, `k = D_k v` with `|u|^2, |v|^2 <= 256` (the norm divides
//!   by `sqrt(mean + eps)`) and `D = diag(1 + g)`. RoPE at positions `t, t'` contributes `R_{t'-t}`, so
//!   `s = u^T D_q R D_k v / 16` and `|s| <= 16 sigma_max(D_q R D_k)`. `D_q R D_k` is block diagonal: 2x2 blocks on
//!   the rotated pairs `(i, i + 32)`, `i < 32`, and 1x1 blocks `a_i b_i` on `i >= 64`. A 2x2 block's determinant
//!   does not depend on the angle and its Frobenius norm is affine in `cos^2`, so its largest singular value over
//!   all angles is the larger of the two endpoint values. `B_l` (`bound`) is that maximum over blocks; `crude` is
//!   `16 max|a| max|b|`. Both are public functions of the weights, valid at every position. Every observed score
//!   is checked against `B_l`; a violation fails the run.
//! * **Where the row maxima sit.** Quantiles of `B_l - max_j s_tj` (the gap): with `c_l = B_l`, a row whose gap
//!   exceeds `frac ln 2` rounds every weight to 0.
//! * **Per mode**, a full 24-layer forward with the six softmaxes replaced: perplexity on held-out text windows,
//!   top-1 agreement with the exact model, needle-in-a-haystack retrieval (teacher-forced: every answer token must be
//!   the argmax, which is what greedy decoding would emit), and per row of every replaced softmax the total
//!   variation distance to the exact softmax of the same scores, the fraction of saturated scores and the number of
//!   rows whose weights all round to 0 (their output is the zero vector, and they are counted).
//!
//! Modes (`--modes`, comma separated): `exact`; `bound` (`c_l` = the table's bound, `16 max|1 + g_q| max|1 + g_k|`, the
//! bound the protocol proves up to rounding slack); `fixed:C` (`c_l = C` for every layer); `calib` (`c_l` = the largest
//! row maximum of layer `l` on the calibration text under exact softmax). `--frac F` sets the weight rounding
//! (default 28, `dark_attention_3proc`'s `OF`). Every table input is also checked to lie inside the table's domain.
//!
//! The normalizer is computed in `f64` from the rounded weights; the run reports the smallest row sum, which sets
//! the domain a scalar reciprocal gate must cover.
//!
//! `--dump L:t:path[,...]` writes one KV head of a full-attention layer for `dark_attention_3proc --data` (`dump_layer`);
//! with `--dump-only` nothing else runs.
//!
//! `--gdn-stats` adds, for every Gated-DeltaNet layer on the first eval window under the exact model, the magnitudes
//! that fix a dark recurrent decode's fixed point (`gdn_stats`).
//!
//! Usage: `attention_falsifiers --eval A.txt[,B.txt] --haystack H.txt --calib C.txt [--tokens 8192] [--gdn-stats]
//! [--modes exact,bound,fixed:16,calib] [--frac 28] [--needles 2] [--depths 0.1,0.5,0.9] [--threads N]
//! [--json PATH]`, or `attention_falsifiers --selfcheck [--tokens 48]` (the fast path against the reference
//! `qwen35_clear` forward). Text files are reduced to ASCII (the tokenizer's domain) after any Project Gutenberg
//! header. Qwen from `QWEN35_SNAPSHOT_DIR` or the HF cache.

use dark_pouw::par::{num_threads, par_map, set_num_threads};
use dark_pouw::qwen35_clear::{forward_full_attn_mixer, proj_f32_rm, rmsnorm_zero_centred, sigmoid, silu, softplus, ClearLayer, EMBED_TENSOR, FINAL_NORM_TENSOR};
use dark_nonlin::vec_spline3pc::VecSplineTable;
use hfhss_benches::qwen35_bridge::{
    discover_hf_cache_snapshot, snapshot_dir_from_env, QwenBpeTokenizer, SafetensorsShard, QWEN35_D_FF, QWEN35_D_MODEL,
    QWEN35_SAFETENSORS, QWEN35_TOKENIZER, QWEN35_VOCAB,
};
use std::fmt::Write as _;
use std::path::Path;
use std::time::Instant;

const D: usize = QWEN35_D_MODEL;
const HQ: usize = 8;
const HK: usize = 2;
const HD: usize = 256;
const ROPE_HALF: usize = 32;
const SCALE: f32 = 0.0625;
const ATTN_LAYERS: [usize; 6] = [3, 7, 11, 15, 19, 23];

fn ms(t: Instant) -> f64 {
    t.elapsed().as_secs_f64() * 1e3
}

/// `y = x W^T` (`x`: `m x k`, `W`: `n x k` row-major), multithreaded `sgemm`.
fn proj(x: &[f32], m: usize, w: &[f32], n: usize, k: usize) -> Vec<f32> {
    assert_eq!(x.len(), m * k);
    assert_eq!(w.len(), n * k);
    let mut y = vec![0.0f32; m * n];
    // SAFETY: the slices hold m*k, n*k and m*n elements and the strides address exactly those.
    unsafe {
        matrixmultiply::sgemm(m, k, n, 1.0, x.as_ptr(), k as isize, 1, w.as_ptr(), 1, k as isize, 0.0, y.as_mut_ptr(), n as isize, 1);
    }
    y
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Mode {
    Exact,
    /// `c = B`
    Bound,
    Fixed { c: f32 },
    /// `c` = the largest row maximum of the layer on the calibration text under exact softmax
    Calib,
    /// `dark_attention_3proc`'s default: a per-row shift `c_row = m + margin` from the ReLU-tree maximum `m`, which
    /// underestimates the row maximum by at most one ReLU tick per level (taken here at its worst, the full
    /// underestimate), and the exp table `exp(x)` on `[-(2B + margin), 0]`
    RowMax,
}

impl Mode {
    fn parse(s: &str) -> Result<Self, String> {
        let p: Vec<&str> = s.split(':').collect();
        let f = |x: &str| x.parse::<f32>().map_err(|e| format!("mode {s}: {e}"));
        match p.as_slice() {
            ["exact"] => Ok(Mode::Exact),
            ["bound"] => Ok(Mode::Bound),
            ["fixed", c] => Ok(Mode::Fixed { c: f(c)? }),
            ["calib"] => Ok(Mode::Calib),
            ["rowmax"] => Ok(Mode::RowMax),
            _ => Err(format!("unknown mode {s}")),
        }
    }
    fn name(&self) -> String {
        match self {
            Mode::Exact => "exact".into(),
            Mode::Bound => "bound".into(),
            Mode::Fixed { c } => format!("fixed:{c}"),
            Mode::Calib => "calib".into(),
            Mode::RowMax => "rowmax".into(),
        }
    }
}

/// The replaced softmax of one layer, as `dark_attention_3proc` evaluates it: shift `c`, the 2,048-bucket quadratic
/// spline of `exp(min(x, 0))` built exactly as `Shape::exp_table` builds it for the layer's bound `B` (domain
/// `[-(B + c), B - c]` with two buckets to spare), evaluated at the input's ring point (bucket `b`, tick offset `dx`,
/// the same fixed-point coefficients the custodians hold), then rounded to `2^-frac`.
const NO_SHIFTS: [Option<Shift>; 6] = [None, None, None, None, None, None];

struct Shift {
    c: f64,
    table: VecSplineTable,
    frac: u32,
    /// row-maximum mode: the shift is `row max - underestimate + margin`, `c` unused
    row: Option<(f64, f64)>,
}

/// The table's error against `f`: every bucket, both window cases (bucket `b` at `dx` and, when the masked opening
/// carries, bucket `b + 1` at `dx - 2^frac_bits`), at `dx` = 0, the bucket's middle and its last tick. A sampled
/// sup, not the exhaustive one (`VecSplineTable::sup_error` scans all `2^24` ring points).
fn table_error(t: &VecSplineTable, f: impl Fn(f64) -> f64) -> f64 {
    let one = 1i64 << t.frac_bits;
    let mut e = 0.0f64;
    for b in 0..t.buckets() - 1 {
        for dx in [0, one / 2, one - 1] {
            let x = t.x_min + (b as f64 * one as f64 + dx as f64) * t.tick();
            e = e.max((t.decode(t.eval_bucket_fp61(b, dx)) - f(x)).abs());
            e = e.max((t.decode(t.eval_bucket_fp61(b + 1, dx - one)) - f(x)).abs());
        }
    }
    e
}

impl Shift {
    /// The table `Shape::exp_table` of `dark_attention_3proc` builds for bound `bound` and shift `c`.
    fn new(bound: f64, c: f64, frac: u32) -> Self {
        let (lo, hi) = (-(bound + c), bound - c);
        let mut width = 1.0f64;
        while hi - lo + 4.0 * width / 2048.0 > width {
            width *= 2.0;
        }
        let bucket = width / 2048.0;
        let x_min = ((lo - 2.0 * bucket) / bucket).floor() * bucket;
        Shift { c, table: VecSplineTable::from_fn(11, 13, 2, 46, x_min, width, |x| x.min(0.0).exp()), frac, row: None }
    }

    /// The row-maximum mode's table and margin, as `Shape::relu_table`, `row_margin` and `exp_table` build them for
    /// `n` keys: ReLU width the power of two `W` with `W / 2 >= 2B + 64 + W / 4096`, tick `W / 4096`, margin
    /// `(levels + 1)` ticks; exp on `[-(2B + margin), 0]` with two buckets to spare.
    fn rowmax(bound: f64, n: usize, frac: u32) -> Self {
        let mut w = 1.0f64;
        while w / 2.0 < 2.0 * bound + 64.0 + w / 4096.0 {
            w *= 2.0;
        }
        let tick = w / 4096.0;
        let levels = (n as f64).log2().ceil();
        let margin = (levels + 1.0) * tick;
        let (lo, hi) = (-(2.0 * bound + margin), 0.0);
        let mut width = 1.0f64;
        while hi - lo + 4.0 * width / 2048.0 > width {
            width *= 2.0;
        }
        let bucket = width / 2048.0;
        let x_min = ((lo - 2.0 * bucket) / bucket).floor() * bucket;
        Shift { c: 0.0, table: VecSplineTable::from_fn(11, 13, 2, 46, x_min, width, f64::exp), frac, row: Some((levels * tick, margin)) }
    }

    /// `(weight, saturated above, outside the table's domain)` for the shift `c`. The custodians evaluate bucket `b` at offset `dx`, or,
    /// when the masked opening's low part carries (probability `dx / 2^frac_bits` over the uniform mask), bucket
    /// `b + 1` at `dx - 2^frac_bits`; `salt` draws that case deterministically per entry.
    fn weight(&self, s: f32, c: f64, salt: u64) -> (f64, bool, bool) {
        let x = s as f64 - c;
        let t = &self.table;
        // the gate's domain stops a bucket short of the top (its last bucket's neighbour wraps to bucket 0)
        let outside = x < t.x_min || x >= t.x_min + t.width - t.width / t.buckets() as f64;
        let ring = t.encode_ring(x);
        let one = 1i64 << t.frac_bits;
        let (b, dx) = ((ring >> t.frac_bits) as usize, (ring as i64) & (one - 1));
        let mut h = salt.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ (s.to_bits() as u64);
        h ^= h >> 31;
        h = h.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        h ^= h >> 29;
        let carry = (h % one as u64) < dx as u64;
        let e = if carry { t.decode(t.eval_bucket_fp61(b + 1, dx - one)) } else { t.decode(t.eval_bucket_fp61(b, dx)) };
        let q = (e * (1u64 << self.frac) as f64).round() / (1u64 << self.frac) as f64;
        (q, x > 0.0, outside)
    }
}

/// The bound `dark_attention_3proc` computes and relies on (`Shape::bound_int`, proved by `score_in_table`): public
/// squared-norm bounds `nq = ceil((sqrt(256) max|1 + g_q| 2^11 + sqrt(256) / 2)^2)` (and `nk`), `rho` the largest
/// `c^2 + s^2` of the integer RoPE coefficients at `2^11` over positions `0..n` (and `2^22`), `T = rho ceil(sqrt(nq
/// nk))`, in units of `s` (`/ 2^48`). Must match that file's `FQ`, `FR`, `cos_sin` and `Data::nq`.
fn protocol_bound(q_norm: &[f32], k_norm: &[f32], n: usize) -> f64 {
    const F: u32 = 11;
    let nb = |g: &[f32]| -> u128 {
        let m = g.iter().fold(0.0f64, |m, &x| m.max((1.0 + x as f64).abs()));
        (16.0 * m * (1u64 << F) as f64 + 8.0).powi(2).ceil() as u128
    };
    let mut rho = 1u128 << (2 * F);
    for pos in 0..n {
        for i in 0..ROPE_HALF {
            let ang = pos as f64 / 10_000_000.0f64.powf((2 * i) as f64 / 64.0);
            let (c, s) = ((ang.cos() * (1u64 << F) as f64).round() as i128, (ang.sin() * (1u64 << F) as f64).round() as i128);
            rho = rho.max((c * c + s * s) as u128);
        }
    }
    let p = nb(q_norm) * nb(k_norm);
    let mut r = (p as f64).sqrt() as u128;
    while r * r < p {
        r += 1;
    }
    while r > 0 && (r - 1) * (r - 1) >= p {
        r -= 1;
    }
    (rho * r) as f64 / 2f64.powi(48)
}

/// Per full-attention row: statistics of the scores and of the replaced softmax.
#[derive(Clone, Copy, Default)]
struct RowStat {
    max_s: f32,
    min_s: f32,
    tv: f64,
    saturated: u32,
    outside: u32,
    sum: f64,
    dead: bool,
}

#[derive(Default, Clone)]
struct LayerStats {
    rows: Vec<RowStat>,
}

/// Public per-layer logit bound from the `q_norm` / `k_norm` gains (see the module docs): `(bound, crude)`.
fn logit_bound(q_norm: &[f32], k_norm: &[f32]) -> (f64, f64) {
    let a: Vec<f64> = q_norm.iter().map(|&g| 1.0 + g as f64).collect();
    let b: Vec<f64> = k_norm.iter().map(|&g| 1.0 + g as f64).collect();
    let mut sig = 0.0f64;
    for i in 0..ROPE_HALF {
        let (a1, a2, b1, b2) = (a[i], a[i + ROPE_HALF], b[i], b[i + ROPE_HALF]);
        let det = (a1 * a2 * b1 * b2).abs();
        for fro2 in [a1 * a1 * b1 * b1 + a2 * a2 * b2 * b2, a1 * a1 * b2 * b2 + a2 * a2 * b1 * b1] {
            let s2 = (fro2 + (fro2 * fro2 - 4.0 * det * det).max(0.0).sqrt()) / 2.0;
            sig = sig.max(s2.sqrt());
        }
    }
    for i in 2 * ROPE_HALF..HD {
        sig = sig.max((a[i] * b[i]).abs());
    }
    let amax = a.iter().fold(0.0f64, |m, x| m.max(x.abs()));
    let bmax = b.iter().fold(0.0f64, |m, x| m.max(x.abs()));
    (256.0 * SCALE as f64 * sig, 256.0 * SCALE as f64 * amax * bmax)
}

fn rope64(v: &mut [f32], pos: usize) {
    for i in 0..ROPE_HALF {
        let ang = (pos as f32) / (10_000_000.0_f64.powf((2 * i) as f64 / 64.0) as f32);
        let (c, s, x0, x1) = (ang.cos(), ang.sin(), v[i], v[i + ROPE_HALF]);
        v[i] = x0 * c - x1 * s;
        v[i + ROPE_HALF] = x1 * c + x0 * s;
    }
}

struct Model {
    layers: Vec<ClearLayer>,
    embed: Vec<f32>,
    final_norm: Vec<f32>,
}

/// One full-attention mixer `hidden + o(gate * softmax(q k^T / 16) v)` over a single segment `[0, n)`, with the
/// softmax per `shift` (`None`: exact, with the row maximum subtracted), and its row statistics.
fn attn_mixer(layer: &ClearLayer, hidden: &[f32], shift: Option<&Shift>, stats: Option<&mut LayerStats>) -> Vec<f32> {
    let ClearLayer::FullAttn { ln_w, q_w, k_w, v_w, q_norm, k_norm, o_w, .. } = layer else { panic!("not a full-attention layer") };
    let n = hidden.len() / D;
    let x1 = rmsnorm_zero_centred(hidden, ln_w, D);
    let qg = proj(&x1, n, q_w, 2 * HQ * HD, D);
    let kr = proj(&x1, n, k_w, HK * HD, D);
    let vr = proj(&x1, n, v_w, HK * HD, D);
    let qk = par_map(n, |t| {
        let qgr = &qg[t * 2 * HQ * HD..(t + 1) * 2 * HQ * HD];
        let mut q = vec![0.0f32; HQ * HD];
        for h in 0..HQ {
            let mut qn = rmsnorm_zero_centred(&qgr[h * 2 * HD..h * 2 * HD + HD], q_norm, HD);
            rope64(&mut qn, t);
            q[h * HD..(h + 1) * HD].copy_from_slice(&qn);
        }
        let mut k = vec![0.0f32; HK * HD];
        for kh in 0..HK {
            let mut kn = rmsnorm_zero_centred(&kr[t * HK * HD + kh * HD..t * HK * HD + (kh + 1) * HD], k_norm, HD);
            rope64(&mut kn, t);
            k[kh * HD..(kh + 1) * HD].copy_from_slice(&kn);
        }
        (q, k)
    });
    let rows = par_map(n * HQ, |idx| {
        let (t, h) = (idx / HQ, idx % HQ);
        let kh = h / (HQ / HK);
        let qv = &qk[t].0[h * HD..(h + 1) * HD];
        let sc: Vec<f32> = (0..=t).map(|tp| qv.iter().zip(&qk[tp].1[kh * HD..(kh + 1) * HD]).map(|(a, b)| a * b).sum::<f32>() * SCALE).collect();
        let mx = sc.iter().copied().fold(f32::NEG_INFINITY, f32::max);
        let mn = sc.iter().copied().fold(f32::INFINITY, f32::min);
        let exact: Vec<f64> = {
            let e: Vec<f64> = sc.iter().map(|&s| ((s - mx) as f64).exp()).collect();
            let z: f64 = e.iter().sum();
            e.iter().map(|x| x / z).collect()
        };
        let mut st = RowStat { max_s: mx, min_s: mn, ..Default::default() };
        let w: Vec<f64> = match shift {
            None => exact.clone(),
            Some(sh) => {
                // row-maximum mode: this row's shift, with the tree's full underestimate
                let c_row = match sh.row {
                    Some((under, margin)) => mx as f64 - under + margin,
                    None => sh.c,
                };
                let mut sum = 0.0f64;
                let raw: Vec<f64> = sc
                    .iter()
                    .enumerate()
                    .map(|(tp, &s)| {
                        let (e, above, outside) = sh.weight(s, c_row, ((idx as u64) << 20) ^ tp as u64);
                        st.saturated += above as u32;
                        st.outside += outside as u32;
                        sum += e;
                        e
                    })
                    .collect();
                st.sum = sum;
                if sum == 0.0 {
                    st.dead = true;
                    vec![0.0; raw.len()]
                } else {
                    raw.iter().map(|x| x / sum).collect()
                }
            }
        };
        st.tv = 0.5 * w.iter().zip(&exact).map(|(a, b)| (a - b).abs()).sum::<f64>();
        let mut out = vec![0.0f32; HD];
        for (tp, &wt) in w.iter().enumerate() {
            let wt = wt as f32;
            for (o, &vd) in out.iter_mut().zip(&vr[tp * HK * HD + kh * HD..tp * HK * HD + (kh + 1) * HD]) {
                *o += wt * vd;
            }
        }
        let gate = &qg[t * 2 * HQ * HD + h * 2 * HD + HD..t * 2 * HQ * HD + (h + 1) * 2 * HD];
        for (o, &g) in out.iter_mut().zip(gate) {
            *o *= sigmoid(g);
        }
        (out, st)
    });
    let mut gated = vec![0.0f32; n * HQ * HD];
    let mut rs = Vec::with_capacity(n * HQ);
    for (idx, (o, st)) in rows.into_iter().enumerate() {
        gated[idx * HD..(idx + 1) * HD].copy_from_slice(&o);
        rs.push(st);
    }
    if let Some(s) = stats {
        s.rows = rs;
    }
    let ao = proj(&gated, n, o_w, D, HQ * HD);
    hidden.iter().zip(&ao).map(|(a, b)| a + b).collect()
}

fn mlp(layer: &ClearLayer, h1: &[f32]) -> Vec<f32> {
    let n = h1.len() / D;
    let (post_ln_w, gate_w, up_w, down_w) = layer.mlp_weights();
    let x2 = rmsnorm_zero_centred(h1, post_ln_w, D);
    let g = proj(&x2, n, gate_w, QWEN35_D_FF, D);
    let u = proj(&x2, n, up_w, QWEN35_D_FF, D);
    let act: Vec<f32> = g.iter().zip(&u).map(|(&a, &b)| silu(a) * b).collect();
    let y = proj(&act, n, down_w, D, QWEN35_D_FF);
    h1.iter().zip(&y).map(|(a, b)| a + b).collect()
}

impl Model {
    fn embed(&self, ids: &[u32]) -> Vec<f32> {
        let mut h = Vec::with_capacity(ids.len() * D);
        for &id in ids {
            h.extend_from_slice(&self.embed[id as usize * D..(id as usize + 1) * D]);
        }
        h
    }

    /// Layers `[from, to)` on `h`; full-attention layers use `shifts[i]` for `ATTN_LAYERS[i]` and record stats.
    fn run(&self, mut h: Vec<f32>, from: usize, to: usize, shifts: &[Option<Shift>; 6], stats: &mut [LayerStats; 6]) -> Vec<f32> {
        let n = h.len() / D;
        for l in from..to {
            let h1 = match &self.layers[l] {
                lay @ ClearLayer::Gdn { .. } => lay.forward_mixer_with(&h, &[(0, n)], &proj),
                lay @ ClearLayer::FullAttn { .. } => {
                    let i = ATTN_LAYERS.iter().position(|&a| a == l).expect("attention layer index");
                    attn_mixer(lay, &h, shifts[i].as_ref(), Some(&mut stats[i]))
                }
            };
            h = mlp(&self.layers[l], &h1);
        }
        h
    }

    /// Logits of the rows `rows` of the final hidden state.
    fn logits_rows(&self, h: &[f32], rows: &[usize]) -> Vec<f32> {
        let mut x = Vec::with_capacity(rows.len() * D);
        for &r in rows {
            x.extend_from_slice(&h[r * D..(r + 1) * D]);
        }
        let x = rmsnorm_zero_centred(&x, &self.final_norm, D);
        proj(&x, rows.len(), &self.embed, QWEN35_VOCAB, D)
    }

    /// Per position `p < n - 1`: (`-log P(ids[p + 1])`, argmax).
    fn nll_argmax(&self, h: &[f32], ids: &[u32]) -> Vec<(f64, u32)> {
        let n = ids.len();
        let mut out = Vec::with_capacity(n - 1);
        for c0 in (0..n - 1).step_by(256) {
            let rows: Vec<usize> = (c0..(c0 + 256).min(n - 1)).collect();
            let lg = self.logits_rows(h, &rows);
            let per = par_map(rows.len(), |i| {
                let r = &lg[i * QWEN35_VOCAB..(i + 1) * QWEN35_VOCAB];
                let (am, mx) = r.iter().enumerate().fold((0usize, f32::NEG_INFINITY), |(bi, bv), (j, &v)| if v > bv { (j, v) } else { (bi, bv) });
                let lse = mx as f64 + r.iter().map(|&v| ((v - mx) as f64).exp()).sum::<f64>().ln();
                (lse - r[ids[rows[i] + 1] as usize] as f64, am as u32)
            });
            out.extend(per);
        }
        out
    }
}

fn ascii_text(path: &str) -> Result<String, String> {
    let raw = std::fs::read_to_string(path).map_err(|e| format!("{path}: {e}"))?;
    let body = match raw.find("*** START OF") {
        Some(i) => &raw[raw[i..].find('\n').map_or(i, |j| i + j + 1)..],
        None => &raw[..],
    };
    let body = match body.find("*** END OF") {
        Some(i) => &body[..i],
        None => body,
    };
    let mut s = String::with_capacity(body.len());
    for ch in body.chars() {
        match ch {
            '\r' => {}
            '\u{2018}' | '\u{2019}' => s.push('\''),
            '\u{201c}' | '\u{201d}' => s.push('"'),
            '\u{2014}' | '\u{2013}' => s.push('-'),
            c if c.is_ascii() => s.push(c),
            _ => {}
        }
    }
    Ok(s)
}

fn quantile(v: &mut [f64], q: f64) -> f64 {
    if v.is_empty() {
        return f64::NAN;
    }
    v.sort_by(|a, b| a.total_cmp(b));
    v[((v.len() - 1) as f64 * q).round() as usize]
}

/// Aggregated statistics of one layer's replaced softmax over a set of forwards.
#[derive(Default, Clone)]
struct Agg {
    max_s: f32,
    min_s: f32,
    rowmax: Vec<f64>,
    tv: Vec<f64>,
    saturated: u64,
    outside: u64,
    entries: u64,
    dead: u64,
    min_sum: f64,
    /// rows whose row sum is below `1, 2^-2, 2^-3, 2^-4` (the reciprocal gate's precondition `S >= 2^-m`)
    sum_below: [u64; 4],
}

const SUM_THRESH_LOG2: [i32; 4] = [0, -2, -3, -4];

impl Agg {
    fn new() -> Self {
        Agg { max_s: f32::NEG_INFINITY, min_s: f32::INFINITY, min_sum: f64::INFINITY, ..Default::default() }
    }
    fn add(&mut self, st: &LayerStats) {
        for (idx, r) in st.rows.iter().enumerate() {
            self.max_s = self.max_s.max(r.max_s);
            self.min_s = self.min_s.min(r.min_s);
            self.rowmax.push(r.max_s as f64);
            self.tv.push(r.tv);
            self.saturated += r.saturated as u64;
            self.outside += r.outside as u64;
            self.entries += (idx / HQ + 1) as u64;
            self.dead += r.dead as u64;
            if r.sum > 0.0 || r.dead {
                self.min_sum = self.min_sum.min(r.sum);
                for (c, &e) in self.sum_below.iter_mut().zip(&SUM_THRESH_LOG2) {
                    *c += (r.sum < 2f64.powi(e)) as u64;
                }
            }
        }
    }
}

struct Trial {
    ids: Vec<u32>,
    /// positions `p` whose next token `ids[p + 1]` is an answer token
    answer_at: Vec<usize>,
    depth: f64,
    needle: usize,
}

fn build_needles(tok: &QwenBpeTokenizer, hay: &[u32], n: usize, depths: &[f64], needles: usize) -> Result<Vec<Trial>, String> {
    let mut out = Vec::new();
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    for k in 0..needles {
        seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        let num = 1_000_000 + (seed >> 33) % 9_000_000;
        let needle = tok.encode(&format!(" The special magic number is {num}. Remember it."))?;
        let question = "\n\nWhat is the special magic number mentioned in the text above? The special magic number is";
        let q_ids = tok.encode(question)?;
        let full = tok.encode(&format!("{question} {num}."))?;
        if full[..q_ids.len()] != q_ids[..] {
            return Err("question tokens are not a prefix of question + answer".into());
        }
        let ans = &full[q_ids.len()..];
        let fill = n - needle.len() - q_ids.len() - ans.len();
        if hay.len() < fill {
            return Err(format!("haystack has {} tokens, {fill} needed", hay.len()));
        }
        for &d in depths {
            // insert after the sentence end nearest to depth d
            let target = (d * fill as f64) as usize;
            let ends_sentence = |i: usize| tok.token_text(hay[i]).trim_end().ends_with('.');
            let at = (0..fill).filter(|&i| ends_sentence(i)).min_by_key(|&i| i.abs_diff(target)).map_or(target, |i| i + 1);
            let mut ids = Vec::with_capacity(n);
            ids.extend_from_slice(&hay[..at]);
            ids.extend_from_slice(&needle);
            ids.extend_from_slice(&hay[at..fill]);
            ids.extend_from_slice(&q_ids);
            let a0 = ids.len();
            ids.extend_from_slice(ans);
            assert_eq!(ids.len(), n);
            out.push(Trial { ids, answer_at: (a0 - 1..n - 1).collect(), depth: d, needle: k });
        }
    }
    Ok(out)
}

/// Magnitudes inside every Gated-DeltaNet layer on one text window under the exact model, which fix the fixed-point
/// scales of a dark recurrent decode: `|v|`, the input `a + dt_bias` of the decay gate, the decay `alpha`, `|b|`,
/// `|S_ij|` over the whole window, `|S^T k|`, `|delta|`, `|S^T q|`, and the per-token norm of `q`, `k` after their
/// L2 normalization (`1/sqrt(128)` and 1).
fn gdn_stats(model: &Model, ids: &[u32]) -> Vec<String> {
    use hfhss_benches::qwen35_bridge::{QWEN35_CONV_W, QWEN35_QKV_DIM};
    use hfhss_benches::{GDN_DIM, GDN_HEADS};
    let n = ids.len();
    let mut h = model.embed(ids);
    let mut out = Vec::new();
    let mut none: [LayerStats; 6] = Default::default();
    for l in 0..24 {
        if let ClearLayer::Gdn { ln_w, qkv, a_w, b_w, conv_w, a_log, dt_bias, .. } = &model.layers[l] {
            let hd = GDN_HEADS * GDN_DIM;
            let x = rmsnorm_zero_centred(&h, ln_w, D);
            let qkv_v = proj(&x, n, qkv, QWEN35_QKV_DIM, D);
            let a_v = proj(&x, n, a_w, GDN_HEADS, D);
            let b_v = proj(&x, n, b_w, GDN_HEADS, D);
            let conv: Vec<f32> = {
                let rows = par_map(n, |t| {
                    (0..QWEN35_QKV_DIM)
                        .map(|ch| {
                            let mut acc = 0.0f32;
                            for kw in 0..QWEN35_CONV_W {
                                if let Some(src) = (t + kw).checked_sub(QWEN35_CONV_W - 1) {
                                    acc += qkv_v[src * QWEN35_QKV_DIM + ch] * conv_w[ch * QWEN35_CONV_W + kw];
                                }
                            }
                            silu(acc)
                        })
                        .collect::<Vec<f32>>()
                });
                rows.concat()
            };
            // per head: (max|v|, max|a+dt|, min alpha, median alpha, max|b|, max|S|, max|u|, max|delta|, max|o|)
            let per = par_map(GDN_HEADS, |hh| {
                let mut st = vec![0.0f32; GDN_DIM * GDN_DIM];
                let (mut mv, mut ma, mut amin, mut mb, mut ms, mut mu, mut md, mut mo) = (0f32, 0f32, f32::INFINITY, 0f32, 0f32, 0f32, 0f32, 0f32);
                let mut alphas = Vec::with_capacity(n);
                let q_scale = 1.0 / (GDN_DIM as f32).sqrt();
                for t in 0..n {
                    let row = &conv[t * QWEN35_QKV_DIM..(t + 1) * QWEN35_QKV_DIM];
                    let mut qt = row[hh * GDN_DIM..(hh + 1) * GDN_DIM].to_vec();
                    let mut kt = row[hd + hh * GDN_DIM..hd + (hh + 1) * GDN_DIM].to_vec();
                    let vt = &row[2 * hd + hh * GDN_DIM..2 * hd + (hh + 1) * GDN_DIM];
                    let inv_q = q_scale / (qt.iter().map(|v| v * v).sum::<f32>() + 1e-6).sqrt();
                    qt.iter_mut().for_each(|v| *v *= inv_q);
                    let inv_k = 1.0 / (kt.iter().map(|v| v * v).sum::<f32>() + 1e-6).sqrt();
                    kt.iter_mut().for_each(|v| *v *= inv_k);
                    let idx = t * GDN_HEADS + hh;
                    let ain = a_v[idx] + dt_bias[hh];
                    let (bt, dec) = (sigmoid(b_v[idx]), (-a_log[hh].exp() * softplus(ain)).exp());
                    mv = vt.iter().fold(mv, |m, x| m.max(x.abs()));
                    ma = ma.max(ain.abs());
                    mb = mb.max(b_v[idx].abs());
                    amin = amin.min(dec);
                    alphas.push(dec as f64);
                    st.iter_mut().for_each(|s| *s *= dec);
                    let mut u = [0.0f32; GDN_DIM];
                    for (i, &ki) in kt.iter().enumerate() {
                        for (acc, &sv) in u.iter_mut().zip(&st[i * GDN_DIM..(i + 1) * GDN_DIM]) {
                            *acc += sv * ki;
                        }
                    }
                    mu = u.iter().fold(mu, |m, x| m.max(x.abs()));
                    let delta: Vec<f32> = (0..GDN_DIM).map(|j| (vt[j] - u[j]) * bt).collect();
                    md = delta.iter().fold(md, |m, x| m.max(x.abs()));
                    for (i, &ki) in kt.iter().enumerate() {
                        for (sv, &dj) in st[i * GDN_DIM..(i + 1) * GDN_DIM].iter_mut().zip(&delta) {
                            *sv += ki * dj;
                        }
                    }
                    ms = st.iter().fold(ms, |m, x| m.max(x.abs()));
                    let mut o = [0.0f32; GDN_DIM];
                    for (i, &qi) in qt.iter().enumerate() {
                        for (acc, &sv) in o.iter_mut().zip(&st[i * GDN_DIM..(i + 1) * GDN_DIM]) {
                            *acc += sv * qi;
                        }
                    }
                    mo = o.iter().fold(mo, |m, x| m.max(x.abs()));
                }
                let amed = quantile(&mut alphas, 0.5);
                (mv, ma, amin, amed, mb, ms, mu, md, mo)
            });
            let mx = |f: &dyn Fn(&(f32, f32, f32, f64, f32, f32, f32, f32, f32)) -> f64| per.iter().map(f).fold(f64::NEG_INFINITY, f64::max);
            let mn = |f: &dyn Fn(&(f32, f32, f32, f64, f32, f32, f32, f32, f32)) -> f64| per.iter().map(f).fold(f64::INFINITY, f64::min);
            let line = format!(
                "{{\"layer\": {l}, \"max_abs_v\": {:.4}, \"max_abs_a_plus_dt\": {:.4}, \"min_alpha\": {:.4e}, \"min_median_alpha\": {:.4}, \"max_median_alpha\": {:.4}, \"max_abs_b\": {:.4}, \"max_abs_state\": {:.4}, \"max_abs_u\": {:.4}, \"max_abs_delta\": {:.4}, \"max_abs_out\": {:.4}}}",
                mx(&|p| p.0 as f64), mx(&|p| p.1 as f64), mn(&|p| p.2 as f64), mn(&|p| p.3), mx(&|p| p.3), mx(&|p| p.4 as f64), mx(&|p| p.5 as f64), mx(&|p| p.6 as f64), mx(&|p| p.7 as f64), mx(&|p| p.8 as f64)
            );
            println!("gdn {line}");
            out.push(line);
        }
        h = model.run(h, l, l + 1, &NO_SHIFTS, &mut none);
    }
    out
}

/// `--dump L:t:path`: one KV head (head 0) of full-attention layer `L` on the first `t + 1` tokens of the first eval
/// window under the exact model, for `dark_attention_3proc --data`: little-endian `u32` `t`, `g` (query heads per KV
/// head), `d`, then `f32` arrays `q` (`g x d`, the query heads of KV head 0 at position `t`), `K` and `V` (`(t + 1) x d`,
/// positions `0..=t`), `1 + q_norm`, `1 + k_norm` (`d` each). `q`, `k` are after their RMSNorm and gains, before
/// RoPE (the protocol applies RoPE itself).
fn dump_layer(model: &Model, ids: &[u32], l: usize, t: usize, path: &str) -> Result<(), String> {
    let ClearLayer::FullAttn { ln_w, q_w, k_w, v_w, q_norm, k_norm, .. } = &model.layers[l] else { return Err(format!("layer {l} is not full attention")) };
    let ids = &ids[..t + 1];
    let n = ids.len();
    let h = model.run(model.embed(ids), 0, l, &NO_SHIFTS, &mut Default::default());
    let x1 = rmsnorm_zero_centred(&h, ln_w, D);
    let qg = proj(&x1, n, q_w, 2 * HQ * HD, D);
    let kr = proj(&x1, n, k_w, HK * HD, D);
    let vr = proj(&x1, n, v_w, HK * HD, D);
    let g = HQ / HK;
    let mut out: Vec<u8> = Vec::new();
    for v in [t as u32, g as u32, HD as u32] {
        out.extend_from_slice(&v.to_le_bytes());
    }
    let mut put = |xs: &[f32]| {
        for x in xs {
            out.extend_from_slice(&x.to_le_bytes());
        }
    };
    for hq in 0..g {
        put(&rmsnorm_zero_centred(&qg[t * 2 * HQ * HD + hq * 2 * HD..t * 2 * HQ * HD + hq * 2 * HD + HD], q_norm, HD));
    }
    for r in 0..n {
        put(&rmsnorm_zero_centred(&kr[r * HK * HD..r * HK * HD + HD], k_norm, HD));
    }
    for r in 0..n {
        put(&vr[r * HK * HD..r * HK * HD + HD]);
    }
    put(&q_norm.iter().map(|g| 1.0 + g).collect::<Vec<f32>>());
    put(&k_norm.iter().map(|g| 1.0 + g).collect::<Vec<f32>>());
    std::fs::write(path, out).map_err(|e| format!("{path}: {e}"))?;
    let vmax = vr.chunks(HK * HD).flat_map(|r| r[..HD].iter()).fold(0.0f32, |m, x| m.max(x.abs()));
    println!("dumped layer {l}, kv head 0, t = {t}, to {path} (max |v| {vmax:.3})");
    Ok(())
}

fn arg<'a>(args: &'a [String], k: &str) -> Option<&'a str> {
    args.iter().position(|a| a == k).and_then(|i| args.get(i + 1)).map(|s| s.as_str())
}

fn load_model() -> Result<(Model, QwenBpeTokenizer), String> {
    let snap = snapshot_dir_from_env().or_else(discover_hf_cache_snapshot).ok_or("Qwen3.5-0.8B-Base snapshot not found")?;
    let tok = QwenBpeTokenizer::from_file(&Path::new(&snap).join(QWEN35_TOKENIZER))?;
    let shard = SafetensorsShard::open(&Path::new(&snap).join(QWEN35_SAFETENSORS))?;
    let model = Model {
        layers: (0..24).map(|l| ClearLayer::load(&shard, l)).collect::<Result<_, _>>()?,
        embed: shard.read_f32(EMBED_TENSOR)?.1,
        final_norm: shard.read_f32(FINAL_NORM_TENSOR)?.1,
    };
    Ok((model, tok))
}

/// The fast path (sgemm, this file's attention) against the `qwen35_clear` reference on a short prompt.
fn selfcheck(model: &Model, tok: &QwenBpeTokenizer, n: usize) -> Result<(), String> {
    let text = "The quick brown fox jumps over the lazy dog. Then the dog wakes up and chases the fox around the farm, past the barn and the old mill, until both of them are tired and fall asleep under a tree.";
    let mut ids = tok.encode(text)?;
    ids.truncate(n);
    let n = ids.len();
    let h0 = model.embed(&ids);
    // reference: qwen35_clear's per-layer forward
    let mut hr = h0.clone();
    for l in &model.layers {
        hr = l.forward_full(&hr, &[(0, n)]);
    }
    let mut stats: [LayerStats; 6] = Default::default();
    let hf = model.run(h0.clone(), 0, 24, &NO_SHIFTS, &mut stats);
    let rows: Vec<usize> = (0..n).collect();
    let (lr, lf) = (model.logits_rows(&hr, &rows), model.logits_rows(&hf, &rows));
    let scale = lr.iter().fold(0.0f32, |m, x| m.max(x.abs()));
    let err = lr.iter().zip(&lf).fold(0.0f32, |m, (a, b)| m.max((a - b).abs()));
    let am = |l: &[f32], i: usize| l[i * QWEN35_VOCAB..(i + 1) * QWEN35_VOCAB].iter().enumerate().fold((0, f32::NEG_INFINITY), |(bi, bv), (j, &v)| if v > bv { (j, v) } else { (bi, bv) }).0;
    let agree = (0..n).filter(|&i| am(&lr, i) == am(&lf, i)).count();
    // the exact attention mixer of this file against qwen35_clear's, on the same input (layer 3 on h after 3 layers)
    let mut h3 = h0;
    for l in &model.layers[..3] {
        h3 = l.forward_full(&h3, &[(0, n)]);
    }
    let a_ref = match &model.layers[3] {
        ClearLayer::FullAttn { ln_w, q_w, k_w, v_w, q_norm, k_norm, o_w, .. } => forward_full_attn_mixer(&h3, &[(0, n)], n, ln_w, q_w, k_w, v_w, q_norm, k_norm, o_w),
        _ => unreachable!(),
    };
    let a_mine = attn_mixer(&model.layers[3], &h3, None, None);
    let a_err = a_ref.iter().zip(&a_mine).fold(0.0f32, |m, (a, b)| m.max((a - b).abs()));
    let a_scale = a_ref.iter().fold(0.0f32, |m, x| m.max(x.abs()));
    // the reference projection agrees with sgemm on a layer's q projection
    let x = rmsnorm_zero_centred(&h3, model.layers[3].mlp_weights().0, D);
    let (pr, pf) = (proj_f32_rm(&x, n, model.layers[3].mlp_weights().1, QWEN35_D_FF, D), proj(&x, n, model.layers[3].mlp_weights().1, QWEN35_D_FF, D));
    let p_err = pr.iter().zip(&pf).fold(0.0f32, |m, (a, b)| m.max((a - b).abs()));
    println!("selfcheck ({n} tokens): logits max |diff| {err:.3e} (max |logit| {scale:.2}), top-1 agreement {agree}/{n}; layer-3 mixer max |diff| {a_err:.3e} (max {a_scale:.2}); gate projection max |diff| {p_err:.3e}");
    if err > 1e-3 * scale || agree != n || a_err > 1e-4 * a_scale.max(1.0) || p_err > 1e-3 {
        return Err("selfcheck: the fast path disagrees with the reference".into());
    }
    Ok(())
}

fn main() {
    if let Err(e) = real_main() {
        eprintln!("error: {e}");
        std::process::exit(1);
    }
}

fn real_main() -> Result<(), String> {
    let args: Vec<String> = std::env::args().collect();
    if let Some(t) = arg(&args, "--threads") {
        set_num_threads(t.parse().map_err(|e| format!("--threads: {e}"))?);
    }
    let t_load = Instant::now();
    let (model, tok) = load_model()?;
    println!("Qwen3.5-0.8B-Base loaded in {:.1} s | threads = {}", ms(t_load) / 1e3, num_threads());

    let bounds: Vec<(f64, f64)> = ATTN_LAYERS
        .iter()
        .map(|&l| match &model.layers[l] {
            ClearLayer::FullAttn { q_norm, k_norm, .. } => logit_bound(q_norm, k_norm),
            _ => unreachable!("layer {l} is full attention"),
        })
        .collect();
    for (i, &l) in ATTN_LAYERS.iter().enumerate() {
        println!("layer {l:>2}: logit bound B = {:.2} (crude 16 max|a| max|b| = {:.2})", bounds[i].0, bounds[i].1);
    }
    let n_pos: usize = arg(&args, "--tokens").unwrap_or("8192").parse().map_err(|e| format!("--tokens: {e}"))?;
    let pbounds: Vec<f64> = ATTN_LAYERS
        .iter()
        .map(|&l| match &model.layers[l] {
            ClearLayer::FullAttn { q_norm, k_norm, .. } => protocol_bound(q_norm, k_norm, n_pos),
            _ => unreachable!(),
        })
        .collect();
    println!("protocol bound T / 2^48 per layer (the table's domain): {:?}", pbounds.iter().map(|b| format!("{b:.2}")).collect::<Vec<_>>());

    // Gated-DeltaNet gate inputs from public weights (`projection_in_table`): |a_h + dt_h| <= |w_a,h| |x| + |dt_h| and
    // |b_h| <= |w_b,h| |x| with |x|^2 <= D max(1 + g_ln)^2 after the layer's RMSNorm.
    for (l, layer) in model.layers.iter().enumerate() {
        if let ClearLayer::Gdn { ln_w, a_w, b_w, dt_bias, a_log, .. } = layer {
            let xn = (D as f64).sqrt() * ln_w.iter().fold(0.0f64, |m, &g| m.max((1.0 + g as f64).abs()));
            let rn = |w: &[f32], h: usize| w[h * D..(h + 1) * D].iter().map(|&x| (x as f64).powi(2)).sum::<f64>().sqrt();
            let heads = dt_bias.len();
            let ba = (0..heads).map(|h| rn(a_w, h) * xn + (dt_bias[h] as f64).abs()).fold(0.0f64, f64::max);
            let bb = (0..heads).map(|h| rn(b_w, h) * xn).fold(0.0f64, f64::max);
            // the decay table alpha(a) = exp(-A softplus(a)) of the steepest head over [-128, 128): 2048 and 4096 buckets
            let amax = a_log.iter().fold(f64::NEG_INFINITY, |m, &x| m.max(x as f64)).exp();
            let amin = a_log.iter().fold(f64::INFINITY, |m, &x| m.min(x as f64)).exp();
            let f = |x: f64| (-amax * if x > 30.0 { x } else { x.exp().ln_1p() }).exp();
            let e11 = table_error(&VecSplineTable::from_fn(11, 13, 2, 46, -128.0, 256.0, f), f);
            let e12 = table_error(&VecSplineTable::from_fn(12, 12, 2, 46, -128.0, 256.0, f), f);
            println!("gdn layer {l:>2}: gate-input bounds from weights |a + dt| <= {ba:.2}, |b| <= {bb:.2} (|x| <= {xn:.2}); A in [{amin:.3}, {amax:.3}], alpha table error on [-128, 128): {e11:.2e} (2048 buckets), {e12:.2e} (4096)");
        }
    }
    if args.iter().any(|a| a == "--selfcheck") {
        let n: usize = arg(&args, "--tokens").unwrap_or("48").parse().map_err(|e| format!("--tokens: {e}"))?;
        return selfcheck(&model, &tok, n);
    }

    let n: usize = arg(&args, "--tokens").unwrap_or("8192").parse().map_err(|e| format!("--tokens: {e}"))?;
    let frac: u32 = arg(&args, "--frac").unwrap_or("28").parse().map_err(|e| format!("--frac: {e}"))?;
    let modes: Vec<Mode> = arg(&args, "--modes").unwrap_or("exact,bound,fixed:16,calib").split(',').map(Mode::parse).collect::<Result<_, _>>()?;
    if modes.first() != Some(&Mode::Exact) {
        return Err("--modes must start with exact (the reference for agreement)".into());
    }
    let depths: Vec<f64> = arg(&args, "--depths").unwrap_or("0.1,0.3,0.5,0.7,0.9").split(',').map(|x| x.parse::<f64>().map_err(|e| format!("--depths: {e}"))).collect::<Result<_, _>>()?;
    let needles: usize = arg(&args, "--needles").unwrap_or("2").parse().map_err(|e| format!("--needles: {e}"))?;
    let eval_paths: Vec<&str> = arg(&args, "--eval").ok_or("--eval A.txt[,B.txt] required")?.split(',').collect();
    let hay_path = arg(&args, "--haystack").ok_or("--haystack required")?;
    let calib_path = arg(&args, "--calib").ok_or("--calib required")?;

    let window = |p: &str| -> Result<Vec<u32>, String> {
        let ids = tok.encode(&ascii_text(p)?)?;
        if ids.len() < n {
            return Err(format!("{p}: {} tokens, {n} needed", ids.len()));
        }
        Ok(ids[..n].to_vec())
    };
    let evals: Vec<Vec<u32>> = eval_paths.iter().map(|p| window(p)).collect::<Result<_, _>>()?;
    let calib = window(calib_path)?;
    if let Some(spec) = arg(&args, "--dump") {
        for one in spec.split(',') {
            let p: Vec<&str> = one.splitn(3, ':').collect();
            let (l, t, path) = (p[0].parse::<usize>().map_err(|e| format!("--dump: {e}"))?, p[1].parse::<usize>().map_err(|e| format!("--dump: {e}"))?, p[2]);
            dump_layer(&model, &evals[0], l, t, path)?;
        }
        if args.iter().any(|a| a == "--dump-only") {
            return Ok(());
        }
    }
    let gdn_json = if args.iter().any(|a| a == "--gdn-stats") {
        let t0 = Instant::now();
        let g = gdn_stats(&model, &evals[0]);
        println!("gdn stats: {:.1} s", ms(t0) / 1e3);
        g
    } else {
        Vec::new()
    };
    let hay = tok.encode(&ascii_text(hay_path)?)?;
    let trials = build_needles(&tok, &hay, n, &depths, needles)?;
    println!("{} eval window(s), {} needle trials, {n} tokens each, frac = {frac}", evals.len(), trials.len());

    // layers 0..3 do not depend on the softmax: run them once per input
    let t0 = Instant::now();
    let mut none: [LayerStats; 6] = Default::default();
    let pre = |ids: &[u32], none: &mut [LayerStats; 6]| model.run(model.embed(ids), 0, ATTN_LAYERS[0], &NO_SHIFTS, none);
    let pre_eval: Vec<Vec<f32>> = evals.iter().map(|ids| pre(ids, &mut none)).collect();
    let pre_trials: Vec<Vec<f32>> = trials.iter().map(|t| pre(&t.ids, &mut none)).collect();
    println!("shared prefix (layers 0..{}) for {} inputs: {:.1} s", ATTN_LAYERS[0], evals.len() + trials.len(), ms(t0) / 1e3);

    // calibration: largest row maximum per layer under exact softmax on the calibration text
    let t0 = Instant::now();
    let mut cstats: [LayerStats; 6] = Default::default();
    let hc = model.run(model.embed(&calib), 0, 24, &NO_SHIFTS, &mut cstats);
    let calib_nll = model.nll_argmax(&hc, &calib);
    let calib_c: Vec<f32> = cstats.iter().map(|s| s.rows.iter().fold(f32::NEG_INFINITY, |m, r| m.max(r.max_s))).collect();
    println!(
        "calibration ({:.1} s, ppl {:.3}): largest row maximum per layer {:?}",
        ms(t0) / 1e3,
        (calib_nll.iter().map(|x| x.0).sum::<f64>() / calib_nll.len() as f64).exp(),
        calib_c.iter().map(|c| format!("{c:.2}")).collect::<Vec<_>>()
    );

    let mut json = String::new();
    let _ = write!(json, "{{\n \"what\": \"max-free softmax falsifiers, Qwen3.5-0.8B-Base, {n} tokens, frac {frac}\",\n \"threads\": {},\n \"bounds\": [{}],\n \"calib_rowmax\": [{}],\n \"modes\": [\n",
        num_threads(),
        ATTN_LAYERS.iter().zip(&bounds).map(|(l, b)| format!("{{\"layer\": {l}, \"bound\": {:.4}, \"crude\": {:.4}}}", b.0, b.1)).collect::<Vec<_>>().join(", "),
        calib_c.iter().map(|c| format!("{c:.4}")).collect::<Vec<_>>().join(", "));

    let mut exact_argmax: Vec<Vec<u32>> = Vec::new();
    let mut violations = 0u64;
    for (mi, mode) in modes.iter().enumerate() {
        let t0 = Instant::now();
        // the table's domain follows the bound the protocol relies on (`protocol_bound`)
        let shifts: [Option<Shift>; 6] = std::array::from_fn(|i| match *mode {
            Mode::Exact => None,
            Mode::Bound => Some(Shift::new(pbounds[i], pbounds[i], frac)),
            Mode::Fixed { c } => Some(Shift::new(pbounds[i], c as f64, frac)),
            Mode::Calib => Some(Shift::new(pbounds[i], calib_c[i] as f64, frac)),
            Mode::RowMax => Some(Shift::rowmax(pbounds[i], n, frac)),
        });
        for (i, sh) in shifts.iter().enumerate() {
            if let Some(sh) = sh {
                let t = &sh.table;
                println!(
                    "  [{}] layer {}: c = {:.3}, table [{:.3}, {:.3}), bucket {:.4}, sampled |table - exp(min(x, 0))| <= {:.3e} (both window cases)",
                    mode.name(), ATTN_LAYERS[i], sh.c, t.x_min, t.x_min + t.width, t.width / 2048.0, table_error(t, |x| x.min(0.0).exp())
                );
            }
        }
        let mut aggs: Vec<Agg> = (0..6).map(|_| Agg::new()).collect();
        let run = |h: &Vec<f32>, aggs: &mut Vec<Agg>| {
            let mut st: [LayerStats; 6] = Default::default();
            let out = model.run(h.clone(), ATTN_LAYERS[0], 24, &shifts, &mut st);
            for (a, s) in aggs.iter_mut().zip(&st) {
                a.add(s);
            }
            out
        };
        // perplexity windows
        let mut nll_all = Vec::new();
        let mut nll_late = Vec::new();
        let mut agree = (0usize, 0usize);
        for (wi, (ids, h)) in evals.iter().zip(&pre_eval).enumerate() {
            let hf = run(h, &mut aggs);
            let na = model.nll_argmax(&hf, ids);
            if mi == 0 {
                exact_argmax.push(na.iter().map(|x| x.1).collect());
            } else {
                agree.0 += na.iter().zip(&exact_argmax[wi]).filter(|(a, b)| a.1 == **b).count();
                agree.1 += na.len();
            }
            nll_late.extend(na[n / 2..].iter().map(|x| x.0));
            nll_all.extend(na.iter().map(|x| x.0));
        }
        let ppl = (nll_all.iter().sum::<f64>() / nll_all.len() as f64).exp();
        let ppl_late = (nll_late.iter().sum::<f64>() / nll_late.len() as f64).exp();
        // needles
        let mut hits = Vec::new();
        for (tr, h) in trials.iter().zip(&pre_trials) {
            let hf = run(h, &mut aggs);
            let lg = model.logits_rows(&hf, &tr.answer_at);
            let mut ok = true;
            let mut lp = 0.0f64;
            for (i, &p) in tr.answer_at.iter().enumerate() {
                let r = &lg[i * QWEN35_VOCAB..(i + 1) * QWEN35_VOCAB];
                let (am, mx) = r.iter().enumerate().fold((0usize, f32::NEG_INFINITY), |(bi, bv), (j, &v)| if v > bv { (j, v) } else { (bi, bv) });
                let want = tr.ids[p + 1] as usize;
                ok &= am == want;
                lp += r[want] as f64 - (mx as f64 + r.iter().map(|&v| ((v - mx) as f64).exp()).sum::<f64>().ln());
            }
            hits.push((tr.depth, tr.needle, ok, lp));
        }
        let n_hit = hits.iter().filter(|h| h.2).count();
        println!(
            "\n[{}] {:.1} s | ppl {ppl:.4} (second half {ppl_late:.4}) | top-1 agreement with exact {} | needles {n_hit}/{}: {}",
            mode.name(),
            ms(t0) / 1e3,
            if mi == 0 { "-".to_string() } else { format!("{}/{} ({:.4})", agree.0, agree.1, agree.0 as f64 / agree.1 as f64) },
            hits.len(),
            hits.iter().map(|h| format!("n{}@{:.1}:{}({:.2})", h.1, h.0, if h.2 { "ok" } else { "MISS" }, h.3)).collect::<Vec<_>>().join(" ")
        );
        let mut layer_json = Vec::new();
        for (i, a) in aggs.iter_mut().enumerate() {
            let b = bounds[i].0;
            // every score within the tight bound, and no table input outside the table (the crude bound's domain)
            let v = (a.max_s as f64 > b * (1.0 + 1e-4)) as u64 + ((-a.min_s) as f64 > b * (1.0 + 1e-4)) as u64 + a.outside;
            violations += v;
            let mut gap: Vec<f64> = a.rowmax.iter().map(|m| b - m).collect();
            let gq = [0.0, 0.01, 0.5, 0.99, 1.0].map(|q| quantile(&mut gap, q));
            let tq = [0.5, 0.99, 1.0].map(|q| quantile(&mut a.tv, q));
            let sat = a.saturated as f64 / a.entries.max(1) as f64;
            println!(
                "  layer {:>2}: scores in [{:.2}, {:.2}] (bound {b:.2}{}) | gap B - rowmax min/1%/50%/99%/max {:.2}/{:.2}/{:.2}/{:.2}/{:.2} | TV median/99%/max {:.2e}/{:.2e}/{:.2e} | saturated {sat:.2e} | dead rows {} | min row sum {:.3e} | rows with sum < 1, 1/4, 1/8, 1/16: {:?}",
                ATTN_LAYERS[i], a.min_s, a.max_s, if v > 0 { ", VIOLATED" } else { "" }, gq[0], gq[1], gq[2], gq[3], gq[4], tq[0], tq[1], tq[2], a.dead, a.min_sum, a.sum_below
            );
            layer_json.push(format!(
                "{{\"layer\": {}, \"min_s\": {:.4}, \"max_s\": {:.4}, \"gap_q\": [{}], \"tv_q\": [{}], \"saturated_frac\": {sat:.4e}, \"outside_table\": {}, \"dead_rows\": {}, \"rows\": {}, \"min_row_sum\": {:.4e}, \"rows_sum_below_1_q_e_s\": [{}]}}",
                ATTN_LAYERS[i], a.min_s, a.max_s,
                gq.iter().map(|x| format!("{x:.4}")).collect::<Vec<_>>().join(", "),
                tq.iter().map(|x| format!("{x:.4e}")).collect::<Vec<_>>().join(", "),
                a.outside, a.dead, a.rowmax.len(), if a.min_sum.is_finite() { a.min_sum } else { -1.0 },
                a.sum_below.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(", ")
            ));
        }
        let _ = write!(
            json,
            "  {{\"mode\": \"{}\", \"secs\": {:.1}, \"ppl\": {ppl:.5}, \"ppl_second_half\": {ppl_late:.5}, \"top1_agree\": {}, \"needles\": [{}], \"layers\": [\n   {}\n  ]}}{}\n",
            mode.name(),
            ms(t0) / 1e3,
            if mi == 0 { "null".to_string() } else { format!("{:.5}", agree.0 as f64 / agree.1 as f64) },
            hits.iter().map(|h| format!("{{\"needle\": {}, \"depth\": {}, \"retrieved\": {}, \"logprob\": {:.4}}}", h.1, h.0, h.2, h.3)).collect::<Vec<_>>().join(", "),
            layer_json.join(",\n   "),
            if mi + 1 < modes.len() { "," } else { "" }
        );
    }
    let _ = write!(json, " ],\n \"gdn\": [\n  {}\n ],\n \"bound_violations\": {violations}\n}}\n", gdn_json.join(",\n  "));
    if let Some(p) = arg(&args, "--json") {
        std::fs::write(p, &json).map_err(|e| format!("{p}: {e}"))?;
        println!("\nwrote {p}");
    }
    if violations > 0 {
        return Err(format!("{violations} logit bound violation(s): the Cauchy-Schwarz bound does not hold"));
    }
    Ok(())
}
