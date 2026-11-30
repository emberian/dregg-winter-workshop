//! Real Bonsai 27B layer-0 weights and the `f64` reference forward of the full decoder block:
//! embedding -> RMSNorm -> Gated-DeltaNet (qkv/z/a/b projections, causal depthwise conv1d + SiLU, per-head L2
//! norm, gated delta rule, gated RMSNorm, out_proj) -> residual -> RMSNorm -> SwiGLU MLP -> residual.
//!
//! Semantics follow `transformers` `Qwen3_5GatedDeltaNet` / `Qwen3_5DecoderLayer` with the MLX-converted norm
//! weights of this pack (already `1 + w`), and the pack's Hadamard folding: every rotated projection reads
//! `H_1024 (signs * x) / 32`, the embedding rows are inverse-rotated (`runtime/runtime.py`).

use dark_pouw::bonsai_ternary_pouw::{f16_to_f32, signed_fwht_f32, BonsaiPacked, GROUP, HADAMARD_BLOCK};
use dark_pouw::par::par_map;
use hfhss_benches::qwen35_bridge::SafetensorsShard;
use std::path::Path;

pub const D: usize = 5120;
pub const I: usize = 17408;
pub const NK: usize = 16;
pub const NV: usize = 48;
pub const HD: usize = 128;
pub const KEY_DIM: usize = NK * HD; // 2048
pub const VAL_DIM: usize = NV * HD; // 6144
pub const QKV: usize = 2 * KEY_DIM + VAL_DIM; // 10240
pub const CONV_K: usize = 4;
pub const EPS: f64 = 1e-6;
const LAYER: &str = "language_model.model.layers.0.";
const EMBED: &str = "language_model.model.embed_tokens.";

pub const PROMPT: &str = "Three custodians each hold a random-looking share of this sentence. Explain in one paragraph why none of them alone can read it, and what the gated delta rule does with each token.";

pub fn chat_render(system: Option<&str>, user: &str) -> String {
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

pub fn f32s(raw: &[u8]) -> Vec<f32> {
    raw.chunks_exact(4).map(|b| f32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect()
}

fn u16s(raw: &[u8]) -> Vec<u16> {
    raw.chunks_exact(2).map(|b| u16::from_le_bytes([b[0], b[1]])).collect()
}

fn u32s(raw: &[u8]) -> Vec<u32> {
    raw.chunks_exact(4).map(|b| u32::from_le_bytes([b[0], b[1], b[2], b[3]])).collect()
}

pub fn signs_i8(v: &[f32]) -> Vec<i8> {
    v.iter().map(|&s| if s < 0.0 { -1 } else { 1 }).collect()
}

/// Ternary Bonsai projection `W[n, k] = codes[n, k] * scales[n, k / 128]`, input rotation `signs`.
pub struct TernaryProj {
    pub codes: Vec<i8>,
    pub scales: Vec<f32>,
    pub signs: Vec<i8>,
    pub rows: usize,
    pub cols: usize,
}

impl TernaryProj {
    pub fn load(sh: &SafetensorsShard, name: &str, rows: usize, cols: usize) -> Result<Self, String> {
        let words = u32s(&sh.read_raw(&format!("{LAYER}{name}.weight"))?);
        let scales = u16s(&sh.read_raw(&format!("{LAYER}{name}.scales"))?);
        let biases = u16s(&sh.read_raw(&format!("{LAYER}{name}.biases"))?);
        let signs = signs_i8(&f32s(&sh.read_raw(&format!("{LAYER}{name}.signs"))?));
        let (codes, scales) = BonsaiPacked { rows, cols, words: &words, scales: &scales, biases: &biases }.ternary()?;
        if signs.len() != cols {
            return Err(format!("{name}: {} signs for {cols} inputs", signs.len()));
        }
        Ok(Self { codes, scales, signs, rows, cols })
    }

    /// `y = x W^T` for already-rotated `x` (`t x cols`), group sums in `f32`, groups combined in `f64`.
    pub fn apply(&self, x: &[f32], t: usize) -> Vec<f32> {
        let (n, k, g) = (self.rows, self.cols, self.cols / GROUP);
        let cols = par_map(n.div_ceil(64), |cb| {
            let (n0, n1) = (cb * 64, ((cb + 1) * 64).min(n));
            let mut out = vec![0f32; t * (n1 - n0)];
            for j in n0..n1 {
                let cr = &self.codes[j * k..(j + 1) * k];
                let sr = &self.scales[j * g..(j + 1) * g];
                for r in 0..t {
                    let xr = &x[r * k..(r + 1) * k];
                    let mut acc = 0f64;
                    for gi in 0..g {
                        let mut s = 0f32;
                        for c in gi * GROUP..(gi + 1) * GROUP {
                            s += cr[c] as f32 * xr[c];
                        }
                        acc += s as f64 * sr[gi] as f64;
                    }
                    out[r * (n1 - n0) + (j - n0)] = acc as f32;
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

    /// Rotate (`H_1024 (signs * x) / 32` per row), then apply.
    pub fn apply_rotated(&self, x: &[f32], t: usize) -> Vec<f32> {
        let mut xr = x.to_vec();
        for r in 0..t {
            signed_fwht_f32(&mut xr[r * self.cols..(r + 1) * self.cols], &self.signs, HADAMARD_BLOCK);
        }
        self.apply(&xr, t)
    }
}

/// Dense `f32` matrix `rows x cols` (in_proj_a / in_proj_b).
pub struct Dense {
    pub w: Vec<f32>,
    pub rows: usize,
    pub cols: usize,
}

impl Dense {
    pub fn apply(&self, x: &[f32], t: usize) -> Vec<f32> {
        let mut y = vec![0f32; t * self.rows];
        for r in 0..t {
            for o in 0..self.rows {
                let mut acc = 0f64;
                for c in 0..self.cols {
                    acc += self.w[o * self.cols + c] as f64 * x[r * self.cols + c] as f64;
                }
                y[r * self.rows + o] = acc as f32;
            }
        }
        y
    }
}

pub struct Layer0 {
    pub ln_in: Vec<f32>,
    pub ln_post: Vec<f32>,
    pub qkv: TernaryProj,
    pub z: TernaryProj,
    pub a: Dense,
    pub b: Dense,
    /// `conv[ch * 4 + j]`: tap `j` multiplies `x[t - 3 + j]`.
    pub conv: Vec<f32>,
    pub a_log: Vec<f32>,
    pub dt_bias: Vec<f32>,
    pub norm_w: Vec<f32>,
    pub out: TernaryProj,
    pub gate: TernaryProj,
    pub up: TernaryProj,
    pub down: TernaryProj,
}

fn read_f32(sh: &SafetensorsShard, name: &str, n: usize) -> Result<Vec<f32>, String> {
    let v = f32s(&sh.read_raw(&format!("{LAYER}{name}"))?);
    if v.len() != n {
        return Err(format!("{name}: {} values, expected {n}", v.len()));
    }
    Ok(v)
}

impl Layer0 {
    pub fn load(dir: &Path) -> Result<Self, String> {
        let sh = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
        let m = Self {
            ln_in: read_f32(&sh, "input_layernorm.weight", D)?,
            ln_post: read_f32(&sh, "post_attention_layernorm.weight", D)?,
            qkv: TernaryProj::load(&sh, "linear_attn.in_proj_qkv", QKV, D)?,
            z: TernaryProj::load(&sh, "linear_attn.in_proj_z", VAL_DIM, D)?,
            a: Dense { w: read_f32(&sh, "linear_attn.in_proj_a.weight", NV * D)?, rows: NV, cols: D },
            b: Dense { w: read_f32(&sh, "linear_attn.in_proj_b.weight", NV * D)?, rows: NV, cols: D },
            conv: read_f32(&sh, "linear_attn.conv1d.weight", QKV * CONV_K)?,
            a_log: read_f32(&sh, "linear_attn.A_log", NV)?,
            dt_bias: read_f32(&sh, "linear_attn.dt_bias", NV)?,
            norm_w: read_f32(&sh, "linear_attn.norm.weight", HD)?,
            out: TernaryProj::load(&sh, "linear_attn.out_proj", D, VAL_DIM)?,
            gate: TernaryProj::load(&sh, "mlp.gate_proj", I, D)?,
            up: TernaryProj::load(&sh, "mlp.up_proj", I, D)?,
            down: TernaryProj::load(&sh, "mlp.down_proj", D, I)?,
        };
        if m.gate.signs != m.up.signs {
            return Err("gate/up rotations differ".into());
        }
        Ok(m)
    }

    /// Everything but the weights `--mode s` keeps secret (the six ternary projections with their rotation signs,
    /// `in_proj_a`, `in_proj_b`, both RMSNorm weights, the conv taps and the gated-norm weight): those tensors are
    /// never read, and the fields are empty with their shapes kept. Read: `A_log` and `dt_bias`.
    pub fn load_public(dir: &Path) -> Result<Self, String> {
        let sh = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
        let absent = |rows: usize, cols: usize| TernaryProj { codes: Vec::new(), scales: Vec::new(), signs: Vec::new(), rows, cols };
        Ok(Self {
            ln_in: Vec::new(),
            ln_post: Vec::new(),
            qkv: absent(QKV, D),
            z: absent(VAL_DIM, D),
            a: Dense { w: Vec::new(), rows: NV, cols: D },
            b: Dense { w: Vec::new(), rows: NV, cols: D },
            conv: Vec::new(),
            a_log: read_f32(&sh, "linear_attn.A_log", NV)?,
            dt_bias: read_f32(&sh, "linear_attn.dt_bias", NV)?,
            norm_w: Vec::new(),
            out: absent(D, VAL_DIM),
            gate: absent(I, D),
            up: absent(I, D),
            down: absent(D, I),
        })
    }
}

/// Embedding rows of `ids` (2-bit affine, inverse-rotated: `x = signs * H(row) / 32`).
pub fn embed_rows(dir: &Path, ids: &[u32]) -> Result<Vec<f32>, String> {
    let sh = SafetensorsShard::open(&dir.join("embed_tokens.safetensors"))?;
    let rows: Vec<usize> = ids.iter().map(|&i| i as usize).collect();
    let words = u32s(&sh.read_rows_raw(&format!("{EMBED}weight"), &rows)?);
    let scales = u16s(&sh.read_rows_raw(&format!("{EMBED}scales"), &rows)?);
    let biases = u16s(&sh.read_rows_raw(&format!("{EMBED}biases"), &rows)?);
    let signs = signs_i8(&f32s(&sh.read_raw(&format!("{EMBED}signs"))?));
    let g = D / GROUP;
    let mut out = vec![0f32; ids.len() * D];
    let ones = vec![1i8; D];
    for r in 0..ids.len() {
        let row = &mut out[r * D..(r + 1) * D];
        for (w, &word) in words[r * D / 16..(r + 1) * D / 16].iter().enumerate() {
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

pub fn silu(x: f64) -> f64 {
    x / (1.0 + (-x).exp())
}

pub fn sigmoid(x: f64) -> f64 {
    1.0 / (1.0 + (-x).exp())
}

pub fn softplus(x: f64) -> f64 {
    if x > 20.0 { x } else { x.exp().ln_1p() }
}

pub fn rmsnorm(x: &[f32], w: &[f32], dim: usize) -> Vec<f32> {
    let mut out = vec![0f32; x.len()];
    for (xr, or) in x.chunks_exact(dim).zip(out.chunks_exact_mut(dim)) {
        let inv = 1.0 / (xr.iter().map(|&v| (v as f64).powi(2)).sum::<f64>() / dim as f64 + EPS).sqrt();
        for ((o, &v), &g) in or.iter_mut().zip(xr).zip(w) {
            *o = (v as f64 * inv * g as f64) as f32;
        }
    }
    out
}

/// Every intermediate of the reference forward (row-major `t x width`).
pub struct RefOut {
    pub t: usize,
    pub x0: Vec<f32>,
    pub xn1: Vec<f32>,
    pub qkv: Vec<f32>,
    pub conv_act: Vec<f32>,
    pub q: Vec<f32>,
    pub k: Vec<f32>,
    pub beta: Vec<f32>,
    pub g: Vec<f32>,
    pub core: Vec<f32>,
    pub gated: Vec<f32>,
    pub attn: Vec<f32>,
    pub h1: Vec<f32>,
    pub xn2: Vec<f32>,
    pub gate: Vec<f32>,
    pub act: Vec<f32>,
    pub down: Vec<f32>,
    pub y: Vec<f32>,
}

/// Causal depthwise conv1d (zero initial state) over `QKV` channels, then SiLU.
pub fn conv_silu(m: &Layer0, qkv: &[f32], t: usize) -> Vec<f32> {
    let mut out = vec![0f32; t * QKV];
    for r in 0..t {
        for ch in 0..QKV {
            let mut s = 0f64;
            for j in 0..CONV_K {
                if let Some(src) = (r + j).checked_sub(CONV_K - 1) {
                    s += qkv[src * QKV + ch] as f64 * m.conv[ch * CONV_K + j] as f64;
                }
            }
            out[r * QKV + ch] = silu(s) as f32;
        }
    }
    out
}

/// Gated delta rule, recurrent form from `S_0 = 0`; value head `h` reads key head `h / 3`.
pub fn gated_delta(q: &[f32], k: &[f32], v: &[f32], beta: &[f32], g: &[f32], t: usize) -> Vec<f32> {
    let mut core = vec![0f32; t * VAL_DIM];
    for h in 0..NV {
        let kh = h / (NV / NK);
        let mut st = vec![0f64; HD * HD]; // st[i * HD + j], i over key dim, j over value dim
        for r in 0..t {
            let qt = &q[r * KEY_DIM + kh * HD..r * KEY_DIM + (kh + 1) * HD];
            let kt = &k[r * KEY_DIM + kh * HD..r * KEY_DIM + (kh + 1) * HD];
            let vt = &v[r * VAL_DIM + h * HD..r * VAL_DIM + (h + 1) * HD];
            let dec = (g[r * NV + h] as f64).exp();
            let bt = beta[r * NV + h] as f64;
            for s in st.iter_mut() {
                *s *= dec;
            }
            let mut kv = [0f64; HD];
            for i in 0..HD {
                for j in 0..HD {
                    kv[j] += st[i * HD + j] * kt[i] as f64;
                }
            }
            let delta: [f64; HD] = std::array::from_fn(|j| (vt[j] as f64 - kv[j]) * bt);
            for i in 0..HD {
                for j in 0..HD {
                    st[i * HD + j] += kt[i] as f64 * delta[j];
                }
            }
            for j in 0..HD {
                let mut o = 0f64;
                for i in 0..HD {
                    o += st[i * HD + j] * qt[i] as f64;
                }
                core[r * VAL_DIM + h * HD + j] = o as f32;
            }
        }
    }
    core
}

pub fn reference_forward(m: &Layer0, x0: &[f32], t: usize) -> RefOut {
    let xn1 = rmsnorm(x0, &m.ln_in, D);
    let qkv = m.qkv.apply_rotated(&xn1, t);
    let z = m.z.apply_rotated(&xn1, t);
    let a = m.a.apply(&xn1, t);
    let b = m.b.apply(&xn1, t);
    let conv_act = conv_silu(m, &qkv, t);
    let (mut q, mut k, mut v) = (vec![0f32; t * KEY_DIM], vec![0f32; t * KEY_DIM], vec![0f32; t * VAL_DIM]);
    for r in 0..t {
        let row = &conv_act[r * QKV..(r + 1) * QKV];
        q[r * KEY_DIM..(r + 1) * KEY_DIM].copy_from_slice(&row[..KEY_DIM]);
        k[r * KEY_DIM..(r + 1) * KEY_DIM].copy_from_slice(&row[KEY_DIM..2 * KEY_DIM]);
        v[r * VAL_DIM..(r + 1) * VAL_DIM].copy_from_slice(&row[2 * KEY_DIM..]);
        for h in 0..NK {
            for (vec, scale) in [(&mut q, 1.0 / (HD as f64).sqrt()), (&mut k, 1.0)] {
                let s = &mut vec[r * KEY_DIM + h * HD..r * KEY_DIM + (h + 1) * HD];
                let inv = 1.0 / (s.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() + EPS).sqrt();
                for x in s.iter_mut() {
                    *x = (*x as f64 * inv * scale) as f32;
                }
            }
        }
    }
    let beta: Vec<f32> = b.iter().map(|&x| sigmoid(x as f64) as f32).collect();
    let g: Vec<f32> = (0..t * NV).map(|i| (-(m.a_log[i % NV] as f64).exp() * softplus(a[i] as f64 + m.dt_bias[i % NV] as f64)) as f32).collect();
    let core = gated_delta(&q, &k, &v, &beta, &g, t);
    let mut gated = core.clone();
    for (cr, zr) in gated.chunks_exact_mut(HD).zip(z.chunks_exact(HD)) {
        let inv = 1.0 / (cr.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / HD as f64 + EPS).sqrt();
        for ((c, &w), &zg) in cr.iter_mut().zip(&m.norm_w).zip(zr) {
            *c = (*c as f64 * inv * w as f64 * silu(zg as f64)) as f32;
        }
    }
    let attn = m.out.apply_rotated(&gated, t);
    let h1: Vec<f32> = x0.iter().zip(&attn).map(|(&a, &b)| a + b).collect();
    let xn2 = rmsnorm(&h1, &m.ln_post, D);
    let gate = m.gate.apply_rotated(&xn2, t);
    let up = m.up.apply_rotated(&xn2, t);
    let act: Vec<f32> = gate.iter().zip(&up).map(|(&g, &u)| (silu(g as f64) * u as f64) as f32).collect();
    let down = m.down.apply_rotated(&act, t);
    let y: Vec<f32> = h1.iter().zip(&down).map(|(&a, &b)| a + b).collect();
    RefOut { t, x0: x0.to_vec(), xn1, qkv, conv_act, q, k, beta, g, core, gated, attn, h1, xn2, gate, act, down, y }
}

/// Root path of token `i` (`parents[i] < i`, `u32::MAX` for none), from the first token to `i`.
pub fn root_path(parents: &[u32], i: usize) -> Vec<usize> {
    let mut p = vec![i];
    let mut k = parents[i];
    while k != u32::MAX {
        p.push(k as usize);
        k = parents[k as usize];
    }
    p.reverse();
    p
}

/// Reference forward of a token forest (a prompt chain and a draft tree in one batch): every token's row is the last
/// row of [`reference_forward`]'s chain recurrences run over that token's root path alone. The per-token stages (norms,
/// projections, gates, MLP) are computed once per token; the conv and the gated delta rule, the only stages that mix
/// tokens, run [`conv_silu`] and [`gated_delta`] on the gathered path. Nothing here knows about pairs or masks.
pub fn reference_forward_tree(m: &Layer0, x0: &[f32], parents: &[u32]) -> RefOut {
    let t = parents.len();
    let xn1 = rmsnorm(x0, &m.ln_in, D);
    let qkv = m.qkv.apply_rotated(&xn1, t);
    let z = m.z.apply_rotated(&xn1, t);
    let a = m.a.apply(&xn1, t);
    let b = m.b.apply(&xn1, t);
    let beta: Vec<f32> = b.iter().map(|&x| sigmoid(x as f64) as f32).collect();
    let g: Vec<f32> = (0..t * NV).map(|i| (-(m.a_log[i % NV] as f64).exp() * softplus(a[i] as f64 + m.dt_bias[i % NV] as f64)) as f32).collect();
    let gather = |v: &[f32], w: usize, path: &[usize]| -> Vec<f32> { path.iter().flat_map(|&r| v[r * w..(r + 1) * w].iter().copied()).collect() };
    let rows = par_map(t, |i| {
        let path = root_path(parents, i);
        let l = path.len();
        let ca = conv_silu(m, &gather(&qkv, QKV, &path), l);
        let (mut q, mut k, mut v) = (vec![0f32; l * KEY_DIM], vec![0f32; l * KEY_DIM], vec![0f32; l * VAL_DIM]);
        for r in 0..l {
            let row = &ca[r * QKV..(r + 1) * QKV];
            q[r * KEY_DIM..(r + 1) * KEY_DIM].copy_from_slice(&row[..KEY_DIM]);
            k[r * KEY_DIM..(r + 1) * KEY_DIM].copy_from_slice(&row[KEY_DIM..2 * KEY_DIM]);
            v[r * VAL_DIM..(r + 1) * VAL_DIM].copy_from_slice(&row[2 * KEY_DIM..]);
            for h in 0..NK {
                for (vec, scale) in [(&mut q, 1.0 / (HD as f64).sqrt()), (&mut k, 1.0)] {
                    let s = &mut vec[r * KEY_DIM + h * HD..r * KEY_DIM + (h + 1) * HD];
                    let inv = 1.0 / (s.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() + EPS).sqrt();
                    for x in s.iter_mut() {
                        *x = (*x as f64 * inv * scale) as f32;
                    }
                }
            }
        }
        let core = gated_delta(&q, &k, &v, &gather(&beta, NV, &path), &gather(&g, NV, &path), l);
        let last = l - 1;
        (ca[last * QKV..l * QKV].to_vec(), q[last * KEY_DIM..l * KEY_DIM].to_vec(), k[last * KEY_DIM..l * KEY_DIM].to_vec(), core[last * VAL_DIM..l * VAL_DIM].to_vec())
    });
    let (mut conv_act, mut q, mut k, mut core) = (Vec::new(), Vec::new(), Vec::new(), Vec::new());
    for (c, qq, kk, co) in rows {
        conv_act.extend(c);
        q.extend(qq);
        k.extend(kk);
        core.extend(co);
    }
    let mut gated = core.clone();
    for (cr, zr) in gated.chunks_exact_mut(HD).zip(z.chunks_exact(HD)) {
        let inv = 1.0 / (cr.iter().map(|&x| (x as f64).powi(2)).sum::<f64>() / HD as f64 + EPS).sqrt();
        for ((c, &w), &zg) in cr.iter_mut().zip(&m.norm_w).zip(zr) {
            *c = (*c as f64 * inv * w as f64 * silu(zg as f64)) as f32;
        }
    }
    let attn = m.out.apply_rotated(&gated, t);
    let h1: Vec<f32> = x0.iter().zip(&attn).map(|(&a, &b)| a + b).collect();
    let xn2 = rmsnorm(&h1, &m.ln_post, D);
    let gate = m.gate.apply_rotated(&xn2, t);
    let up = m.up.apply_rotated(&xn2, t);
    let act: Vec<f32> = gate.iter().zip(&up).map(|(&g, &u)| (silu(g as f64) * u as f64) as f32).collect();
    let down = m.down.apply_rotated(&act, t);
    let y: Vec<f32> = h1.iter().zip(&down).map(|(&a, &b)| a + b).collect();
    RefOut { t, x0: x0.to_vec(), xn1, qkv, conv_act, q, k, beta, g, core, gated, attn, h1, xn2, gate, act, down, y }
}

pub fn cosine(a: &[f32], b: &[f32]) -> f64 {
    let (mut ab, mut aa, mut bb) = (0f64, 0f64, 0f64);
    for (&x, &y) in a.iter().zip(b) {
        ab += x as f64 * y as f64;
        aa += (x as f64).powi(2);
        bb += (y as f64).powi(2);
    }
    ab / (aa.sqrt() * bb.sqrt()).max(1e-300)
}
