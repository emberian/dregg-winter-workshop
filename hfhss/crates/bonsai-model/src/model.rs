//! Real Bonsai 27B layer-0 weights and the `f64` reference forward of the full decoder block:
//! embedding -> RMSNorm -> Gated-DeltaNet (qkv/z/a/b projections, causal depthwise conv1d + SiLU, per-head L2
//! norm, gated delta rule, gated RMSNorm, out_proj) -> residual -> RMSNorm -> SwiGLU MLP -> residual.
//!
//! Semantics follow `transformers` `Qwen3_5GatedDeltaNet` / `Qwen3_5DecoderLayer` with the MLX-converted norm
//! weights of this pack (already `1 + w`), and the pack's Hadamard folding: every rotated projection reads
//! `H_1024 (signs * x) / 32`, the embedding rows are inverse-rotated (`runtime/runtime.py`).

use crate::hadamard::{f16_to_f32, signed_fwht_f32, BonsaiPacked, GROUP, HADAMARD_BLOCK};
use dark_3pc_core::par::par_map;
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

/// Tensor-name prefix of decoder layer `i` in the pack's `model.safetensors`.
pub fn layer_prefix(i: usize) -> String {
    format!("language_model.model.layers.{i}.")
}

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
    /// Layer 0's projection `name` (prefix `language_model.model.layers.0.`).
    pub fn load(sh: &SafetensorsShard, name: &str, rows: usize, cols: usize) -> Result<Self, String> {
        Self::load_named(sh, &format!("{LAYER}{name}"), rows, cols)
    }

    /// The projection whose tensors are `{stem}.weight`, `.scales`, `.biases`, `.signs`.
    pub fn load_named(sh: &SafetensorsShard, stem: &str, rows: usize, cols: usize) -> Result<Self, String> {
        let words = u32s(&sh.read_raw(&format!("{stem}.weight"))?);
        let scales = u16s(&sh.read_raw(&format!("{stem}.scales"))?);
        let biases = u16s(&sh.read_raw(&format!("{stem}.biases"))?);
        let signs = signs_i8(&f32s(&sh.read_raw(&format!("{stem}.signs"))?));
        let (codes, scales) = BonsaiPacked { rows, cols, words: &words, scales: &scales, biases: &biases }.ternary()?;
        if signs.len() != cols {
            return Err(format!("{stem}: {} signs for {cols} inputs", signs.len()));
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

/// The same projection as [`TernaryProj`] at two bits per weight: `words[j * cols / 16 + w]` holds the codes of
/// inputs `16 w .. 16 w + 16` of output `j`, two bits each (lane `l` at bits `2 l, 2 l + 1`), `code = weight + 1` in
/// `{0, 1, 2}` (the pack's affine `q * s + b` with `b = -s`). Loaded straight from the pack's words with the same
/// validation as [`BonsaiPacked::ternary`] (every bias is `-scale`, no code 3), never expanded to `i8` as a whole:
/// [`PackedTernary::apply`] unpacks one output row at a time and computes exactly [`TernaryProj::apply`]'s sums.
pub struct PackedTernary {
    pub words: Vec<u32>,
    pub scales: Vec<f32>,
    pub signs: Vec<i8>,
    pub rows: usize,
    pub cols: usize,
}

impl PackedTernary {
    pub fn load_named(sh: &SafetensorsShard, stem: &str, rows: usize, cols: usize) -> Result<Self, String> {
        if cols % GROUP != 0 {
            return Err(format!("{stem}: {cols} inputs, not a multiple of {GROUP}"));
        }
        let words = u32s(&sh.read_raw(&format!("{stem}.weight"))?);
        let scales = u16s(&sh.read_raw(&format!("{stem}.scales"))?);
        let biases = u16s(&sh.read_raw(&format!("{stem}.biases"))?);
        let signs = signs_i8(&f32s(&sh.read_raw(&format!("{stem}.signs"))?));
        if words.len() != rows * cols / 16 || scales.len() != rows * cols / GROUP || biases.len() != scales.len() {
            return Err(format!("{stem}: tensor shapes do not match {rows} x {cols}"));
        }
        for (&s, &b) in scales.iter().zip(&biases) {
            if s ^ 0x8000 != b && !(s & 0x7fff == 0 && b & 0x7fff == 0) {
                return Err(format!("{stem}: bias != -scale: not a ternary affine block"));
            }
        }
        if words.iter().any(|&w| w & (w >> 1) & 0x5555_5555 != 0) {
            return Err(format!("{stem}: code 3 present: not ternary"));
        }
        if signs.len() != cols {
            return Err(format!("{stem}: {} signs for {cols} inputs", signs.len()));
        }
        Ok(Self { words, scales: scales.iter().map(|&h| f16_to_f32(h)).collect(), signs, rows, cols })
    }

    /// Ternary weights of output row `j` (`out.len() == cols`), in `{-1, 0, 1}`.
    pub fn row_codes(&self, j: usize, out: &mut [i8]) {
        assert_eq!(out.len(), self.cols);
        let wpr = self.cols / 16;
        for (w, &word) in self.words[j * wpr..(j + 1) * wpr].iter().enumerate() {
            for lane in 0..16 {
                out[16 * w + lane] = ((word >> (2 * lane)) & 3) as i8 - 1;
            }
        }
    }

    /// `y = x W^T` for already-rotated `x` (`t x cols`): [`TernaryProj::apply`]'s arithmetic, bit for bit.
    pub fn apply(&self, x: &[f32], t: usize) -> Vec<f32> {
        let (n, k, g) = (self.rows, self.cols, self.cols / GROUP);
        let cols = par_map(n.div_ceil(64), |cb| {
            let (n0, n1) = (cb * 64, ((cb + 1) * 64).min(n));
            let mut out = vec![0f32; t * (n1 - n0)];
            let mut cr = vec![0i8; k];
            for j in n0..n1 {
                self.row_codes(j, &mut cr);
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

    /// Bytes held by the weights (words, scales, signs).
    pub fn bytes(&self) -> usize {
        4 * self.words.len() + 4 * self.scales.len() + self.signs.len()
    }
}

/// Object-safe dynamic projection interface for [`crate::backend::ClearProjectionBackend`].
pub trait DynProj: Sync {
    fn rows_dyn(&self) -> usize;
    fn cols_dyn(&self) -> usize;
    fn signs_dyn(&self) -> &[i8];
    fn apply_rows_dyn(&self, x: &[f32], t: usize) -> Vec<f32>;
    fn apply_rotated_block_dyn(&self, x: &[f32], t: usize, block: usize) -> Vec<f32> {
        let k = self.cols_dyn();
        let mut xr = x.to_vec();
        for r in 0..t {
            signed_fwht_f32(&mut xr[r * k..(r + 1) * k], self.signs_dyn(), block);
        }
        self.apply_rows_dyn(&xr, t)
    }
}

/// A rotated ternary projection as the full-model reference holds it: [`TernaryProj`] (one `i8` per weight) or
/// [`PackedTernary`] (two bits per weight); both compute the same `f32` outputs.
pub trait Proj: Sync + Sized {
    fn load_named(sh: &SafetensorsShard, stem: &str, rows: usize, cols: usize) -> Result<Self, String>;
    fn rows(&self) -> usize;
    fn cols(&self) -> usize;
    fn signs(&self) -> &[i8];
    fn apply(&self, x: &[f32], t: usize) -> Vec<f32>;
    /// Rotate with an explicit Hadamard block size (`512` for 2B, `1024` for 27B), then apply.
    fn apply_rotated_block(&self, x: &[f32], t: usize, block: usize) -> Vec<f32> {
        let k = self.cols();
        let mut xr = x.to_vec();
        for r in 0..t {
            signed_fwht_f32(&mut xr[r * k..(r + 1) * k], self.signs(), block);
        }
        self.apply(&xr, t)
    }
    /// Rotate (`H_1024 (signs * x) / 32` per row), then apply.
    fn apply_rotated(&self, x: &[f32], t: usize) -> Vec<f32> {
        self.apply_rotated_block(x, t, HADAMARD_BLOCK)
    }
}

impl<P: Proj> DynProj for P {
    fn rows_dyn(&self) -> usize {
        self.rows()
    }
    fn cols_dyn(&self) -> usize {
        self.cols()
    }
    fn signs_dyn(&self) -> &[i8] {
        self.signs()
    }
    fn apply_rows_dyn(&self, x: &[f32], t: usize) -> Vec<f32> {
        self.apply(x, t)
    }
}

impl Proj for TernaryProj {
    fn load_named(sh: &SafetensorsShard, stem: &str, rows: usize, cols: usize) -> Result<Self, String> {
        TernaryProj::load_named(sh, stem, rows, cols)
    }
    fn rows(&self) -> usize {
        self.rows
    }
    fn cols(&self) -> usize {
        self.cols
    }
    fn signs(&self) -> &[i8] {
        &self.signs
    }
    fn apply(&self, x: &[f32], t: usize) -> Vec<f32> {
        TernaryProj::apply(self, x, t)
    }
}

impl Proj for PackedTernary {
    fn load_named(sh: &SafetensorsShard, stem: &str, rows: usize, cols: usize) -> Result<Self, String> {
        PackedTernary::load_named(sh, stem, rows, cols)
    }
    fn rows(&self) -> usize {
        self.rows
    }
    fn cols(&self) -> usize {
        self.cols
    }
    fn signs(&self) -> &[i8] {
        &self.signs
    }
    fn apply(&self, x: &[f32], t: usize) -> Vec<f32> {
        PackedTernary::apply(self, x, t)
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

/// One Gated-DeltaNet decoder layer (layer 0 through [`Layer0::load`], any `i % 4 != 3` through
/// [`Layer0::load_layer`] / [`Layer0::load_layer_as`]), its projections held as `P`.
pub struct Layer0<P = TernaryProj> {
    pub ln_in: Vec<f32>,
    pub ln_post: Vec<f32>,
    pub qkv: P,
    pub z: P,
    pub a: Dense,
    pub b: Dense,
    /// `conv[ch * 4 + j]`: tap `j` multiplies `x[t - 3 + j]`.
    pub conv: Vec<f32>,
    pub a_log: Vec<f32>,
    pub dt_bias: Vec<f32>,
    pub norm_w: Vec<f32>,
    pub out: P,
    pub gate: P,
    pub up: P,
    pub down: P,
    /// Whether `out` (`ssm_out.weight`) stores value heads in grouped order (`kh * ratio + r`)
    /// rather than tiled order (`r * nk + kh`), matching `prism.hadamard.gdn_v_grouped`.
    pub gdn_v_grouped: bool,
}

fn read_f32(sh: &SafetensorsShard, name: &str, n: usize) -> Result<Vec<f32>, String> {
    read_f32_named(sh, &format!("{LAYER}{name}"), n)
}

/// A whole `F32` tensor of `n` values.
pub fn read_f32_named(sh: &SafetensorsShard, name: &str, n: usize) -> Result<Vec<f32>, String> {
    let v = f32s(&sh.read_raw(name)?);
    if v.len() != n {
        return Err(format!("{name}: {} values, expected {n}", v.len()));
    }
    Ok(v)
}

/// `layer_types[i]` of the 64-layer pack: every fourth layer (`i % 4 == 3`) is full attention.
pub fn is_full_attention(i: usize) -> bool {
    i % 4 == 3
}

impl<P: Proj> Layer0<P> {
    /// Gated-DeltaNet layer `i` of `sh` (the pack's `model.safetensors`, or `layer0_real.safetensors` for `i = 0`)
    /// with its projections as `P`.
    pub fn load_layer_as(sh: &SafetensorsShard, i: usize) -> Result<Self, String> {
        if is_full_attention(i) {
            return Err(format!("layer {i} is a full-attention layer, not Gated-DeltaNet"));
        }
        let pre = layer_prefix(i);
        let f = |name: &str, n: usize| read_f32_named(sh, &format!("{pre}{name}"), n);
        let pr = |name: &str, rows: usize, cols: usize| P::load_named(sh, &format!("{pre}{name}"), rows, cols);
        let m = Self {
            ln_in: f("input_layernorm.weight", D)?,
            ln_post: f("post_attention_layernorm.weight", D)?,
            qkv: pr("linear_attn.in_proj_qkv", QKV, D)?,
            z: pr("linear_attn.in_proj_z", VAL_DIM, D)?,
            a: Dense { w: f("linear_attn.in_proj_a.weight", NV * D)?, rows: NV, cols: D },
            b: Dense { w: f("linear_attn.in_proj_b.weight", NV * D)?, rows: NV, cols: D },
            conv: f("linear_attn.conv1d.weight", QKV * CONV_K)?,
            a_log: f("linear_attn.A_log", NV)?,
            dt_bias: f("linear_attn.dt_bias", NV)?,
            norm_w: f("linear_attn.norm.weight", HD)?,
            out: pr("linear_attn.out_proj", D, VAL_DIM)?,
            gate: pr("mlp.gate_proj", I, D)?,
            up: pr("mlp.up_proj", I, D)?,
            down: pr("mlp.down_proj", D, I)?,
            gdn_v_grouped: false,
        };
        if m.gate.signs() != m.up.signs() {
            return Err(format!("layer {i}: gate/up rotations differ"));
        }
        Ok(m)
    }
}

impl Layer0 {
    pub fn load(dir: &Path) -> Result<Self, String> {
        let sh = SafetensorsShard::open(&dir.join("layer0_real.safetensors"))?;
        Self::load_layer(&sh, 0)
    }

    /// Gated-DeltaNet layer `i` with `i8` codes ([`Layer0::load_layer_as`] at [`TernaryProj`]).
    pub fn load_layer(sh: &SafetensorsShard, i: usize) -> Result<Self, String> {
        Self::load_layer_as(sh, i)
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
            gdn_v_grouped: false,
        })
    }
}

/// Post-attention RMSNorm and SwiGLU MLP of any decoder layer.
pub struct Mlp<P = TernaryProj> {
    pub ln_post: Vec<f32>,
    pub gate: P,
    pub up: P,
    pub down: P,
}

impl<P: Proj> Mlp<P> {
    pub fn load_as(sh: &SafetensorsShard, i: usize) -> Result<Self, String> {
        let pre = layer_prefix(i);
        let m = Self {
            ln_post: read_f32_named(sh, &format!("{pre}post_attention_layernorm.weight"), D)?,
            gate: P::load_named(sh, &format!("{pre}mlp.gate_proj"), I, D)?,
            up: P::load_named(sh, &format!("{pre}mlp.up_proj"), I, D)?,
            down: P::load_named(sh, &format!("{pre}mlp.down_proj"), D, I)?,
        };
        if m.gate.signs() != m.up.signs() {
            return Err(format!("layer {i}: gate/up rotations differ"));
        }
        Ok(m)
    }
}

pub const ATTN_HEADS: usize = 24;
pub const ATTN_KV_HEADS: usize = 4;
pub const ATTN_HD: usize = 256;
/// `q_proj` rows: per query head, 256 query rows then 256 output-gate rows.
pub const ATTN_Q_ROWS: usize = 2 * ATTN_HEADS * ATTN_HD; // 12288
pub const ATTN_KV_DIM: usize = ATTN_KV_HEADS * ATTN_HD; // 1024
pub const ATTN_O_DIM: usize = ATTN_HEADS * ATTN_HD; // 6144

/// The full-attention mixer of a layer `i % 4 == 3` (reference only): input RMSNorm, `q_proj` (query and sigmoid output
/// gate interleaved per head), `k_proj`, `v_proj`, per-head `q_norm`/`k_norm` (MLX weights, already `1 + w`), `o_proj`.
pub struct AttnRef<P = TernaryProj> {
    pub ln_in: Vec<f32>,
    pub q: P,
    pub k: P,
    pub v: P,
    pub o: P,
    pub q_norm: Vec<f32>,
    pub k_norm: Vec<f32>,
}

impl<P: Proj> AttnRef<P> {
    pub fn load_as(sh: &SafetensorsShard, i: usize) -> Result<Self, String> {
        if !is_full_attention(i) {
            return Err(format!("layer {i} is a Gated-DeltaNet layer, not full attention"));
        }
        let pre = layer_prefix(i);
        let pr = |name: &str, rows: usize, cols: usize| P::load_named(sh, &format!("{pre}self_attn.{name}"), rows, cols);
        Ok(Self {
            ln_in: read_f32_named(sh, &format!("{pre}input_layernorm.weight"), D)?,
            q: pr("q_proj", ATTN_Q_ROWS, D)?,
            k: pr("k_proj", ATTN_KV_DIM, D)?,
            v: pr("v_proj", ATTN_KV_DIM, D)?,
            o: pr("o_proj", D, ATTN_O_DIM)?,
            q_norm: read_f32_named(sh, &format!("{pre}self_attn.q_norm.weight"), ATTN_HD)?,
            k_norm: read_f32_named(sh, &format!("{pre}self_attn.k_norm.weight"), ATTN_HD)?,
        })
    }
}

/// Embedding rows of `ids` (2-bit affine, inverse-rotated: `x = signs * H(row) / 32`).
pub fn embed_rows(dir: &Path, ids: &[u32]) -> Result<Vec<f32>, String> {
    let sh = SafetensorsShard::open(&dir.join("embed_tokens.safetensors"))?;
    embed_rows_from(&sh, ids)
}

/// [`embed_rows`] from an open shard holding `language_model.model.embed_tokens.*` (the split embedding file or the
/// pack's `model.safetensors`).
pub fn embed_rows_from(sh: &SafetensorsShard, ids: &[u32]) -> Result<Vec<f32>, String> {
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

/// Reorder a gated GDN readout from tiled value-head order (`r * nk + kh`) to grouped order
/// (`kh * ratio + r`) when `gdn_v_grouped && nv > nk` (matching `prism.hadamard.gdn_v_grouped`);
/// returns `gated` unchanged when `!gdn_v_grouped` or `nv == nk` (2B).
pub fn reorder_gdn_v_for_ssm_out(
    gated: &[f32],
    t: usize,
    nk: usize,
    nv: usize,
    hd: usize,
    gdn_v_grouped: bool,
) -> Vec<f32> {
    let ratio = nv / nk.max(1);
    if !gdn_v_grouped || ratio <= 1 {
        return gated.to_vec();
    }
    let val_dim = nv * hd;
    assert_eq!(gated.len(), t * val_dim);
    let mut grouped = vec![0f32; gated.len()];
    for (src_row, dst_row) in gated.chunks_exact(val_dim).zip(grouped.chunks_exact_mut(val_dim)) {
        for kh in 0..nk {
            for r in 0..ratio {
                let src = (r * nk + kh) * hd;
                let dst = (kh * ratio + r) * hd;
                dst_row[dst..dst + hd].copy_from_slice(&src_row[src..src + hd]);
            }
        }
    }
    grouped
}

/// Gated delta rule, recurrent form from `S_0 = 0`; tiled value head `h` reads key head `h % NK`.
pub fn gated_delta(q: &[f32], k: &[f32], v: &[f32], beta: &[f32], g: &[f32], t: usize) -> Vec<f32> {
    let mut core = vec![0f32; t * VAL_DIM];
    for h in 0..NV {
        let kh = h % NK;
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
    let gated_out = reorder_gdn_v_for_ssm_out(&gated, t, NK, NV, HD, m.gdn_v_grouped);
    let attn = m.out.apply_rotated(&gated_out, t);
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
    let gated_out = reorder_gdn_v_for_ssm_out(&gated, t, NK, NV, HD, m.gdn_v_grouped);
    let attn = m.out.apply_rotated(&gated_out, t);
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
