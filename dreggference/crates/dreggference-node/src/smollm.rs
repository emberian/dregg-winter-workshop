// SPDX-License-Identifier: Apache-2.0 OR MIT
//! The client half and the quantizer of a pure-Rust `SmolLM2-135M-Instruct` runner, taken from
//! `dragons-breath-condenser::tiny_llm`: config, safetensors, byte-level BPE tokenizer, the
//! non-projection weights (embedding, RMSNorm, RoPE, KV cache) and symmetric per-output-column
//! integer quantization of the seven projections of a block.
//!
//! The transformer step asks a [`Linear`] for every fused projection ([`Group`]). [`QuantLinear`] quantizes the
//! activation rows to `int8` with one scale per row, hands them to an [`IntBackend`], which returns
//! exact integer matrix products, and rescales. [`ClearBackend`] computes them in process; the
//! confidential chat pipeline computes the same integers on a remote worker.

use std::collections::HashMap;
use std::fs::File;
use std::io::Read;
use std::path::Path;

// ---------------------------------------------------------------------------------------------
// Errors
// ---------------------------------------------------------------------------------------------

#[derive(Debug)]
pub enum LlmError {
    Io(std::io::Error),
    Json(serde_json::Error),
    Format(String),
    Bound(String),
    Backend(String),
}

impl std::fmt::Display for LlmError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LlmError::Io(e) => write!(f, "io error: {e}"),
            LlmError::Json(e) => write!(f, "json error: {e}"),
            LlmError::Format(s) => write!(f, "format error: {s}"),
            LlmError::Bound(s) => write!(f, "accumulator bound: {s}"),
            LlmError::Backend(s) => write!(f, "backend error: {s}"),
        }
    }
}

impl std::error::Error for LlmError {}

impl From<std::io::Error> for LlmError {
    fn from(e: std::io::Error) -> Self {
        LlmError::Io(e)
    }
}
impl From<serde_json::Error> for LlmError {
    fn from(e: serde_json::Error) -> Self {
        LlmError::Json(e)
    }
}

fn fmt_err<T>(s: impl Into<String>) -> Result<T, LlmError> {
    Err(LlmError::Format(s.into()))
}
// ---------------------------------------------------------------------------------------------
// Config
// ---------------------------------------------------------------------------------------------

#[derive(Clone, Debug)]
pub struct LlamaConfig {
    pub hidden: usize,
    pub intermediate: usize,
    pub layers: usize,
    pub heads: usize,
    pub kv_heads: usize,
    pub head_dim: usize,
    pub vocab: usize,
    pub rope_theta: f64,
    pub rms_eps: f32,
    pub eos: Vec<u32>,
}

impl LlamaConfig {
    pub fn from_json(text: &str) -> Result<Self, LlmError> {
        let v: serde_json::Value = serde_json::from_str(text)?;
        let u = |k: &str| -> Result<usize, LlmError> {
            v[k].as_u64()
                .map(|x| x as usize)
                .ok_or_else(|| LlmError::Format(format!("config missing {k}")))
        };
        let f = |k: &str| -> Result<f64, LlmError> {
            v[k].as_f64().ok_or_else(|| LlmError::Format(format!("config missing {k}")))
        };
        let hidden = u("hidden_size")?;
        let heads = u("num_attention_heads")?;
        let head_dim = v["head_dim"].as_u64().map(|x| x as usize).unwrap_or(hidden / heads);
        if v["tie_word_embeddings"].as_bool() != Some(true) {
            return fmt_err("only tied embeddings are supported");
        }
        let mut eos = vec![];
        if let Some(e) = v["eos_token_id"].as_u64() {
            eos.push(e as u32);
        }
        Ok(LlamaConfig {
            hidden,
            intermediate: u("intermediate_size")?,
            layers: u("num_hidden_layers")?,
            heads,
            kv_heads: u("num_key_value_heads")?,
            head_dim,
            vocab: u("vocab_size")?,
            rope_theta: f("rope_theta")?,
            rms_eps: f("rms_norm_eps")? as f32,
            eos,
        })
    }
    pub fn q_dim(&self) -> usize {
        self.heads * self.head_dim
    }
    pub fn kv_dim(&self) -> usize {
        self.kv_heads * self.head_dim
    }
}
/// The seven quantized projections of a Llama block.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Proj {
    Q,
    K,
    V,
    O,
    Gate,
    Up,
    Down,
}

impl Proj {
    pub const ALL: [Proj; 7] = [Proj::Q, Proj::K, Proj::V, Proj::O, Proj::Gate, Proj::Up, Proj::Down];
    pub fn index(self) -> usize {
        self as usize
    }
    pub fn name(self) -> &'static str {
        match self {
            Proj::Q => "q_proj",
            Proj::K => "k_proj",
            Proj::V => "v_proj",
            Proj::O => "o_proj",
            Proj::Gate => "gate_proj",
            Proj::Up => "up_proj",
            Proj::Down => "down_proj",
        }
    }
    fn tensor_name(self, layer: usize) -> String {
        match self {
            Proj::Q | Proj::K | Proj::V | Proj::O => {
                format!("model.layers.{layer}.self_attn.{}.weight", self.name())
            }
            _ => format!("model.layers.{layer}.mlp.{}.weight", self.name()),
        }
    }
    /// `(outputs, inputs)` of the projection.
    pub fn dims(self, c: &LlamaConfig) -> (usize, usize) {
        match self {
            Proj::Q => (c.q_dim(), c.hidden),
            Proj::K | Proj::V => (c.kv_dim(), c.hidden),
            Proj::O => (c.hidden, c.q_dim()),
            Proj::Gate | Proj::Up => (c.intermediate, c.hidden),
            Proj::Down => (c.hidden, c.intermediate),
        }
    }
}
// ---------------------------------------------------------------------------------------------
// Safetensors
// ---------------------------------------------------------------------------------------------

struct TensorInfo {
    dtype: String,
    shape: Vec<usize>,
    start: usize,
    end: usize,
}

/// A safetensors file held in memory with a parsed header.
pub struct Checkpoint {
    data: Vec<u8>,
    base: usize,
    tensors: HashMap<String, TensorInfo>,
}

fn bf16_to_f32(b: [u8; 2]) -> f32 {
    f32::from_bits((u16::from_le_bytes(b) as u32) << 16)
}
fn f16_to_f32(h: u16) -> f32 {
    let sign = ((h >> 15) & 1) as u32;
    let exp = ((h >> 10) & 0x1f) as u32;
    let man = (h & 0x3ff) as u32;
    let bits = if exp == 0 {
        if man == 0 {
            sign << 31
        } else {
            let mut e = 127 - 15 + 1;
            let mut m = man;
            while m & 0x400 == 0 {
                m <<= 1;
                e -= 1;
            }
            (sign << 31) | ((e as u32) << 23) | ((m & 0x3ff) << 13)
        }
    } else if exp == 31 {
        (sign << 31) | (0xff << 23) | (man << 13)
    } else {
        (sign << 31) | ((exp + 127 - 15) << 23) | (man << 13)
    };
    f32::from_bits(bits)
}
impl Checkpoint {
    pub fn open(path: &Path) -> Result<Self, LlmError> {
        let mut data = Vec::new();
        File::open(path)?.read_to_end(&mut data)?;
        if data.len() < 8 {
            return fmt_err("safetensors too short");
        }
        let n = u64::from_le_bytes(data[..8].try_into().unwrap()) as usize;
        if 8 + n > data.len() {
            return fmt_err("safetensors header overruns file");
        }
        let header: serde_json::Value = serde_json::from_slice(&data[8..8 + n])?;
        let obj = header.as_object().ok_or_else(|| LlmError::Format("header not an object".into()))?;
        let mut tensors = HashMap::new();
        for (k, v) in obj {
            if k == "__metadata__" {
                continue;
            }
            let offs = v["data_offsets"].as_array().ok_or_else(|| LlmError::Format(format!("{k}: no offsets")))?;
            let start = offs[0].as_u64().unwrap_or(0) as usize;
            let end = offs[1].as_u64().unwrap_or(0) as usize;
            let shape = v["shape"]
                .as_array()
                .map(|a| a.iter().map(|x| x.as_u64().unwrap_or(0) as usize).collect())
                .unwrap_or_default();
            let dtype = v["dtype"].as_str().unwrap_or("").to_string();
            if 8 + n + end > data.len() || start > end {
                return fmt_err(format!("{k}: offsets out of range"));
            }
            tensors.insert(k.clone(), TensorInfo { dtype, shape, start, end });
        }
        Ok(Checkpoint { data, base: 8 + n, tensors })
    }

    pub fn shape(&self, name: &str) -> Option<&[usize]> {
        self.tensors.get(name).map(|t| t.shape.as_slice())
    }

    /// Raw little-endian bytes of a tensor, for dtypes without an `f32` conversion (e.g. `U32`).
    pub fn raw(&self, name: &str) -> Result<&[u8], LlmError> {
        let t = self.tensors.get(name).ok_or_else(|| LlmError::Format(format!("missing tensor {name}")))?;
        Ok(&self.data[self.base + t.start..self.base + t.end])
    }

    /// Read a tensor as `f32` (from BF16, F16 or F32).
    pub fn f32(&self, name: &str) -> Result<Vec<f32>, LlmError> {
        let t = self.tensors.get(name).ok_or_else(|| LlmError::Format(format!("missing tensor {name}")))?;
        let bytes = &self.data[self.base + t.start..self.base + t.end];
        Ok(match t.dtype.as_str() {
            "BF16" => bytes.chunks_exact(2).map(|c| bf16_to_f32([c[0], c[1]])).collect(),
            "F16" => bytes.chunks_exact(2).map(|c| f16_to_f32(u16::from_le_bytes([c[0], c[1]]))).collect(),
            "F32" => bytes.chunks_exact(4).map(|c| f32::from_le_bytes([c[0], c[1], c[2], c[3]])).collect(),
            d => return fmt_err(format!("{name}: unsupported dtype {d}")),
        })
    }

    /// A safetensors file holding only `names`, copied byte for byte.
    pub fn subset(&self, names: &[String]) -> Result<Vec<u8>, LlmError> {
        let mut header = serde_json::Map::new();
        let mut body = Vec::new();
        for name in names {
            let t = self.tensors.get(name).ok_or_else(|| LlmError::Format(format!("missing tensor {name}")))?;
            let start = body.len();
            body.extend_from_slice(&self.data[self.base + t.start..self.base + t.end]);
            header.insert(
                name.clone(),
                serde_json::json!({ "dtype": t.dtype, "shape": t.shape, "data_offsets": [start, body.len()] }),
            );
        }
        let header = serde_json::to_vec(&header)?;
        let mut out = (header.len() as u64).to_le_bytes().to_vec();
        out.extend_from_slice(&header);
        out.extend_from_slice(&body);
        Ok(out)
    }

    pub fn names(&self) -> impl Iterator<Item = &str> {
        self.tensors.keys().map(String::as_str)
    }
}

// ---------------------------------------------------------------------------------------------
// Tokenizer (byte-level BPE)
// ---------------------------------------------------------------------------------------------

fn byte_to_char_table() -> [char; 256] {
    let mut keep = vec![];
    keep.extend(b'!'..=b'~');
    keep.extend(0xa1u8..=0xac);
    keep.extend(0xaeu8..=0xff);
    let mut table = ['\0'; 256];
    let mut n = 0u32;
    for b in 0..=255u8 {
        table[b as usize] = if keep.contains(&b) {
            b as char
        } else {
            let c = char::from_u32(256 + n).unwrap();
            n += 1;
            c
        };
    }
    table
}

pub struct Tokenizer {
    vocab: HashMap<String, u32>,
    id_to_tok: Vec<String>,
    ranks: HashMap<(String, String), usize>,
    specials: Vec<(String, u32)>,
    b2c: [char; 256],
    c2b: HashMap<char, u8>,
}

impl Tokenizer {
    pub fn from_json(text: &str) -> Result<Self, LlmError> {
        let v: serde_json::Value = serde_json::from_str(text)?;
        let model = &v["model"];
        if model["type"].as_str() != Some("BPE") {
            return fmt_err("tokenizer model is not BPE");
        }
        let mut vocab = HashMap::new();
        let mut size = 0usize;
        for (k, id) in model["vocab"].as_object().ok_or_else(|| LlmError::Format("no vocab".into()))? {
            let id = id.as_u64().unwrap_or(0) as u32;
            size = size.max(id as usize + 1);
            vocab.insert(k.clone(), id);
        }
        let mut specials = vec![];
        for t in v["added_tokens"].as_array().into_iter().flatten() {
            let id = t["id"].as_u64().unwrap_or(0) as u32;
            let content = t["content"].as_str().unwrap_or("").to_string();
            size = size.max(id as usize + 1);
            vocab.insert(content.clone(), id);
            if t["special"].as_bool().unwrap_or(false) {
                specials.push((content, id));
            }
        }
        let mut id_to_tok = vec![String::new(); size];
        for (k, &id) in &vocab {
            id_to_tok[id as usize] = k.clone();
        }
        let mut ranks = HashMap::new();
        for (i, m) in model["merges"].as_array().into_iter().flatten().enumerate() {
            let pair = match m {
                serde_json::Value::String(s) => {
                    let (a, b) = s.split_once(' ').ok_or_else(|| LlmError::Format("bad merge".into()))?;
                    (a.to_string(), b.to_string())
                }
                serde_json::Value::Array(a) if a.len() == 2 => {
                    (a[0].as_str().unwrap_or("").to_string(), a[1].as_str().unwrap_or("").to_string())
                }
                _ => return fmt_err("bad merge entry"),
            };
            ranks.entry(pair).or_insert(i);
        }
        let b2c = byte_to_char_table();
        let c2b = b2c.iter().enumerate().map(|(b, &c)| (c, b as u8)).collect();
        Ok(Tokenizer { vocab, id_to_tok, ranks, specials, b2c, c2b })
    }

    pub fn token_id(&self, content: &str) -> Option<u32> {
        self.vocab.get(content).copied()
    }

    fn bpe(&self, piece: &str) -> Vec<u32> {
        let mut parts: Vec<String> = piece.chars().map(|c| c.to_string()).collect();
        loop {
            let mut best: Option<(usize, usize)> = None;
            for i in 0..parts.len().saturating_sub(1) {
                if let Some(&r) = self.ranks.get(&(parts[i].clone(), parts[i + 1].clone())) {
                    if best.map_or(true, |(br, _)| r < br) {
                        best = Some((r, i));
                    }
                }
            }
            match best {
                None => break,
                Some((_, i)) => {
                    let merged = format!("{}{}", parts[i], parts[i + 1]);
                    parts[i] = merged;
                    parts.remove(i + 1);
                }
            }
        }
        parts.iter().filter_map(|p| self.vocab.get(p).copied()).collect()
    }

    /// Split a text run without special tokens into the pieces the GPT-2 style pre-tokenizer
    /// (digits isolated individually, then the ByteLevel regex) would produce.
    fn pretokenize(text: &str) -> Vec<String> {
        let chars: Vec<char> = text.chars().collect();
        let mut out = vec![];
        let n = chars.len();
        let mut i = 0;
        let is_l = |c: char| c.is_alphabetic();
        let is_n = |c: char| c.is_numeric();
        let is_o = |c: char| !c.is_whitespace() && !c.is_alphabetic() && !c.is_numeric();
        while i < n {
            let c = chars[i];
            if is_n(c) {
                out.push(c.to_string());
                i += 1;
                continue;
            }
            let start = i;
            let mut j = i;
            if c == '\'' && i + 1 < n {
                let rest: String = chars[i + 1..n.min(i + 3)].iter().collect();
                let hit = if rest.starts_with("ll") || rest.starts_with("re") || rest.starts_with("ve") {
                    Some(3)
                } else if rest.starts_with(['s', 't', 'm', 'd']) {
                    Some(2)
                } else {
                    None
                };
                if let Some(len) = hit {
                    out.push(chars[i..i + len].iter().collect());
                    i += len;
                    continue;
                }
            }
            if c == ' ' && i + 1 < n && !chars[i + 1].is_whitespace() {
                j += 1;
            }
            let lead = chars[j.min(n - 1)];
            if j < n && is_l(lead) {
                while j < n && is_l(chars[j]) {
                    j += 1;
                }
            } else if j < n && is_o(lead) {
                while j < n && is_o(chars[j]) {
                    j += 1;
                }
            } else {
                // Whitespace run (a lone leading space before a digit also lands here).
                let mut k = i;
                while k < n && chars[k].is_whitespace() {
                    k += 1;
                }
                if k > i {
                    j = if k < n && k - i > 1 { k - 1 } else { k };
                } else {
                    j = i + 1;
                }
            }
            out.push(chars[start..j].iter().collect());
            i = j;
        }
        out
    }

    fn encode_plain(&self, text: &str, out: &mut Vec<u32>) {
        for piece in Self::pretokenize(text) {
            let mapped: String = piece.bytes().map(|b| self.b2c[b as usize]).collect();
            out.extend(self.bpe(&mapped));
        }
    }

    /// Encode text; special-token literals such as `<|im_start|>` map to their ids.
    pub fn encode(&self, text: &str) -> Vec<u32> {
        let mut out = vec![];
        let mut rest = text;
        'outer: while !rest.is_empty() {
            let mut best: Option<(usize, &str, u32)> = None;
            for (s, id) in &self.specials {
                if let Some(p) = rest.find(s.as_str()) {
                    if best.map_or(true, |(bp, bs, _)| p < bp || (p == bp && s.len() > bs.len())) {
                        best = Some((p, s, *id));
                    }
                }
            }
            match best {
                Some((p, s, id)) => {
                    self.encode_plain(&rest[..p], &mut out);
                    out.push(id);
                    rest = &rest[p + s.len()..];
                    continue 'outer;
                }
                None => {
                    self.encode_plain(rest, &mut out);
                    break;
                }
            }
        }
        out
    }

    /// Bytes of one token (special tokens as their literal text).
    pub fn token_bytes(&self, id: u32) -> Vec<u8> {
        let s = match self.id_to_tok.get(id as usize) {
            Some(s) => s,
            None => return vec![],
        };
        if self.specials.iter().any(|(c, i)| *i == id && c == s) {
            return s.as_bytes().to_vec();
        }
        s.chars().filter_map(|c| self.c2b.get(&c).copied()).collect()
    }

    pub fn decode(&self, ids: &[u32]) -> String {
        let bytes: Vec<u8> = ids.iter().flat_map(|&i| self.token_bytes(i)).collect();
        String::from_utf8_lossy(&bytes).into_owned()
    }
}

/// The SmolLM2 chat template (ChatML with the default system message) for a single user turn,
/// ending with the assistant header so generation continues from there.
pub fn chat_prompt(user: &str) -> String {
    format!(
        "<|im_start|>system\nYou are a helpful AI assistant named SmolLM, trained by Hugging Face<|im_end|>\n<|im_start|>user\n{user}<|im_end|>\n<|im_start|>assistant\n"
    )
}
// ---------------------------------------------------------------------------------------------
// Float kernels (fixed evaluation order)
// ---------------------------------------------------------------------------------------------

/// Dot product with eight independent lanes combined in a fixed order.
fn dot(a: &[f32], b: &[f32]) -> f32 {
    debug_assert_eq!(a.len(), b.len());
    let mut acc = [0f32; 8];
    let ca = a.chunks_exact(8);
    let cb = b.chunks_exact(8);
    let (ra, rb) = (ca.remainder(), cb.remainder());
    for (x, y) in ca.zip(cb) {
        for l in 0..8 {
            acc[l] += x[l] * y[l];
        }
    }
    let mut s = ((acc[0] + acc[4]) + (acc[1] + acc[5])) + ((acc[2] + acc[6]) + (acc[3] + acc[7]));
    for (x, y) in ra.iter().zip(rb) {
        s += x * y;
    }
    s
}

/// `y = W x` for row-major `W` of shape `[out, inp]`.
fn matvec(w: &[f32], inp: usize, x: &[f32]) -> Vec<f32> {
    w.chunks_exact(inp).map(|row| dot(row, x)).collect()
}

fn rmsnorm(x: &[f32], g: &[f32], eps: f32) -> Vec<f32> {
    let ss: f32 = dot(x, x);
    let inv = 1.0 / (ss / x.len() as f32 + eps).sqrt();
    x.iter().zip(g).map(|(v, w)| v * inv * w).collect()
}

fn silu(x: f32) -> f32 {
    x / (1.0 + (-x).exp())
}
// ---------------------------------------------------------------------------------------------
// Quantization
// ---------------------------------------------------------------------------------------------

/// Signed weight width of the projections.
pub const WEIGHT_BITS: u32 = 6;
/// Signed activation width.
pub const ACT_BITS: u32 = 8;

/// A projection quantized to integers, stored output-column-major: column `j` (one output) is the
/// contiguous run `w[j*inp..(j+1)*inp]`.
pub struct QuantMatrix {
    pub out: usize,
    pub inp: usize,
    pub w: Vec<i8>,
    /// One scale per output column: the real weight is `w * scale[j]`.
    pub scale: Vec<f32>,
}

impl QuantMatrix {
    /// Symmetric per-output-column quantization with a clipping search minimizing squared error.
    pub fn quantize(w: &[f32], out: usize, inp: usize, bits: u32) -> QuantMatrix {
        assert_eq!(w.len(), out * inp);
        let qmax = ((1i32 << (bits - 1)) - 1) as f32;
        let mut q = vec![0i8; out * inp];
        let mut scale = vec![0f32; out];
        let clips = [1.0f32, 0.97, 0.94, 0.9, 0.86, 0.82, 0.78, 0.74, 0.7, 0.65, 0.6, 0.55, 0.5];
        let mut trial = vec![0i8; inp];
        for j in 0..out {
            let row = &w[j * inp..(j + 1) * inp];
            let amax = row.iter().fold(0f32, |m, v| m.max(v.abs()));
            if amax == 0.0 {
                scale[j] = 1.0;
                continue;
            }
            let mut best = (f32::INFINITY, 0f32);
            for &c in &clips {
                let mut s = c * amax / qmax;
                for _ in 0..2 {
                    let (mut num, mut den) = (0f64, 0f64);
                    for (t, &v) in trial.iter_mut().zip(row) {
                        let qi = (v / s).round().clamp(-qmax, qmax);
                        *t = qi as i8;
                        num += (v * qi) as f64;
                        den += (qi * qi) as f64;
                    }
                    if den > 0.0 {
                        s = (num / den) as f32;
                    }
                }
                let mut err = 0f32;
                for (t, &v) in trial.iter_mut().zip(row) {
                    let qi = (v / s).round().clamp(-qmax, qmax);
                    *t = qi as i8;
                    let d = v - qi * s;
                    err += d * d;
                }
                if err < best.0 {
                    best = (err, s);
                }
            }
            let s = best.1;
            scale[j] = s;
            for (t, &v) in q[j * inp..(j + 1) * inp].iter_mut().zip(row) {
                *t = (v / s).round().clamp(-qmax, qmax) as i8;
            }
        }
        QuantMatrix { out, inp, w: q, scale }
    }

    /// The same weights input-major (`inp x out`), the layout of `dark_pouw::IntWeight`.
    pub fn input_major(&self) -> Vec<i8> {
        let mut t = vec![0i8; self.w.len()];
        for j in 0..self.out {
            for k in 0..self.inp {
                t[k * self.out + j] = self.w[j * self.inp + k];
            }
        }
        t
    }
}

/// Quantize an activation vector to signed integers with a per-token scale.
pub fn quantize_activation(x: &[f32], act_bits: u32) -> (Vec<i32>, f32) {
    let amax = ((1i32 << (act_bits - 1)) - 1) as f32;
    let m = x.iter().fold(0f32, |m, v| m.max(v.abs()));
    if m == 0.0 {
        return (vec![0; x.len()], 1.0);
    }
    let scale = m / amax;
    let q = x.iter().map(|&v| (v / scale).round().clamp(-amax, amax) as i32).collect();
    (q, scale)
}

/// The matrices actually committed and queried: projections that read the same activation are
/// fused side by side, so each layer is four products.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Group {
    /// `q | k | v` of the normed residual.
    Qkv,
    O,
    /// `gate | up` of the normed residual.
    GateUp,
    Down,
}

impl Group {
    pub const ALL: [Group; 4] = [Group::Qkv, Group::O, Group::GateUp, Group::Down];

    /// The fused projections, in output-column order.
    pub fn members(self) -> &'static [Proj] {
        match self {
            Group::Qkv => &[Proj::Q, Proj::K, Proj::V],
            Group::O => &[Proj::O],
            Group::GateUp => &[Proj::Gate, Proj::Up],
            Group::Down => &[Proj::Down],
        }
    }
}

/// Exact integer products `x W` for a batch of `int8` rows (`rows x inp`, flat), returned
/// `rows x out` flat.
pub trait IntBackend {
    fn project(&mut self, layer: usize, which: Group, x: &[i8]) -> Result<Vec<i64>, LlmError>;
}

/// Maps `f32` activation rows to the `f32` outputs of a fused projection.
pub trait Linear {
    fn apply_batch(&mut self, layer: usize, which: Group, xs: &[Vec<f32>]) -> Result<Vec<Vec<f32>>, LlmError>;
}

/// Index of a matrix among the `4 * layers` matrices of a model.
pub fn matrix_index(layer: usize, which: Group) -> usize {
    layer * Group::ALL.len() + which as usize
}

/// Quantized projections: integer products come from the backend, scales are applied here.
pub struct QuantLinear<'a, B: IntBackend> {
    /// Per matrix (by [`matrix_index`]), one scale per output column.
    pub scales: &'a [Vec<f32>],
    pub backend: B,
}

impl<B: IntBackend> Linear for QuantLinear<'_, B> {
    fn apply_batch(&mut self, layer: usize, which: Group, xs: &[Vec<f32>]) -> Result<Vec<Vec<f32>>, LlmError> {
        let mut flat = Vec::new();
        let mut row_scales = Vec::with_capacity(xs.len());
        for x in xs {
            let (q, s) = quantize_activation(x, ACT_BITS);
            flat.extend(q.iter().map(|&v| v as i8));
            row_scales.push(s);
        }
        let acc = self.backend.project(layer, which, &flat)?;
        let col = self
            .scales
            .get(matrix_index(layer, which))
            .ok_or_else(|| LlmError::Backend("no such matrix".into()))?;
        if acc.len() != xs.len() * col.len() {
            return Err(LlmError::Backend("backend returned the wrong shape".into()));
        }
        Ok(acc
            .chunks_exact(col.len())
            .zip(&row_scales)
            .map(|(a, &s)| a.iter().zip(col).map(|(&a, &ws)| (a as f64 * (ws as f64 * s as f64)) as f32).collect())
            .collect())
    }
}

fn quantize_group(ck: &Checkpoint, model: &LlamaConfig, layer: usize, group: Group) -> Result<QuantMatrix, LlmError> {
    let mut fused = QuantMatrix { out: 0, inp: 0, w: Vec::new(), scale: Vec::new() };
    for &p in group.members() {
        let (out, inp) = p.dims(model);
        let w = ck.f32(&p.tensor_name(layer))?;
        if w.len() != out * inp || (fused.inp != 0 && fused.inp != inp) {
            return Err(LlmError::Format(format!("{}: unexpected size", p.tensor_name(layer))));
        }
        let q = QuantMatrix::quantize(&w, out, inp, WEIGHT_BITS);
        fused.inp = inp;
        fused.out += out;
        fused.w.extend(q.w);
        fused.scale.extend(q.scale);
    }
    Ok(fused)
}

/// All quantized matrices of a checkpoint, by [`matrix_index`].
pub fn quantize_projections(ck: &Checkpoint, model: &LlamaConfig) -> Result<Vec<QuantMatrix>, LlmError> {
    let jobs: Vec<(usize, Group)> = (0..model.layers).flat_map(|l| Group::ALL.map(|g| (l, g))).collect();
    dark_pouw::par::par_map(jobs.len(), |i| quantize_group(ck, model, jobs[i].0, jobs[i].1))
        .into_iter()
        .collect()
}

/// In-process reference products over the quantized weights.
pub struct ClearBackend<'a> {
    pub matrices: &'a [QuantMatrix],
}

impl IntBackend for ClearBackend<'_> {
    fn project(&mut self, layer: usize, which: Group, x: &[i8]) -> Result<Vec<i64>, LlmError> {
        let m = &self.matrices[matrix_index(layer, which)];
        if x.is_empty() || x.len() % m.inp != 0 {
            return Err(LlmError::Backend("input length".into()));
        }
        Ok(x.chunks_exact(m.inp)
            .flat_map(|row| {
                m.w.chunks_exact(m.inp)
                    .map(move |col| i64::from(col.iter().zip(row).map(|(&w, &a)| i32::from(w) * i32::from(a)).sum::<i32>()))
            })
            .collect())
    }
}

// ---------------------------------------------------------------------------------------------
// The model
// ---------------------------------------------------------------------------------------------

pub struct KvCache {
    k: Vec<Vec<f32>>,
    v: Vec<Vec<f32>>,
    pub len: usize,
}

impl KvCache {
    pub fn new(cfg: &LlamaConfig) -> Self {
        KvCache { k: vec![vec![]; cfg.layers], v: vec![vec![]; cfg.layers], len: 0 }
    }

    /// Forget every position at or after `len`.
    pub fn truncate(&mut self, cfg: &LlamaConfig, len: usize) {
        assert!(len <= self.len);
        for l in 0..self.k.len() {
            self.k[l].truncate(len * cfg.kv_dim());
            self.v[l].truncate(len * cfg.kv_dim());
        }
        self.len = len;
    }
}

/// Everything that is not one of the seven projections.
pub struct LlamaCore {
    pub cfg: LlamaConfig,
    embed: Vec<f32>,
    final_norm: Vec<f32>,
    attn_norm: Vec<Vec<f32>>,
    mlp_norm: Vec<Vec<f32>>,
    inv_freq: Vec<f64>,
}

impl LlamaCore {
    pub fn load(ck: &Checkpoint, cfg: LlamaConfig) -> Result<Self, LlmError> {
        let embed = ck.f32("model.embed_tokens.weight")?;
        if embed.len() != cfg.vocab * cfg.hidden {
            return fmt_err("embedding size mismatch");
        }
        let mut attn_norm = vec![];
        let mut mlp_norm = vec![];
        for l in 0..cfg.layers {
            attn_norm.push(ck.f32(&format!("model.layers.{l}.input_layernorm.weight"))?);
            mlp_norm.push(ck.f32(&format!("model.layers.{l}.post_attention_layernorm.weight"))?);
        }
        let half = cfg.head_dim / 2;
        let inv_freq = (0..half).map(|i| cfg.rope_theta.powf(-(2.0 * i as f64) / cfg.head_dim as f64)).collect();
        Ok(LlamaCore { final_norm: ck.f32("model.norm.weight")?, embed, attn_norm, mlp_norm, inv_freq, cfg })
    }

    fn rope(&self, v: &mut [f32], pos: usize) {
        let hd = self.cfg.head_dim;
        let half = hd / 2;
        for head in v.chunks_exact_mut(hd) {
            for i in 0..half {
                let ang = pos as f64 * self.inv_freq[i];
                let (s, c) = (ang.sin() as f32, ang.cos() as f32);
                let (a, b) = (head[i], head[i + half]);
                head[i] = a * c - b * s;
                head[i + half] = b * c + a * s;
            }
        }
    }

    /// The embedding row of `token`.
    pub fn embedding(&self, token: u32) -> Option<&[f32]> {
        let h = self.cfg.hidden;
        self.embed.get(token as usize * h..(token as usize + 1) * h)
    }

    /// Advance `tokens.len()` positions in one causal pass: row `i` sits at position `cache.len + i` and
    /// attends to the cache and to rows `0..=i` only. Every projection is asked for all rows at once
    /// (one sprayed round per projection, whatever the row count). Returns the logits of every row when
    /// `want_logits` is set, else nothing. The result equals feeding the tokens one by one.
    pub fn causal_step_batch<L: Linear>(
        &self,
        lin: &mut L,
        cache: &mut KvCache,
        tokens: &[u32],
        want_logits: bool,
    ) -> Result<Vec<Vec<f32>>, LlmError> {
        let c = &self.cfg;
        let (hd, h, kvh) = (c.head_dim, c.heads, c.kv_heads);
        let rep = h / kvh;
        let pos0 = cache.len;
        if tokens.is_empty() {
            return fmt_err("empty batch");
        }
        let mut xs: Vec<Vec<f32>> = Vec::with_capacity(tokens.len());
        for &token in tokens {
            let t = token as usize;
            if t >= c.vocab {
                return fmt_err("token id out of range");
            }
            xs.push(self.embed[t * c.hidden..(t + 1) * c.hidden].to_vec());
        }
        let scale = 1.0 / (hd as f32).sqrt();
        let kd = c.kv_dim();
        for l in 0..c.layers {
            let xn: Vec<Vec<f32>> = xs.iter().map(|x| rmsnorm(x, &self.attn_norm[l], c.rms_eps)).collect();
            let (mut q, kv_rows) = split_columns(lin.apply_batch(l, Group::Qkv, &xn)?, c.q_dim());
            let (mut k, v) = split_columns(kv_rows, kd);
            for i in 0..tokens.len() {
                self.rope(&mut q[i], pos0 + i);
                self.rope(&mut k[i], pos0 + i);
                cache.k[l].extend_from_slice(&k[i]);
                cache.v[l].extend_from_slice(&v[i]);
            }
            let mut att_rows = Vec::with_capacity(tokens.len());
            for (i, qi) in q.iter().enumerate() {
                let n = pos0 + i + 1;
                let mut att = vec![0f32; c.q_dim()];
                let mut scores = vec![0f32; n];
                for head in 0..h {
                    let kv = head / rep;
                    let qh = &qi[head * hd..(head + 1) * hd];
                    let mut mx = f32::NEG_INFINITY;
                    for (p, sc) in scores.iter_mut().enumerate() {
                        let kh = &cache.k[l][p * kd + kv * hd..p * kd + (kv + 1) * hd];
                        *sc = dot(qh, kh) * scale;
                        mx = mx.max(*sc);
                    }
                    let mut sum = 0f32;
                    for sc in scores.iter_mut() {
                        *sc = (*sc - mx).exp();
                        sum += *sc;
                    }
                    let out = &mut att[head * hd..(head + 1) * hd];
                    for (p, &sc) in scores.iter().enumerate() {
                        let w = sc / sum;
                        let vh = &cache.v[l][p * kd + kv * hd..p * kd + (kv + 1) * hd];
                        for (o, &vv) in out.iter_mut().zip(vh) {
                            *o += w * vv;
                        }
                    }
                }
                att_rows.push(att);
            }
            let o = lin.apply_batch(l, Group::O, &att_rows)?;
            for (x, o) in xs.iter_mut().zip(&o) {
                for (a, b) in x.iter_mut().zip(o) {
                    *a += b;
                }
            }
            let xn: Vec<Vec<f32>> = xs.iter().map(|x| rmsnorm(x, &self.mlp_norm[l], c.rms_eps)).collect();
            let (gate, up) = split_columns(lin.apply_batch(l, Group::GateUp, &xn)?, c.intermediate);
            let act: Vec<Vec<f32>> =
                gate.iter().zip(&up).map(|(g, u)| g.iter().zip(u).map(|(&g, &u)| silu(g) * u).collect()).collect();
            let down = lin.apply_batch(l, Group::Down, &act)?;
            for (x, d) in xs.iter_mut().zip(&down) {
                for (a, b) in x.iter_mut().zip(d) {
                    *a += b;
                }
            }
        }
        cache.len += tokens.len();
        if !want_logits {
            return Ok(Vec::new());
        }
        Ok(xs.iter().map(|x| matvec(&self.embed, c.hidden, &rmsnorm(x, &self.final_norm, c.rms_eps))).collect())
    }
}

/// Split every row after `at` columns.
fn split_columns(mut rows: Vec<Vec<f32>>, at: usize) -> (Vec<Vec<f32>>, Vec<Vec<f32>>) {
    let tail = rows.iter_mut().map(|r| r.split_off(at)).collect();
    (rows, tail)
}

/// Greedy argmax, first index on ties.
pub fn argmax(logits: &[f32]) -> u32 {
    let mut best = 0usize;
    for (i, &v) in logits.iter().enumerate() {
        if v > logits[best] {
            best = i;
        }
    }
    best as u32
}

/// Config, tokenizer and non-projection weights: everything a thin client runs. Loading it needs
/// no projection tensor.
pub struct ClientModel {
    pub core: LlamaCore,
    pub tok: Tokenizer,
}

/// Names of the tensors a thin client holds.
pub fn client_tensor_names(layers: usize) -> Vec<String> {
    let mut names = vec!["model.embed_tokens.weight".to_string(), "model.norm.weight".to_string()];
    for l in 0..layers {
        names.push(format!("model.layers.{l}.input_layernorm.weight"));
        names.push(format!("model.layers.{l}.post_attention_layernorm.weight"));
    }
    names
}

impl ClientModel {
    /// Load `config.json`, `tokenizer.json` and `weights` from `dir`.
    pub fn load(dir: &Path, weights: &str) -> Result<Self, LlmError> {
        let cfg = LlamaConfig::from_json(&std::fs::read_to_string(dir.join("config.json"))?)?;
        let tok = Tokenizer::from_json(&std::fs::read_to_string(dir.join("tokenizer.json"))?)?;
        let ck = Checkpoint::open(&dir.join(weights))?;
        let core = LlamaCore::load(&ck, cfg)?;
        Ok(ClientModel { core, tok })
    }

    pub fn stop_tokens(&self) -> Vec<u32> {
        ["<|im_end|>", "<|endoftext|>"].iter().filter_map(|s| self.tok.token_id(s)).collect()
    }
}
