//! A small, pure-Rust Llama runner (SmolLM2-135M-Instruct) with an exact integer projection path.
//!
//! The transformer step is written once, over a [`Linear`] trait that maps an `f32` activation to
//! an `f32` projection output. Two implementations exist:
//!
//! * [`FloatLinear`]: the `f32` reference model.
//! * [`QuantLinear`]: quantizes the activation to a signed integer vector with a per-token scale,
//!   hands it to a [`LinearBackend`], and rescales the integer result. The backend sees only
//!   integers: weights are `weight_bits`-bit signed integers with one scale per output column, so
//!   every projection is an exact integer matrix product. [`ClearBackend`] computes it in
//!   process; a sprayed backend computes the same integers over `M31` and must return the same
//!   values.
//!
//! Everything outside the seven projections per layer (embedding, RMSNorm, RoPE, softmax
//! attention, SiLU gating, the tied output head) runs in `f32`/`f64` in a fixed evaluation order on
//! a single thread, so a run is reproducible on one machine and one binary.
//!
//! ## Accumulator bound
//!
//! With `K` inputs, weights in `[-wmax, wmax]` and activations in `[-amax, amax]`, every output is
//! bounded by `K * wmax * amax`. [`QuantConfig::check_bound`] requires this to be below `2^30`, so
//! the centered `M31` representative of the field result equals the integer result with no wrap.

use std::collections::HashMap;
use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;

use dragons_breath_core::field::{lift, Mat};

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
// Model files
// ---------------------------------------------------------------------------------------------

const REPO_URL: &str = "https://huggingface.co/HuggingFaceTB/SmolLM2-135M-Instruct/resolve/main";
const MODEL_FILES: [&str; 3] = ["config.json", "tokenizer.json", "model.safetensors"];

/// Cache directory: `$DRAGONS_BREATH_CACHE/SmolLM2-135M-Instruct` or
/// `~/.cache/dragons-breath/SmolLM2-135M-Instruct`.
pub fn default_model_dir() -> Result<PathBuf, LlmError> {
    let base = match std::env::var_os("DRAGONS_BREATH_CACHE") {
        Some(p) => PathBuf::from(p),
        None => {
            let home = std::env::var_os("HOME")
                .ok_or_else(|| LlmError::Format("HOME is not set".into()))?;
            PathBuf::from(home).join(".cache").join("dragons-breath")
        }
    };
    Ok(base.join("SmolLM2-135M-Instruct"))
}

/// Make sure the three model files exist in `dir`, fetching missing ones with `curl`.
pub fn ensure_model_files(dir: &Path) -> Result<(), LlmError> {
    std::fs::create_dir_all(dir)?;
    for name in MODEL_FILES {
        let dest = dir.join(name);
        if dest.exists() {
            continue;
        }
        let part = dir.join(format!("{name}.part"));
        eprintln!("fetching {name} ...");
        let status = Command::new("curl")
            .args(["-fL", "--retry", "3", "-o"])
            .arg(&part)
            .arg(format!("{REPO_URL}/{name}"))
            .status()?;
        if !status.success() {
            return fmt_err(format!("curl failed for {name}"));
        }
        std::fs::rename(&part, &dest)?;
    }
    Ok(())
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

/// IEEE half to `f32`, exposed for the GGUF loader.
pub fn half_to_f32(h: u16) -> f32 {
    f16_to_f32(h)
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

/// Largest strip payload, in bytes of one-byte-per-weight integer storage.
pub const STRIP_BYTE_LIMIT: usize = 180_000;

#[derive(Clone, Copy, Debug)]
pub struct QuantConfig {
    /// Signed weight width; weights lie in `[-(2^(b-1)-1), 2^(b-1)-1]`.
    pub weight_bits: u32,
    /// Signed activation width, same convention.
    pub act_bits: u32,
}

impl Default for QuantConfig {
    fn default() -> Self {
        QuantConfig { weight_bits: 6, act_bits: 8 }
    }
}

impl QuantConfig {
    pub fn wmax(&self) -> i64 {
        (1i64 << (self.weight_bits - 1)) - 1
    }
    pub fn amax(&self) -> i64 {
        (1i64 << (self.act_bits - 1)) - 1
    }
    /// Bound on `|output|` of an `inp`-input projection.
    pub fn acc_bound(&self, inp: usize) -> i64 {
        inp as i64 * self.wmax() * self.amax()
    }
    /// Fail unless the accumulator stays below `2^30` for every projection in `cfg`.
    pub fn check_bound(&self, cfg: &LlamaConfig) -> Result<(), LlmError> {
        if self.weight_bits < 2 || self.weight_bits > 8 || self.act_bits < 2 || self.act_bits > 16 {
            return Err(LlmError::Bound("weight_bits must be 2..=8 and act_bits 2..=16".into()));
        }
        for p in Proj::ALL {
            let (_, inp) = p.dims(cfg);
            let b = self.acc_bound(inp);
            if b >= 1 << 30 {
                return Err(LlmError::Bound(format!("{} bound {b} >= 2^30", p.name())));
            }
        }
        Ok(())
    }
}

/// One output-column range of a quantized projection.
#[derive(Clone, Debug)]
pub struct Strip {
    pub col_start: usize,
    pub col_end: usize,
    /// Bytes of one-byte-per-weight storage.
    pub bytes: usize,
}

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

    /// Output columns per strip so that one strip stays below [`STRIP_BYTE_LIMIT`].
    pub fn cols_per_strip(&self) -> usize {
        ((STRIP_BYTE_LIMIT - 1) / self.inp).max(1)
    }

    pub fn strips(&self) -> Vec<Strip> {
        let step = self.cols_per_strip();
        (0..self.out)
            .step_by(step)
            .map(|c0| {
                let c1 = (c0 + step).min(self.out);
                Strip { col_start: c0, col_end: c1, bytes: (c1 - c0) * self.inp }
            })
            .collect()
    }

    /// The integer weights of a strip, output-column-major.
    pub fn strip_weights(&self, s: &Strip) -> &[i8] {
        &self.w[s.col_start * self.inp..s.col_end * self.inp]
    }

    /// A strip as an `inp x cols` matrix over `M31` (signed weights lifted exactly).
    pub fn strip_field_mat(&self, s: &Strip) -> Mat {
        let cols = s.col_end - s.col_start;
        let mut m = Mat::zeros(self.inp, cols);
        for (jj, col) in self.strip_weights(s).chunks_exact(self.inp).enumerate() {
            for (k, &wv) in col.iter().enumerate() {
                m.d[k * cols + jj] = lift(wv as i64);
            }
        }
        m
    }
}

/// All quantized projections of the model, indexed `layer * 7 + proj`.
pub struct QuantWeights {
    pub cfg: QuantConfig,
    pub mats: Vec<QuantMatrix>,
}

impl QuantWeights {
    pub fn quantize(ck: &Checkpoint, model: &LlamaConfig, cfg: QuantConfig) -> Result<Self, LlmError> {
        cfg.check_bound(model)?;
        let mut mats = Vec::with_capacity(model.layers * 7);
        for l in 0..model.layers {
            for p in Proj::ALL {
                let (out, inp) = p.dims(model);
                let w = ck.f32(&p.tensor_name(l))?;
                if w.len() != out * inp {
                    return fmt_err(format!("{}: unexpected size", p.tensor_name(l)));
                }
                mats.push(QuantMatrix::quantize(&w, out, inp, cfg.weight_bits));
            }
        }
        Ok(QuantWeights { cfg, mats })
    }

    pub fn mat(&self, layer: usize, p: Proj) -> &QuantMatrix {
        &self.mats[layer * 7 + p.index()]
    }

    /// Strip count and total bytes per projection kind (summed over layers).
    pub fn strip_table(&self) -> Vec<(Proj, usize, usize, usize, usize)> {
        Proj::ALL
            .iter()
            .map(|&p| {
                let layers = self.mats.len() / 7;
                let m = self.mat(0, p);
                let strips = m.strips();
                let max = strips.iter().map(|s| s.bytes).max().unwrap_or(0);
                let total: usize = strips.iter().map(|s| s.bytes).sum();
                (p, strips.len(), max, total, layers)
            })
            .collect()
    }
}

// ---------------------------------------------------------------------------------------------
// Backends and Linear implementations
// ---------------------------------------------------------------------------------------------

/// An integer projection: `y[j] = sum_k x[k] * W[j][k]` exactly, for the quantized weights of
/// `(layer, which)`. `x` holds signed activations within `act_bits`.
pub trait LinearBackend {
    fn linear(&mut self, layer: usize, which: Proj, x: &[i32]) -> Result<Vec<i64>, LlmError>;

    /// The same projection for several activation rows at once. A networked backend answers all rows
    /// in one round; the default asks row by row.
    fn linear_batch(&mut self, layer: usize, which: Proj, xs: &[Vec<i32>]) -> Result<Vec<Vec<i64>>, LlmError> {
        xs.iter().map(|x| self.linear(layer, which, x)).collect()
    }
}

/// Exact in-process integer matrix-vector products over the quantized weights.
pub struct ClearBackend<'a> {
    pub weights: &'a QuantWeights,
}

impl<'a> ClearBackend<'a> {
    pub fn new(weights: &'a QuantWeights) -> Self {
        ClearBackend { weights }
    }
}

impl LinearBackend for ClearBackend<'_> {
    fn linear(&mut self, layer: usize, which: Proj, x: &[i32]) -> Result<Vec<i64>, LlmError> {
        let m = self.weights.mat(layer, which);
        if x.len() != m.inp {
            return Err(LlmError::Backend(format!("input length {} != {}", x.len(), m.inp)));
        }
        let amax = self.weights.cfg.amax() as i32;
        if x.iter().any(|v| v.abs() > amax) {
            return Err(LlmError::Backend("activation outside its declared range".into()));
        }
        Ok(m.w
            .chunks_exact(m.inp)
            .map(|col| {
                // The per-column sum fits i32 by `QuantConfig::check_bound`.
                let mut acc = 0i32;
                for (&w, &a) in col.iter().zip(x) {
                    acc += w as i32 * a;
                }
                acc as i64
            })
            .collect())
    }
}

/// Maps an `f32` activation to the `f32` output of a projection.
pub trait Linear {
    fn apply(&mut self, layer: usize, which: Proj, x: &[f32]) -> Result<Vec<f32>, LlmError>;

    /// [`Self::apply`] on several rows; row `i` of the result depends only on row `i` of the input.
    fn apply_batch(&mut self, layer: usize, which: Proj, xs: &[Vec<f32>]) -> Result<Vec<Vec<f32>>, LlmError> {
        xs.iter().map(|x| self.apply(layer, which, x)).collect()
    }
}

/// Reference `f32` projections.
pub struct FloatLinear {
    inp_dims: [usize; 7],
    w: Vec<Vec<f32>>,
}

impl FloatLinear {
    pub fn load(ck: &Checkpoint, model: &LlamaConfig) -> Result<Self, LlmError> {
        let mut w = Vec::with_capacity(model.layers * 7);
        for l in 0..model.layers {
            for p in Proj::ALL {
                w.push(ck.f32(&p.tensor_name(l))?);
            }
        }
        let mut inp_dims = [0; 7];
        for p in Proj::ALL {
            inp_dims[p.index()] = p.dims(model).1;
        }
        Ok(FloatLinear { inp_dims, w })
    }
}

impl Linear for FloatLinear {
    fn apply(&mut self, layer: usize, which: Proj, x: &[f32]) -> Result<Vec<f32>, LlmError> {
        Ok(matvec(&self.w[layer * 7 + which.index()], self.inp_dims[which.index()], x))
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

/// Quantized projections: integer products come from the backend, scales are applied here.
pub struct QuantLinear<'a, B: LinearBackend> {
    pub weights: &'a QuantWeights,
    pub backend: B,
}

impl<B: LinearBackend> Linear for QuantLinear<'_, B> {
    fn apply(&mut self, layer: usize, which: Proj, x: &[f32]) -> Result<Vec<f32>, LlmError> {
        let mut rows = self.apply_batch(layer, which, &[x.to_vec()])?;
        Ok(rows.remove(0))
    }

    fn apply_batch(&mut self, layer: usize, which: Proj, xs: &[Vec<f32>]) -> Result<Vec<Vec<f32>>, LlmError> {
        let (qs, scales): (Vec<Vec<i32>>, Vec<f32>) =
            xs.iter().map(|x| quantize_activation(x, self.weights.cfg.act_bits)).unzip();
        let accs = self.backend.linear_batch(layer, which, &qs)?;
        let m = self.weights.mat(layer, which);
        if accs.len() != xs.len() || accs.iter().any(|a| a.len() != m.out) {
            return Err(LlmError::Backend(format!("backend returned the wrong shape for {} rows of {} outputs", xs.len(), m.out)));
        }
        Ok(accs
            .iter()
            .zip(&scales)
            .map(|(acc, &s)| acc.iter().zip(&m.scale).map(|(&a, &ws)| (a as f64 * (ws as f64 * s as f64)) as f32).collect())
            .collect())
    }
}


// ---------------------------------------------------------------------------------------------
// Residual-stream hook
// ---------------------------------------------------------------------------------------------

/// A linear probe `w . h + bias` read from the residual stream after `layer`.
#[derive(Clone, Debug)]
pub struct Probe {
    pub layer: usize,
    pub w: Vec<f32>,
    pub bias: f32,
}

/// One probe value: the probe's `index` read at token position `pos`.
#[derive(Clone, Debug, PartialEq)]
pub struct ProbeReading {
    pub pos: usize,
    pub layer: usize,
    pub probe: usize,
    pub value: f32,
}

/// Edits and reads of the residual stream `h_l` between layers.
///
/// Between two sprayed layers the residual stream is a clear vector held by the client; only the quantized
/// normed projections of it ever leave, masked. So steering and probing cost no network bytes and the
/// workers cannot tell a steered run from an unsteered one: each layer's droplets are masked the same way.
///
/// At the end of layer `l`, in this order: probes read `h_l` as the layer produced it, steering adds
/// `alpha * v` for each steer registered on `l`, then each direction registered on `l` is ablated with
/// `h -= (h . r_hat) r_hat`. Layer `l + 1` quantizes and sprays the result.
#[derive(Clone, Debug, Default)]
pub struct ResidualHook {
    steers: Vec<(usize, f32, Vec<f32>)>,
    ablations: Vec<(usize, Vec<f32>)>,
    probes: Vec<Probe>,
    /// Probe values in the order recorded.
    pub readings: Vec<ProbeReading>,
}

impl ResidualHook {
    pub fn new() -> Self {
        Self::default()
    }

    /// `h_layer += alpha * v`.
    pub fn steer(mut self, layer: usize, alpha: f32, v: Vec<f32>) -> Self {
        self.steers.push((layer, alpha, v));
        self
    }

    /// Remove the component of `h_layer` along `r` (normalized here); a zero `r` is ignored.
    pub fn ablate(mut self, layer: usize, r: &[f32]) -> Self {
        let n = dot(r, r).sqrt();
        if n > 0.0 {
            self.ablations.push((layer, r.iter().map(|v| v / n).collect()));
        }
        self
    }

    /// Record `w . h_layer + bias` for every token.
    pub fn probe(mut self, layer: usize, w: Vec<f32>, bias: f32) -> Self {
        self.probes.push(Probe { layer, w, bias });
        self
    }

    /// Apply the hook to `h` after layer `layer` at position `pos`.
    pub fn apply(&mut self, layer: usize, pos: usize, h: &mut [f32]) -> Result<(), LlmError> {
        let width_ok = self.probes.iter().filter(|p| p.layer == layer).all(|p| p.w.len() == h.len())
            && self.steers.iter().filter(|s| s.0 == layer).all(|s| s.2.len() == h.len())
            && self.ablations.iter().filter(|a| a.0 == layer).all(|a| a.1.len() == h.len());
        if !width_ok {
            return fmt_err("residual hook vector length differs from the hidden size");
        }
        for (i, p) in self.probes.iter().enumerate().filter(|(_, p)| p.layer == layer) {
            self.readings.push(ProbeReading { pos, layer, probe: i, value: dot(&p.w, h) + p.bias });
        }
        for (_, alpha, v) in self.steers.iter().filter(|s| s.0 == layer) {
            for (a, b) in h.iter_mut().zip(v) {
                *a += alpha * b;
            }
        }
        for (_, r) in self.ablations.iter().filter(|a| a.0 == layer) {
            let c = dot(h, r);
            for (a, b) in h.iter_mut().zip(r) {
                *a -= c * b;
            }
        }
        Ok(())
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

    /// Advance one token. Returns the logits when `want_logits` is set.
    pub fn step<L: Linear>(
        &self,
        lin: &mut L,
        cache: &mut KvCache,
        token: u32,
        want_logits: bool,
    ) -> Result<Option<Vec<f32>>, LlmError> {
        self.step_with(lin, cache, token, want_logits, None)
    }

    /// [`Self::step`] with an optional [`ResidualHook`] applied to the residual stream after each layer.
    pub fn step_with<L: Linear>(
        &self,
        lin: &mut L,
        cache: &mut KvCache,
        token: u32,
        want_logits: bool,
        hook: Option<&mut ResidualHook>,
    ) -> Result<Option<Vec<f32>>, LlmError> {
        let mut rows = self.causal_step_batch(lin, cache, &[token], want_logits, hook)?;
        Ok(rows.pop())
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
        mut hook: Option<&mut ResidualHook>,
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
            let mut q = lin.apply_batch(l, Proj::Q, &xn)?;
            let mut k = lin.apply_batch(l, Proj::K, &xn)?;
            let v = lin.apply_batch(l, Proj::V, &xn)?;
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
            let o = lin.apply_batch(l, Proj::O, &att_rows)?;
            for (x, o) in xs.iter_mut().zip(&o) {
                for (a, b) in x.iter_mut().zip(o) {
                    *a += b;
                }
            }
            let xn: Vec<Vec<f32>> = xs.iter().map(|x| rmsnorm(x, &self.mlp_norm[l], c.rms_eps)).collect();
            let gate = lin.apply_batch(l, Proj::Gate, &xn)?;
            let up = lin.apply_batch(l, Proj::Up, &xn)?;
            let act: Vec<Vec<f32>> =
                gate.iter().zip(&up).map(|(g, u)| g.iter().zip(u).map(|(&g, &u)| silu(g) * u).collect()).collect();
            let down = lin.apply_batch(l, Proj::Down, &act)?;
            for (i, (x, d)) in xs.iter_mut().zip(&down).enumerate() {
                for (a, b) in x.iter_mut().zip(d) {
                    *a += b;
                }
                if let Some(hk) = hook.as_deref_mut() {
                    hk.apply(l, pos0 + i, x)?;
                }
            }
        }
        cache.len += tokens.len();
        if !want_logits {
            return Ok(Vec::new());
        }
        Ok(xs.iter().map(|x| matvec(&self.embed, c.hidden, &rmsnorm(x, &self.final_norm, c.rms_eps))).collect())
    }

    /// Greedy generation from `prompt_ids`, stopping at an end token or after `max_new` tokens.
    /// `on_token(id, seconds)` is called as each token is produced.
    pub fn generate<L: Linear>(
        &self,
        lin: &mut L,
        prompt_ids: &[u32],
        max_new: usize,
        stop: &[u32],
        on_token: impl FnMut(u32, f64),
    ) -> Result<Vec<u32>, LlmError> {
        self.generate_with(lin, prompt_ids, max_new, stop, on_token, None)
    }

    /// [`Self::generate`] with an optional [`ResidualHook`].
    pub fn generate_with<L: Linear>(
        &self,
        lin: &mut L,
        prompt_ids: &[u32],
        max_new: usize,
        stop: &[u32],
        mut on_token: impl FnMut(u32, f64),
        mut hook: Option<&mut ResidualHook>,
    ) -> Result<Vec<u32>, LlmError> {
        if prompt_ids.is_empty() {
            return fmt_err("empty prompt");
        }
        let mut cache = KvCache::new(&self.cfg);
        let mut logits = None;
        let t0 = std::time::Instant::now();
        for (i, &t) in prompt_ids.iter().enumerate() {
            logits = self.step_with(lin, &mut cache, t, i + 1 == prompt_ids.len(), hook.as_deref_mut())?;
        }
        let mut lap = t0.elapsed().as_secs_f64();
        let mut out = vec![];
        for n in 0..max_new {
            let lg = logits.take().ok_or_else(|| LlmError::Format("no logits".into()))?;
            let mut best = 0usize;
            for (i, &v) in lg.iter().enumerate() {
                if v > lg[best] {
                    best = i;
                }
            }
            let id = best as u32;
            on_token(id, lap);
            if stop.contains(&id) {
                break;
            }
            out.push(id);
            if n + 1 == max_new {
                break;
            }
            let t1 = std::time::Instant::now();
            logits = self.step_with(lin, &mut cache, id, true, hook.as_deref_mut())?;
            lap = t1.elapsed().as_secs_f64();
        }
        Ok(out)
    }
}

/// Convenience bundle: checkpoint, tokenizer and non-projection weights.
pub struct SmolLm {
    pub ck: Checkpoint,
    pub core: LlamaCore,
    pub tok: Tokenizer,
}

impl SmolLm {
    /// Load from `dir`, fetching the files into it first when absent.
    pub fn load(dir: &Path) -> Result<Self, LlmError> {
        ensure_model_files(dir)?;
        let cfg = LlamaConfig::from_json(&std::fs::read_to_string(dir.join("config.json"))?)?;
        let tok = Tokenizer::from_json(&std::fs::read_to_string(dir.join("tokenizer.json"))?)?;
        let ck = Checkpoint::open(&dir.join("model.safetensors"))?;
        let core = LlamaCore::load(&ck, cfg)?;
        Ok(SmolLm { ck, core, tok })
    }

    pub fn stop_tokens(&self) -> Vec<u32> {
        ["<|im_end|>", "<|endoftext|>"].iter().filter_map(|s| self.tok.token_id(s)).collect()
    }

    pub fn quantize(&self, cfg: QuantConfig) -> Result<QuantWeights, LlmError> {
        QuantWeights::quantize(&self.ck, &self.core.cfg, cfg)
    }

    /// Chat one user turn with any [`Linear`]; returns the generated text and token ids.
    pub fn chat<L: Linear>(
        &self,
        lin: &mut L,
        user: &str,
        max_new: usize,
        on_token: impl FnMut(u32, f64),
    ) -> Result<(String, Vec<u32>), LlmError> {
        self.chat_with(lin, user, max_new, on_token, None)
    }

    /// [`Self::chat`] with an optional [`ResidualHook`].
    pub fn chat_with<L: Linear>(
        &self,
        lin: &mut L,
        user: &str,
        max_new: usize,
        on_token: impl FnMut(u32, f64),
        hook: Option<&mut ResidualHook>,
    ) -> Result<(String, Vec<u32>), LlmError> {
        let ids = self.tok.encode(&chat_prompt(user));
        let out = self.core.generate_with(lin, &ids, max_new, &self.stop_tokens(), on_token, hook)?;
        Ok((self.tok.decode(&out), out))
    }
}

/// A small seeded random model (2 layers, hidden 16, vocab 40) with its quantized weights, for tests and demos.
pub fn synthetic_model() -> (LlamaCore, QuantWeights) {
    use dragons_breath_core::field::Xof;
    let cfg = LlamaConfig {
        hidden: 16,
        intermediate: 24,
        layers: 2,
        heads: 2,
        kv_heads: 1,
        head_dim: 8,
        vocab: 40,
        rope_theta: 1e4,
        rms_eps: 1e-5,
        eos: vec![],
    };
    let mut x = Xof::new(&[b"synthetic-llm"]);
    let mut rnd = |n: usize, scale: f32| -> Vec<f32> { (0..n).map(|_| (x.unit_f64() as f32 * 2.0 - 1.0) * scale).collect() };
    let embed = rnd(cfg.vocab * cfg.hidden, 1.0);
    let mut mats = vec![];
    for _ in 0..cfg.layers {
        for p in Proj::ALL {
            let (out, inp) = p.dims(&cfg);
            mats.push(QuantMatrix::quantize(&rnd(out * inp, 1.0 / (inp as f32).sqrt()), out, inp, 6));
        }
    }
    let half = cfg.head_dim / 2;
    let core = LlamaCore {
        inv_freq: (0..half).map(|i| cfg.rope_theta.powf(-(2.0 * i as f64) / cfg.head_dim as f64)).collect(),
        final_norm: vec![1.0; cfg.hidden],
        attn_norm: vec![vec![1.0; cfg.hidden]; cfg.layers],
        mlp_norm: vec![vec![1.0; cfg.hidden]; cfg.layers],
        embed,
        cfg,
    };
    (core, QuantWeights { cfg: QuantConfig::default(), mats })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pretokenize_matches_gpt2_regex() {
        let p = Tokenizer::pretokenize("Hello, world! It's 2024  ok");
        assert_eq!(p, ["Hello", ",", " world", "!", " It", "'s", " ", "2", "0", "2", "4", " ", " ok"]);
        assert_eq!(Tokenizer::pretokenize("a\n\nb"), ["a", "\n", "\n", "b"]);
        assert_eq!(Tokenizer::pretokenize("x  "), ["x", "  "]);
    }

    #[test]
    fn byte_table_is_bijective() {
        let t = byte_to_char_table();
        let set: std::collections::HashSet<_> = t.iter().collect();
        assert_eq!(set.len(), 256);
        assert_eq!(t[b'A' as usize], 'A');
        assert_eq!(t[b' ' as usize], '\u{120}');
    }

    #[test]
    fn half_conversion() {
        assert_eq!(f16_to_f32(0x3c00), 1.0);
        assert_eq!(f16_to_f32(0xc000), -2.0);
        assert_eq!(f16_to_f32(0x0001), 2f32.powi(-24));
        assert_eq!(bf16_to_f32([0x80, 0x3f]), 1.0);
    }

    #[test]
    fn quantizer_stays_within_range_and_strips_fit() {
        let (out, inp) = (40, 576);
        let w: Vec<f32> = (0..out * inp).map(|i| ((i * 2654435761usize) % 1000) as f32 / 500.0 - 1.0).collect();
        let m = QuantMatrix::quantize(&w, out, inp, 6);
        assert!(m.w.iter().all(|&v| (-31..=31).contains(&(v as i32))));
        let strips = m.strips();
        assert!(strips.iter().all(|s| s.bytes < STRIP_BYTE_LIMIT));
        assert_eq!(strips.iter().map(|s| s.col_end - s.col_start).sum::<usize>(), out);
        // Dequantization error is small relative to the 6-bit step.
        let mut worst = 0f32;
        for j in 0..out {
            for k in 0..inp {
                worst = worst.max((w[j * inp + k] - m.w[j * inp + k] as f32 * m.scale[j]).abs());
            }
        }
        assert!(worst < 0.05, "worst error {worst}");
    }

    #[test]
    fn clear_backend_equals_field_matmul() {
        use dragons_breath_core::field::{centered, matmul};
        let (out, inp) = (7, 33);
        let w: Vec<f32> = (0..out * inp).map(|i| ((i * 7919) % 200) as f32 / 100.0 - 1.0).collect();
        let cfg = QuantConfig { weight_bits: 6, act_bits: 8 };
        let qw = QuantWeights { cfg, mats: (0..7).map(|_| QuantMatrix::quantize(&w, out, inp, 6)).collect() };
        let x: Vec<i32> = (0..inp as i32).map(|i| (i * 37) % 255 - 127).collect();
        let mut be = ClearBackend::new(&qw);
        let y = be.linear(0, Proj::Q, &x).unwrap();
        let m = qw.mat(0, Proj::Q);
        let s = m.strips();
        let wm = m.strip_field_mat(&s[0]);
        let xm = Mat::from_vec(1, inp, x.iter().map(|&v| lift(v as i64)).collect());
        let ym = matmul(&xm, &wm);
        let yi: Vec<i64> = ym.d.iter().map(|&v| centered(v)).collect();
        assert_eq!(yi, y);
    }

    #[test]
    fn bound_is_checked() {
        let cfg = LlamaConfig {
            hidden: 576,
            intermediate: 1536,
            layers: 1,
            heads: 9,
            kv_heads: 3,
            head_dim: 64,
            vocab: 10,
            rope_theta: 1e4,
            rms_eps: 1e-5,
            eos: vec![],
        };
        assert!(QuantConfig { weight_bits: 8, act_bits: 8 }.check_bound(&cfg).is_ok());
        assert!(QuantConfig { weight_bits: 8, act_bits: 12 }.check_bound(&cfg).is_ok());
        assert!(QuantConfig { weight_bits: 8, act_bits: 16 }.check_bound(&cfg).is_err());
    }

    // ----- residual hook, on a small synthetic model -----

    fn demo_hook(core: &LlamaCore) -> ResidualHook {
        let v: Vec<f32> = core.embedding(7).unwrap().to_vec();
        let r: Vec<f32> = core.embedding(11).unwrap().to_vec();
        ResidualHook::new()
            .steer(0, 6.0, v.clone())
            .ablate(0, &r)
            .probe(0, v.clone(), 0.5)
            .probe(1, r, -0.25)
    }

    fn spray_cfg() -> crate::backend::SprayConfig {
        use dragons_breath_core::security::SecurityTier;
        let mut c = crate::backend::SprayConfig::default();
        c.tier = SecurityTier::TestFast;
        c.loss = 0.25;
        c.byzantine = 0.10;
        c
    }

    #[test]
    fn steered_sprayed_run_matches_steered_clear_run_token_for_token() {
        use crate::backend::SprayedBackend;
        let (core, qw) = synthetic_model();
        let prompt = [3u32, 9, 14];
        let mut clear = QuantLinear { weights: &qw, backend: ClearBackend::new(&qw) };
        let mut sprayed = QuantLinear { weights: &qw, backend: SprayedBackend::new_simulated(&qw, spray_cfg()) };

        let mut h_clear = demo_hook(&core);
        let mut h_spray = demo_hook(&core);
        let t_clear = core.generate_with(&mut clear, &prompt, 6, &[], |_, _| {}, Some(&mut h_clear)).unwrap();
        let t_spray = core.generate_with(&mut sprayed, &prompt, 6, &[], |_, _| {}, Some(&mut h_spray)).unwrap();
        assert_eq!(t_clear, t_spray);
        assert_eq!(h_clear.readings, h_spray.readings);
        // 2 probes, one per layer, per token (prompt 3 + 5 fed-back generated tokens).
        assert_eq!(h_clear.readings.len(), 2 * 8);
        assert!(sprayed.backend.stats().droplets_ok > 0);
        assert_eq!(sprayed.backend.stats().honest_blamed, 0);

        // The hook has an effect: the next-token logits move.
        let logits = |lin: &mut QuantLinear<ClearBackend>, hook: Option<&mut ResidualHook>| {
            let mut cache = KvCache::new(&core.cfg);
            core.step_with(lin, &mut cache, 3, true, hook).unwrap().unwrap()
        };
        let mut hook = demo_hook(&core);
        assert_ne!(logits(&mut clear, Some(&mut hook)), logits(&mut clear, None));
    }

    #[test]
    fn steering_leaves_droplets_uniform_under_t_collusion() {
        use dragons_breath_core::field::{lift, Mat};
        use dragons_breath_core::raa::WeightHint;
        use dragons_breath_core::security::{Params, SecurityTier};
        use dragons_breath_core::spray::Sprayer;
        let (core, qw) = synthetic_model();
        let m = qw.mat(0, Proj::Q);
        let mut w = Mat::zeros(m.inp, m.out);
        for j in 0..m.out {
            for i in 0..m.inp {
                w.d[i * m.out + j] = lift(m.w[j * m.inp + i] as i64);
            }
        }
        let t = 2;
        let params = Params::new(SecurityTier::TestFast, m.inp, 1, t).unwrap();
        let hint = WeightHint::new(w, &params, &[9u8; 32]);
        // The stream entering layer 1 with and without steering at layer 0.
        let raw: Vec<f32> = core.embedding(3).unwrap().to_vec();
        let mut steered = raw.clone();
        demo_hook(&core).apply(0, 0, &mut steered).unwrap();
        assert_ne!(raw, steered);
        let row = |h: &[f32]| {
            let (q, _) = quantize_activation(h, 8);
            Mat::from_vec(1, q.len(), q.iter().map(|&v| lift(v as i64)).collect())
        };
        let entropy = [5u8; 32];
        let (xs, xu) = (row(&steered), row(&raw));
        let (a, b) = (Sprayer::new(&params, &hint, &entropy, &xs, b"s"), Sprayer::new(&params, &hint, &entropy, &xu, b"s"));
        let ids: Vec<u64> = (0..10).collect();
        for i in &ids {
            // The shape of a droplet is a function of entropy and id alone, never of the activation.
            assert_eq!(a.coefficients(*i), b.coefficients(*i));
            for j in &ids {
                if i < j {
                    // Any T droplets reveal zero dimensions of X: their queries are the masks' image under an
                    // invertible map, uniform whatever X is.
                    assert_eq!(a.collusion_leak_dims(&[*i, *j]), 0);
                    assert_eq!(b.collusion_leak_dims(&[*i, *j]), 0);
                }
            }
        }
    }

    /// Full model run; needs the model files (fetched into the cache dir on first use).
    #[test]
    #[ignore = "downloads ~270 MB on first run; run with DRAGONS_BREATH_REAL_MODEL=1 --ignored"]
    fn real_model_france() {
        if std::env::var_os("DRAGONS_BREATH_REAL_MODEL").is_none() {
            eprintln!("skipped: set DRAGONS_BREATH_REAL_MODEL=1");
            return;
        }
        let m = SmolLm::load(&default_model_dir().unwrap()).unwrap();
        let ids = m.tok.encode("<|im_start|>user\nhi<|im_end|>\n");
        assert_eq!(ids[0], m.tok.token_id("<|im_start|>").unwrap());
        let mut f = FloatLinear::load(&m.ck, &m.core.cfg).unwrap();
        let (text, _) = m.chat(&mut f, "What is the capital of France? Answer in one short sentence.", 32, |_, _| {}).unwrap();
        eprintln!("f32: {text}");
        assert!(text.contains("Paris"), "{text}");
    }
}
