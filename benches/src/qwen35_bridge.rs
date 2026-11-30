// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Bridge from the real `Qwen/Qwen3.5-0.8B-Base` checkpoint into the 3-custodian
//! odd-conductor `C_127^(7)` `TM-HSS` plastic memory.
//!
//! Frozen side (client, plaintext `f32` over the checkpoint's `BF16` weights): the
//! 248,320-row token embedding, then full Gated-DeltaNet decoder blocks below the feature layer
//! (zero-centred RMSNorm, `in_proj_{qkv,z,a,b}`, causal depthwise conv1d + SiLU, recurrent gated
//! delta rule, gated RMSNorm, `out_proj`, SwiGLU MLP), then the feature layer's mixer inputs:
//! 16-head `d_k = d_v = 128` `(q_t, k_t, v_t)` (L2-normalized `q`, `k`) and the gates `beta_t`, `exp(g_t)`.
//! Layers 0..=2 are reachable (layer 3 is full attention).
//!
//! Plastic side (3 custodians): the state `S_t` (one `128 x 128` matrix per head), held only as
//! `Z_q` shares (`q = 2^27 * p61`) in [`TmHssHeadState`] and updated by
//! [`TmHssHeadState::step_3custodian_full`] with fresh correlations every step.
//!
//! Key addressing. The custodian step is the integer delta rule
//! `S_t = alpha S_{t-1} + beta k (v - S_{t-1}^T k)^T` with no division anywhere. Along `k`
//! the post-update readout is `beta n v + (alpha - beta n) p` with `n = k.k`, so the rule
//! overwrites exactly, and the state stays bounded, only when `alpha = beta n = 1`: unit integer
//! keys `k = +-e_i`. A real key becomes a unit key through an [`Addressing`] mode: a stateless
//! public cross-polytope LSH (`argmax_i |(R k)_i|` with its sign, `R` = three rounds of
//! random-sign Walsh-Hadamard; Andoni et al., NeurIPS 2015), or a public per-head key directory
//! that matches real keys by cosine. Values stay the full 128-dim real activations, quantized at
//! `2^V_SHIFT`.

use crate::{
    add_p61, dkop27_round_to_p61, eval_mle_ext5, prove_sumcheck_ext5, sub_p61,
    verify_head_epoch_reverse_adjoint, verify_sumcheck_ext5, B61Ext5, BeaverRank1Corr, Dkop27Corr,
    Draw64, HeadEpochTrace, RieselLiftCorr, SplitMix64, Step3PartyOut, SumcheckProofExt5, TmClientKey,
    TmHssHeadState, TmRng, TmRowCapExceeded, TmSubringCt, GDN_DIM, GDN_EPOCH_STEPS, GDN_HEADS, P61, Q27P61, QUARTER27,
};
use std::collections::{BTreeMap, HashMap};
use std::fs::File;
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};
use std::thread;
use std::time::Instant;

pub use json::Json;

// ============================================================================
// 1. Minimal JSON reader (tokenizer.json and the safetensors header)
// ============================================================================

pub mod json {
    /// Parsed JSON value. Numbers keep their source text so `u64` offsets stay exact.
    #[derive(Debug, Clone, PartialEq)]
    pub enum Json {
        Null,
        Bool(bool),
        Num(String),
        Str(String),
        Arr(Vec<Json>),
        Obj(Vec<(String, Json)>),
    }

    const MAX_DEPTH: usize = 128;

    impl Json {
        pub fn parse(src: &[u8]) -> Result<Json, String> {
            let mut p = Parser { b: src, i: 0 };
            p.ws();
            let v = p.value(0)?;
            p.ws();
            if p.i != src.len() {
                return Err(p.err("trailing bytes"));
            }
            Ok(v)
        }

        pub fn get(&self, key: &str) -> Option<&Json> {
            match self {
                Json::Obj(kv) => kv.iter().find(|(k, _)| k == key).map(|(_, v)| v),
                _ => None,
            }
        }

        pub fn as_str(&self) -> Option<&str> {
            match self {
                Json::Str(s) => Some(s),
                _ => None,
            }
        }

        pub fn as_arr(&self) -> Option<&[Json]> {
            match self {
                Json::Arr(a) => Some(a),
                _ => None,
            }
        }

        pub fn as_obj(&self) -> Option<&[(String, Json)]> {
            match self {
                Json::Obj(kv) => Some(kv),
                _ => None,
            }
        }

        pub fn as_u64(&self) -> Option<u64> {
            match self {
                Json::Num(s) => s.parse().ok(),
                _ => None,
            }
        }
    }

    struct Parser<'a> {
        b: &'a [u8],
        i: usize,
    }

    impl Parser<'_> {
        fn err(&self, what: &str) -> String {
            format!("JSON: {what} at byte {}", self.i)
        }

        fn ws(&mut self) {
            while matches!(self.b.get(self.i), Some(b' ' | b'\t' | b'\n' | b'\r')) {
                self.i += 1;
            }
        }

        fn expect(&mut self, c: u8) -> Result<(), String> {
            if self.b.get(self.i) == Some(&c) {
                self.i += 1;
                Ok(())
            } else {
                Err(self.err(&format!("expected `{}`", c as char)))
            }
        }

        fn value(&mut self, depth: usize) -> Result<Json, String> {
            if depth > MAX_DEPTH {
                return Err(self.err("nesting too deep"));
            }
            match self.b.get(self.i) {
                None => Err(self.err("unexpected end")),
                Some(b'{') => {
                    self.i += 1;
                    let mut kv = Vec::new();
                    self.ws();
                    if self.b.get(self.i) == Some(&b'}') {
                        self.i += 1;
                        return Ok(Json::Obj(kv));
                    }
                    loop {
                        self.ws();
                        let k = self.string()?;
                        self.ws();
                        self.expect(b':')?;
                        self.ws();
                        let v = self.value(depth + 1)?;
                        kv.push((k, v));
                        self.ws();
                        match self.b.get(self.i) {
                            Some(b',') => self.i += 1,
                            Some(b'}') => {
                                self.i += 1;
                                return Ok(Json::Obj(kv));
                            }
                            _ => return Err(self.err("expected `,` or `}`")),
                        }
                    }
                }
                Some(b'[') => {
                    self.i += 1;
                    let mut arr = Vec::new();
                    self.ws();
                    if self.b.get(self.i) == Some(&b']') {
                        self.i += 1;
                        return Ok(Json::Arr(arr));
                    }
                    loop {
                        self.ws();
                        arr.push(self.value(depth + 1)?);
                        self.ws();
                        match self.b.get(self.i) {
                            Some(b',') => self.i += 1,
                            Some(b']') => {
                                self.i += 1;
                                return Ok(Json::Arr(arr));
                            }
                            _ => return Err(self.err("expected `,` or `]`")),
                        }
                    }
                }
                Some(b'"') => Ok(Json::Str(self.string()?)),
                Some(b't') => self.literal("true", Json::Bool(true)),
                Some(b'f') => self.literal("false", Json::Bool(false)),
                Some(b'n') => self.literal("null", Json::Null),
                Some(_) => self.number(),
            }
        }

        fn literal(&mut self, word: &str, v: Json) -> Result<Json, String> {
            if self.b[self.i..].starts_with(word.as_bytes()) {
                self.i += word.len();
                Ok(v)
            } else {
                Err(self.err("invalid literal"))
            }
        }

        fn digits(&mut self) -> usize {
            let s = self.i;
            while matches!(self.b.get(self.i), Some(b'0'..=b'9')) {
                self.i += 1;
            }
            self.i - s
        }

        fn number(&mut self) -> Result<Json, String> {
            let start = self.i;
            if self.b.get(self.i) == Some(&b'-') {
                self.i += 1;
            }
            if self.digits() == 0 {
                return Err(self.err("invalid number"));
            }
            if self.b.get(self.i) == Some(&b'.') {
                self.i += 1;
                if self.digits() == 0 {
                    return Err(self.err("invalid fraction"));
                }
            }
            if matches!(self.b.get(self.i), Some(b'e' | b'E')) {
                self.i += 1;
                if matches!(self.b.get(self.i), Some(b'+' | b'-')) {
                    self.i += 1;
                }
                if self.digits() == 0 {
                    return Err(self.err("invalid exponent"));
                }
            }
            let text =
                std::str::from_utf8(&self.b[start..self.i]).map_err(|_| self.err("number"))?;
            Ok(Json::Num(text.to_string()))
        }

        fn hex4(&mut self) -> Result<u32, String> {
            let h = self
                .b
                .get(self.i..self.i + 4)
                .ok_or_else(|| self.err("short \\u escape"))?;
            let s = std::str::from_utf8(h).map_err(|_| self.err("bad \\u escape"))?;
            let v = u32::from_str_radix(s, 16).map_err(|_| self.err("bad \\u escape"))?;
            self.i += 4;
            Ok(v)
        }

        fn string(&mut self) -> Result<String, String> {
            self.expect(b'"')?;
            let mut out: Vec<u8> = Vec::new();
            loop {
                let start = self.i;
                while let Some(&c) = self.b.get(self.i) {
                    if c == b'"' || c == b'\\' || c < 0x20 {
                        break;
                    }
                    self.i += 1;
                }
                out.extend_from_slice(&self.b[start..self.i]);
                match self.b.get(self.i) {
                    Some(b'"') => {
                        self.i += 1;
                        break;
                    }
                    Some(b'\\') => {
                        self.i += 1;
                        let c = *self
                            .b
                            .get(self.i)
                            .ok_or_else(|| self.err("dangling escape"))?;
                        self.i += 1;
                        match c {
                            b'"' => out.push(b'"'),
                            b'\\' => out.push(b'\\'),
                            b'/' => out.push(b'/'),
                            b'b' => out.push(0x08),
                            b'f' => out.push(0x0c),
                            b'n' => out.push(b'\n'),
                            b'r' => out.push(b'\r'),
                            b't' => out.push(b'\t'),
                            b'u' => {
                                let mut cp = self.hex4()?;
                                if (0xD800..0xDC00).contains(&cp) {
                                    self.expect(b'\\')?;
                                    self.expect(b'u')?;
                                    let lo = self.hex4()?;
                                    if !(0xDC00..0xE000).contains(&lo) {
                                        return Err(self.err("unpaired high surrogate"));
                                    }
                                    cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
                                } else if (0xDC00..0xE000).contains(&cp) {
                                    return Err(self.err("unpaired low surrogate"));
                                }
                                let ch =
                                    char::from_u32(cp).ok_or_else(|| self.err("bad code point"))?;
                                let mut buf = [0u8; 4];
                                out.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                            }
                            _ => return Err(self.err("unknown escape")),
                        }
                    }
                    _ => return Err(self.err("unterminated string or raw control byte")),
                }
            }
            String::from_utf8(out).map_err(|_| self.err("invalid UTF-8 in string"))
        }
    }
}

// ============================================================================
// 2. Safetensors shard reader (positional reads, no copies of untouched tensors)
// ============================================================================

#[derive(Debug, Clone)]
pub struct TensorMeta {
    pub dtype: String,
    pub shape: Vec<usize>,
    pub begin: u64,
    pub end: u64,
}

impl TensorMeta {
    pub fn numel(&self) -> usize {
        self.shape.iter().product()
    }
}

/// A `safetensors` shard read through `pread` (`FileExt::read_exact_at`): only the tensors a
/// caller asks for are ever read, and only the requested rows of the embedding table.
pub struct SafetensorsShard {
    file: File,
    data_start: u64,
    pub tensors: BTreeMap<String, TensorMeta>,
}

fn dtype_size(dtype: &str) -> Option<usize> {
    match dtype {
        "BF16" | "F16" | "U16" | "I16" => Some(2),
        "F32" | "I32" | "U32" => Some(4),
        "F64" | "I64" => Some(8),
        "U8" | "I8" | "BOOL" => Some(1),
        _ => None,
    }
}

#[inline]
fn bf16_to_f32(lo: u8, hi: u8) -> f32 {
    f32::from_bits((u16::from_le_bytes([lo, hi]) as u32) << 16)
}

fn decode_f32(dtype: &str, raw: &[u8]) -> Result<Vec<f32>, String> {
    match dtype {
        "BF16" => Ok(raw
            .chunks_exact(2)
            .map(|b| bf16_to_f32(b[0], b[1]))
            .collect()),
        "F32" => Ok(raw
            .chunks_exact(4)
            .map(|b| f32::from_le_bytes([b[0], b[1], b[2], b[3]]))
            .collect()),
        other => Err(format!("unsupported dtype {other}")),
    }
}

impl SafetensorsShard {
    pub fn open(path: &Path) -> Result<Self, String> {
        let file = File::open(path).map_err(|e| format!("open {}: {e}", path.display()))?;
        let file_len = file.metadata().map_err(|e| format!("metadata: {e}"))?.len();
        let mut len8 = [0u8; 8];
        file.read_exact_at(&mut len8, 0)
            .map_err(|e| format!("read header length: {e}"))?;
        let header_len = u64::from_le_bytes(len8);
        if header_len > (256 << 20) || 8 + header_len > file_len {
            return Err(format!(
                "implausible safetensors header length {header_len}"
            ));
        }
        let mut header = vec![0u8; header_len as usize];
        file.read_exact_at(&mut header, 8)
            .map_err(|e| format!("read header: {e}"))?;
        let root = Json::parse(&header)?;
        let data_start = 8 + header_len;
        let entries = root.as_obj().ok_or("safetensors header is not an object")?;
        let mut tensors = BTreeMap::new();
        for (name, v) in entries {
            if name == "__metadata__" {
                continue;
            }
            let dtype = v
                .get("dtype")
                .and_then(Json::as_str)
                .ok_or_else(|| format!("{name}: missing dtype"))?
                .to_string();
            let shape = v
                .get("shape")
                .and_then(Json::as_arr)
                .ok_or_else(|| format!("{name}: missing shape"))?
                .iter()
                .map(|d| d.as_u64().map(|x| x as usize))
                .collect::<Option<Vec<usize>>>()
                .ok_or_else(|| format!("{name}: bad shape"))?;
            let offs = v
                .get("data_offsets")
                .and_then(Json::as_arr)
                .ok_or_else(|| format!("{name}: missing data_offsets"))?;
            let (begin, end) = match offs {
                [a, b] => (
                    a.as_u64().ok_or_else(|| format!("{name}: bad offset"))?,
                    b.as_u64().ok_or_else(|| format!("{name}: bad offset"))?,
                ),
                _ => return Err(format!("{name}: data_offsets must have 2 entries")),
            };
            let meta = TensorMeta {
                dtype,
                shape,
                begin,
                end,
            };
            if begin > end || data_start + end > file_len {
                return Err(format!("{name}: offsets out of bounds"));
            }
            if let Some(sz) = dtype_size(&meta.dtype) {
                if (end - begin) as usize != meta.numel() * sz {
                    return Err(format!("{name}: byte length does not match shape x dtype"));
                }
            }
            tensors.insert(name.clone(), meta);
        }
        Ok(Self {
            file,
            data_start,
            tensors,
        })
    }

    pub fn meta(&self, name: &str) -> Result<&TensorMeta, String> {
        self.tensors
            .get(name)
            .ok_or_else(|| format!("missing tensor {name}"))
    }

    /// Reads a whole `BF16`/`F32` tensor into `f32`.
    pub fn read_f32(&self, name: &str) -> Result<(Vec<usize>, Vec<f32>), String> {
        let m = self.meta(name)?;
        let mut raw = vec![0u8; (m.end - m.begin) as usize];
        self.file
            .read_exact_at(&mut raw, self.data_start + m.begin)
            .map_err(|e| format!("read {name}: {e}"))?;
        Ok((m.shape.clone(), decode_f32(&m.dtype, &raw)?))
    }

    /// Raw little-endian bytes of a whole tensor (any dtype).
    pub fn read_raw(&self, name: &str) -> Result<Vec<u8>, String> {
        let m = self.meta(name)?;
        let mut raw = vec![0u8; (m.end - m.begin) as usize];
        self.file
            .read_exact_at(&mut raw, self.data_start + m.begin)
            .map_err(|e| format!("read {name}: {e}"))?;
        Ok(raw)
    }

    /// Raw bytes of selected rows of a 2D tensor of a fixed-size dtype, concatenated in `rows` order.
    pub fn read_rows_raw(&self, name: &str, rows: &[usize]) -> Result<Vec<u8>, String> {
        let m = self.meta(name)?;
        if m.shape.len() != 2 {
            return Err(format!("{name}: expected a 2D tensor"));
        }
        let sz = dtype_size(&m.dtype).ok_or_else(|| format!("{name}: unknown dtype"))?;
        let row_bytes = m.shape[1] * sz;
        let mut out = vec![0u8; rows.len() * row_bytes];
        for (dst, &r) in out.chunks_exact_mut(row_bytes).zip(rows) {
            if r >= m.shape[0] {
                return Err(format!("{name}: row {r} out of range {}", m.shape[0]));
            }
            self.file
                .read_exact_at(dst, self.data_start + m.begin + (r * row_bytes) as u64)
                .map_err(|e| format!("read {name}[{r}]: {e}"))?;
        }
        Ok(out)
    }

    /// Reads selected rows of a 2D `BF16`/`F32` tensor (row-major) into `f32`.
    pub fn read_rows_f32(&self, name: &str, rows: &[usize]) -> Result<Vec<f32>, String> {
        let m = self.meta(name)?;
        if m.shape.len() != 2 {
            return Err(format!("{name}: expected a 2D tensor"));
        }
        let sz = dtype_size(&m.dtype).ok_or_else(|| format!("{name}: unknown dtype"))?;
        let row_bytes = m.shape[1] * sz;
        let mut out = Vec::with_capacity(rows.len() * m.shape[1]);
        let mut raw = vec![0u8; row_bytes];
        for &r in rows {
            if r >= m.shape[0] {
                return Err(format!("{name}: row {r} out of range {}", m.shape[0]));
            }
            let off = self.data_start + m.begin + (r * row_bytes) as u64;
            self.file
                .read_exact_at(&mut raw, off)
                .map_err(|e| format!("read {name}[{r}]: {e}"))?;
            out.extend(decode_f32(&m.dtype, &raw)?);
        }
        Ok(out)
    }
}

// ============================================================================
// 3. Qwen3.5 byte-level BPE tokenizer (from tokenizer.json)
// ============================================================================

/// The exact `Split` pre-tokenizer pattern this implementation reproduces (ASCII domain).
/// `QwenBpeTokenizer::from_file` refuses a tokenizer.json whose pattern differs.
pub const QWEN35_PRETOKENIZE_PATTERN: &str = r"(?i:'s|'t|'re|'ve|'m|'ll|'d)|[^\r\n\p{L}\p{N}]?[\p{L}\p{M}]+|\p{N}| ?[^\s\p{L}\p{M}\p{N}]+[\r\n]*|\s*[\r\n]+|\s+(?!\S)|\s+";

/// GPT-2 `bytes_to_unicode` table used by the `ByteLevel` pre-tokenizer.
pub fn byte_level_alphabet() -> [char; 256] {
    let mut table = ['\0'; 256];
    let mut extra = 0u32;
    for b in 0..=255u8 {
        let direct = (b'!'..=b'~').contains(&b) || (0xA1..=0xAC).contains(&b) || b >= 0xAE;
        table[b as usize] = if direct {
            char::from_u32(b as u32).unwrap()
        } else {
            let c = char::from_u32(256 + extra).unwrap();
            extra += 1;
            c
        };
    }
    table
}

#[inline]
fn is_ws(b: u8) -> bool {
    matches!(b, b' ' | b'\t' | b'\n' | 0x0b | 0x0c | b'\r')
}

#[inline]
fn is_other(b: u8) -> bool {
    !is_ws(b) && !b.is_ascii_alphanumeric()
}

/// Splits ASCII text exactly as [`QWEN35_PRETOKENIZE_PATTERN`] does (leftmost-first alternation
/// with backtracking). On ASCII `\p{L}` is `[A-Za-z]`, `\p{N}` is `[0-9]`, `\p{M}` is empty and
/// `\s` is `[\t\n\v\f\r ]`. Non-ASCII input is rejected rather than approximated.
pub fn pretokenize_ascii(text: &str) -> Result<Vec<&str>, String> {
    if !text.is_ascii() {
        return Err(
            "pretokenize_ascii: non-ASCII input (Unicode classes and NFC are not implemented)"
                .into(),
        );
    }
    let b = text.as_bytes();
    let n = b.len();
    let mut out = Vec::new();
    let mut i = 0usize;
    let letters_from = |mut j: usize| {
        while j < n && b[j].is_ascii_alphabetic() {
            j += 1;
        }
        j
    };
    while i < n {
        let c = b[i];
        let next = b.get(i + 1).copied();
        // 1. (?i:'s|'t|'re|'ve|'m|'ll|'d)
        let contraction = if c == b'\'' {
            let l1 = next.map(|x| x.to_ascii_lowercase());
            let l2 = b.get(i + 2).map(|x| x.to_ascii_lowercase());
            match (l1, l2) {
                (Some(b's' | b't' | b'm' | b'd'), _) => Some(2),
                (Some(b'r'), Some(b'e')) | (Some(b'v'), Some(b'e')) | (Some(b'l'), Some(b'l')) => {
                    Some(3)
                }
                _ => None,
            }
        } else {
            None
        };
        let len = if let Some(l) = contraction {
            l
        } else if c != b'\r'
            && c != b'\n'
            && !c.is_ascii_alphanumeric()
            && next.is_some_and(|x| x.is_ascii_alphabetic())
        {
            // 2a. [^\r\n\p{L}\p{N}][\p{L}\p{M}]+
            letters_from(i + 1) - i
        } else if c.is_ascii_alphabetic() {
            // 2b. [\p{L}\p{M}]+
            letters_from(i) - i
        } else if c.is_ascii_digit() {
            // 3. \p{N}
            1
        } else if (c == b' ' && next.is_some_and(is_other)) || is_other(c) {
            // 4.  ?[^\s\p{L}\p{M}\p{N}]+[\r\n]*
            let mut j = if c == b' ' { i + 1 } else { i };
            while j < n && is_other(b[j]) {
                j += 1;
            }
            while j < n && (b[j] == b'\r' || b[j] == b'\n') {
                j += 1;
            }
            j - i
        } else {
            // whitespace run [i, e)
            let mut e = i;
            while e < n && is_ws(b[e]) {
                e += 1;
            }
            if let Some(last_nl) = (i..e).rev().find(|&j| b[j] == b'\r' || b[j] == b'\n') {
                // 5. \s*[\r\n]+
                last_nl + 1 - i
            } else if e == n {
                // 6. \s+(?!\S) at end of input
                e - i
            } else if e - i >= 2 {
                // 6. \s+(?!\S) backtracks one char before the following non-space
                e - 1 - i
            } else {
                // 7. \s+
                e - i
            }
        };
        out.push(&text[i..i + len]);
        i += len;
    }
    Ok(out)
}

pub struct QwenBpeTokenizer {
    byte_ids: [u32; 256],
    merges: HashMap<(u32, u32), (u32, u32)>, // (left, right) -> (rank, merged id)
    id_to_token: HashMap<u32, String>,
    added_contents: Vec<String>,
    pub model_vocab_len: usize,
    pub max_token_id: u32,
}

impl QwenBpeTokenizer {
    pub fn from_file(path: &Path) -> Result<Self, String> {
        let raw = std::fs::read(path).map_err(|e| format!("read {}: {e}", path.display()))?;
        let root = Json::parse(&raw)?;
        let model = root.get("model").ok_or("tokenizer.json: missing model")?;
        if model.get("type").and_then(Json::as_str) != Some("BPE") {
            return Err("tokenizer.json: model.type is not BPE".into());
        }
        if root
            .get("normalizer")
            .and_then(|n| n.get("type"))
            .and_then(Json::as_str)
            != Some("NFC")
        {
            return Err("tokenizer.json: expected an NFC normalizer".into());
        }
        let pattern = root
            .get("pre_tokenizer")
            .and_then(|p| p.get("pretokenizers"))
            .and_then(Json::as_arr)
            .and_then(|a| a.first())
            .and_then(|s| s.get("pattern"))
            .and_then(|p| p.get("Regex"))
            .and_then(Json::as_str);
        if pattern != Some(QWEN35_PRETOKENIZE_PATTERN) {
            return Err(format!(
                "tokenizer.json: unexpected pre-tokenizer pattern {pattern:?}"
            ));
        }

        let vocab_obj = model
            .get("vocab")
            .and_then(Json::as_obj)
            .ok_or("missing model.vocab")?;
        let mut vocab: HashMap<&str, u32> = HashMap::with_capacity(vocab_obj.len());
        let mut id_to_token = HashMap::with_capacity(vocab_obj.len() + 32);
        let mut max_token_id = 0u32;
        for (tok, id) in vocab_obj {
            let id = id
                .as_u64()
                .ok_or_else(|| format!("non-integer id for {tok:?}"))? as u32;
            vocab.insert(tok.as_str(), id);
            id_to_token.insert(id, tok.clone());
            max_token_id = max_token_id.max(id);
        }

        let alphabet = byte_level_alphabet();
        let mut byte_ids = [0u32; 256];
        for (b, dst) in byte_ids.iter_mut().enumerate() {
            let s = alphabet[b].to_string();
            *dst = *vocab
                .get(s.as_str())
                .ok_or_else(|| format!("byte {b} missing from vocab"))?;
        }

        let merges_arr = model
            .get("merges")
            .and_then(Json::as_arr)
            .ok_or("missing model.merges")?;
        let mut merges = HashMap::with_capacity(merges_arr.len());
        let mut joined = String::new();
        for (rank, m) in merges_arr.iter().enumerate() {
            let (a, b) = match m {
                Json::Str(s) => s
                    .split_once(' ')
                    .ok_or_else(|| format!("bad merge {s:?}"))?,
                Json::Arr(pair) => match pair.as_slice() {
                    [Json::Str(a), Json::Str(b)] => (a.as_str(), b.as_str()),
                    _ => return Err(format!("bad merge entry #{rank}")),
                },
                _ => return Err(format!("bad merge entry #{rank}")),
            };
            joined.clear();
            joined.push_str(a);
            joined.push_str(b);
            let ia = *vocab
                .get(a)
                .ok_or_else(|| format!("merge #{rank}: {a:?} not in vocab"))?;
            let ib = *vocab
                .get(b)
                .ok_or_else(|| format!("merge #{rank}: {b:?} not in vocab"))?;
            let im = *vocab
                .get(joined.as_str())
                .ok_or_else(|| format!("merge #{rank}: result not in vocab"))?;
            merges.entry((ia, ib)).or_insert((rank as u32, im));
        }

        let mut added_contents = Vec::new();
        for a in root
            .get("added_tokens")
            .and_then(Json::as_arr)
            .unwrap_or(&[])
        {
            if let (Some(c), Some(id)) = (
                a.get("content").and_then(Json::as_str),
                a.get("id").and_then(Json::as_u64),
            ) {
                id_to_token.insert(id as u32, c.to_string());
                added_contents.push(c.to_string());
                max_token_id = max_token_id.max(id as u32);
            }
        }
        Ok(Self {
            byte_ids,
            merges,
            id_to_token,
            added_contents,
            model_vocab_len: vocab_obj.len(),
            max_token_id,
        })
    }

    fn bpe(&self, piece: &[u8], out: &mut Vec<u32>) {
        let mut parts: Vec<u32> = piece.iter().map(|&b| self.byte_ids[b as usize]).collect();
        while parts.len() > 1 {
            let best = parts
                .windows(2)
                .enumerate()
                .filter_map(|(i, w)| {
                    self.merges
                        .get(&(w[0], w[1]))
                        .map(|&(rank, id)| (rank, i, id))
                })
                .min();
            match best {
                Some((_, i, id)) => {
                    parts[i] = id;
                    parts.remove(i + 1);
                }
                None => break,
            }
        }
        out.extend(parts);
    }

    /// Encodes plain ASCII text (no special tokens, `add_special_tokens = false`).
    pub fn encode(&self, text: &str) -> Result<Vec<u32>, String> {
        if let Some(sp) = self
            .added_contents
            .iter()
            .find(|c| text.contains(c.as_str()))
        {
            return Err(format!(
                "text contains added token {sp:?}; special-token splitting is not implemented"
            ));
        }
        let mut out = Vec::new();
        for piece in pretokenize_ascii(text)? {
            self.bpe(piece.as_bytes(), &mut out);
        }
        Ok(out)
    }

    /// Id of an added (special) token such as `<|im_start|>`.
    pub fn added_token_id(&self, content: &str) -> Option<u32> {
        if !self.added_contents.iter().any(|c| c == content) {
            return None;
        }
        self.id_to_token.iter().find(|(_, t)| t.as_str() == content).map(|(&id, _)| id)
    }

    /// Encodes ASCII text that may contain added tokens: added tokens map to their ids (longest match
    /// first), every span between them is BPE-encoded with [`Self::encode`].
    pub fn encode_with_specials(&self, text: &str) -> Result<Vec<u32>, String> {
        let mut specials: Vec<&String> = self.added_contents.iter().filter(|c| !c.is_empty()).collect();
        specials.sort_by_key(|c| std::cmp::Reverse(c.len()));
        let mut out = Vec::new();
        let mut rest = text;
        while !rest.is_empty() {
            let hit = specials.iter().filter_map(|c| rest.find(c.as_str()).map(|pos| (pos, *c))).min_by_key(|&(pos, c)| (pos, std::cmp::Reverse(c.len())));
            match hit {
                Some((pos, c)) => {
                    if pos > 0 {
                        out.extend(self.encode(&rest[..pos])?);
                    }
                    out.push(self.added_token_id(c).ok_or_else(|| format!("no id for {c}"))?);
                    rest = &rest[pos + c.len()..];
                }
                None => {
                    out.extend(self.encode(rest)?);
                    break;
                }
            }
        }
        Ok(out)
    }

    /// Token string with the byte-level alphabet mapped back to bytes (lossy for display).
    pub fn token_text(&self, id: u32) -> String {
        let Some(tok) = self.id_to_token.get(&id) else {
            return format!("<{id}>");
        };
        let alphabet = byte_level_alphabet();
        let bytes: Vec<u8> = tok
            .chars()
            .map(|ch| {
                alphabet
                    .iter()
                    .position(|&a| a == ch)
                    .map_or(b'?', |b| b as u8)
            })
            .collect();
        String::from_utf8_lossy(&bytes).into_owned()
    }
}

// ============================================================================
// 4. Frozen Qwen3.5 Gated-DeltaNet blocks and feature extraction (BF16 weights, f32 math)
// ============================================================================

pub const QWEN35_D_MODEL: usize = 1024;
pub const QWEN35_VOCAB: usize = 248_320;
pub const QWEN35_QKV_DIM: usize = 3 * GDN_HEADS * GDN_DIM; // 6,144
pub const QWEN35_CONV_W: usize = 4;
pub const QWEN35_RMS_EPS: f32 = 1e-6;
pub const QWEN35_SAFETENSORS: &str = "model.safetensors-00001-of-00001.safetensors";
pub const QWEN35_TOKENIZER: &str = "tokenizer.json";
const EMBED: &str = "model.language_model.embed_tokens.weight";

pub const QWEN35_D_FF: usize = 3584;

/// One Qwen3.5 Gated-DeltaNet decoder block (`layer % 4 != 3`).
pub struct GdnBlock {
    pub layer: usize,
    ln_w: Vec<f32>,
    qkv_w: Vec<f32>,   // [6144, 1024]
    conv_w: Vec<f32>,  // [6144, 4]
    a_w: Vec<f32>,     // [16, 1024]
    b_w: Vec<f32>,     // [16, 1024]
    a_log: Vec<f32>,   // [16]
    dt_bias: Vec<f32>, // [16]
    z_w: Vec<f32>,     // [2048, 1024]
    norm_w: Vec<f32>,  // [128]
    out_w: Vec<f32>,   // [1024, 2048]
    post_ln_w: Vec<f32>,
    gate_w: Vec<f32>, // [3584, 1024]
    up_w: Vec<f32>,   // [3584, 1024]
    down_w: Vec<f32>, // [1024, 3584]
}

fn expect_shape(name: &str, got: &[usize], want: &[usize]) -> Result<(), String> {
    if got == want {
        Ok(())
    } else {
        Err(format!("{name}: shape {got:?}, expected {want:?}"))
    }
}

fn rmsnorm_zero_centred(x: &[f32], w: &[f32], dim: usize) -> Vec<f32> {
    let mut out = vec![0.0f32; x.len()];
    for (xr, or) in x.chunks_exact(dim).zip(out.chunks_exact_mut(dim)) {
        let inv =
            1.0 / (xr.iter().map(|v| v * v).sum::<f32>() / dim as f32 + QWEN35_RMS_EPS).sqrt();
        for ((o, &v), &g) in or.iter_mut().zip(xr).zip(w) {
            *o = v * inv * (1.0 + g);
        }
    }
    out
}

/// Mixer inputs of one block: conv'd, L2-normalized `q` (scaled by `1/sqrt(d_k)`), `k`, raw `v`,
/// gates, and the output-gate projection `z`.
struct MixerFeatures {
    q: Vec<f32>,
    k: Vec<f32>,
    v: Vec<f32>,
    beta: Vec<f32>,
    decay: Vec<f32>,
    z: Vec<f32>,
}

impl GdnBlock {
    pub fn load(shard: &SafetensorsShard, layer: usize) -> Result<Self, String> {
        if layer % 4 == 3 || layer >= 24 {
            return Err(format!("layer {layer} is not a Gated-DeltaNet layer"));
        }
        let pfx = format!("model.language_model.layers.{layer}");
        let rd = |suffix: &str, want: &[usize]| -> Result<Vec<f32>, String> {
            let name = format!("{pfx}.{suffix}");
            let (shape, data) = shard.read_f32(&name)?;
            expect_shape(&name, &shape, want)?;
            Ok(data)
        };
        let hd = GDN_HEADS * GDN_DIM;
        Ok(Self {
            layer,
            ln_w: rd("input_layernorm.weight", &[QWEN35_D_MODEL])?,
            qkv_w: rd(
                "linear_attn.in_proj_qkv.weight",
                &[QWEN35_QKV_DIM, QWEN35_D_MODEL],
            )?,
            conv_w: rd(
                "linear_attn.conv1d.weight",
                &[QWEN35_QKV_DIM, 1, QWEN35_CONV_W],
            )?,
            a_w: rd("linear_attn.in_proj_a.weight", &[GDN_HEADS, QWEN35_D_MODEL])?,
            b_w: rd("linear_attn.in_proj_b.weight", &[GDN_HEADS, QWEN35_D_MODEL])?,
            a_log: rd("linear_attn.A_log", &[GDN_HEADS])?,
            dt_bias: rd("linear_attn.dt_bias", &[GDN_HEADS])?,
            z_w: rd("linear_attn.in_proj_z.weight", &[hd, QWEN35_D_MODEL])?,
            norm_w: rd("linear_attn.norm.weight", &[GDN_DIM])?,
            out_w: rd("linear_attn.out_proj.weight", &[QWEN35_D_MODEL, hd])?,
            post_ln_w: rd("post_attention_layernorm.weight", &[QWEN35_D_MODEL])?,
            gate_w: rd("mlp.gate_proj.weight", &[QWEN35_D_FF, QWEN35_D_MODEL])?,
            up_w: rd("mlp.up_proj.weight", &[QWEN35_D_FF, QWEN35_D_MODEL])?,
            down_w: rd("mlp.down_proj.weight", &[QWEN35_D_MODEL, QWEN35_D_FF])?,
        })
    }

    /// input RMSNorm -> `in_proj_{qkv,z,a,b}` -> causal depthwise conv1d (width 4, zero initial
    /// state) + SiLU -> per-head L2 norm; `beta = sigmoid(b)`, `exp(g) = exp(-exp(A_log) softplus(a + dt_bias))`.
    fn mixer_features(&self, hidden: &[f32], seq: usize) -> MixerFeatures {
        let x = rmsnorm_zero_centred(hidden, &self.ln_w, QWEN35_D_MODEL);
        let hd = GDN_HEADS * GDN_DIM;
        let qkv = matmul_xwt(&x, seq, &self.qkv_w, QWEN35_QKV_DIM, QWEN35_D_MODEL);
        let z = matmul_xwt(&x, seq, &self.z_w, hd, QWEN35_D_MODEL);
        let a = matmul_xwt(&x, seq, &self.a_w, GDN_HEADS, QWEN35_D_MODEL);
        let b = matmul_xwt(&x, seq, &self.b_w, GDN_HEADS, QWEN35_D_MODEL);
        let mut conv = vec![0.0f32; seq * QWEN35_QKV_DIM];
        for t in 0..seq {
            for ch in 0..QWEN35_QKV_DIM {
                let mut s = 0.0f32;
                for kw in 0..QWEN35_CONV_W {
                    if let Some(src) = (t + kw).checked_sub(QWEN35_CONV_W - 1) {
                        s += qkv[src * QWEN35_QKV_DIM + ch] * self.conv_w[ch * QWEN35_CONV_W + kw];
                    }
                }
                conv[t * QWEN35_QKV_DIM + ch] = silu(s);
            }
        }
        let mut q = vec![0.0f32; seq * hd];
        let mut k = vec![0.0f32; seq * hd];
        let mut v = vec![0.0f32; seq * hd];
        let mut beta = vec![0.0f32; seq * GDN_HEADS];
        let mut decay = vec![0.0f32; seq * GDN_HEADS];
        let q_scale = 1.0 / (GDN_DIM as f32).sqrt();
        for t in 0..seq {
            let row = &conv[t * QWEN35_QKV_DIM..(t + 1) * QWEN35_QKV_DIM];
            q[t * hd..(t + 1) * hd].copy_from_slice(&row[..hd]);
            k[t * hd..(t + 1) * hd].copy_from_slice(&row[hd..2 * hd]);
            v[t * hd..(t + 1) * hd].copy_from_slice(&row[2 * hd..]);
            for h in 0..GDN_HEADS {
                let o = t * hd + h * GDN_DIM;
                l2_normalize(&mut q[o..o + GDN_DIM], q_scale);
                l2_normalize(&mut k[o..o + GDN_DIM], 1.0);
                let i = t * GDN_HEADS + h;
                beta[i] = 1.0 / (1.0 + (-b[i]).exp());
                decay[i] = (-self.a_log[h].exp() * softplus(a[i] + self.dt_bias[h])).exp();
            }
        }
        MixerFeatures {
            q,
            k,
            v,
            beta,
            decay,
            z,
        }
    }

    /// Full block: `h + out_proj(RMSNormGated(GDN(h), z))`, then `+ down(silu(gate) * up)`.
    /// The gated delta rule runs in its recurrent form in `f32` from `S_0 = 0`.
    fn forward(&self, hidden: &[f32], seq: usize) -> Vec<f32> {
        let f = self.mixer_features(hidden, seq);
        let hd = GDN_HEADS * GDN_DIM;
        let mut core = vec![0.0f32; seq * hd];
        for h in 0..GDN_HEADS {
            let mut st = vec![0.0f32; GDN_DIM * GDN_DIM]; // st[i * d_v + j]
            for t in 0..seq {
                let o = t * hd + h * GDN_DIM;
                let (qt, kt, vt) = (
                    &f.q[o..o + GDN_DIM],
                    &f.k[o..o + GDN_DIM],
                    &f.v[o..o + GDN_DIM],
                );
                let dec = f.decay[t * GDN_HEADS + h];
                let bt = f.beta[t * GDN_HEADS + h];
                for x in st.iter_mut() {
                    *x *= dec;
                }
                let mut kv = [0.0f32; GDN_DIM];
                for (i, &ki) in kt.iter().enumerate() {
                    for (acc, &s) in kv.iter_mut().zip(&st[i * GDN_DIM..(i + 1) * GDN_DIM]) {
                        *acc += s * ki;
                    }
                }
                let delta: [f32; GDN_DIM] = std::array::from_fn(|j| (vt[j] - kv[j]) * bt);
                for (i, &ki) in kt.iter().enumerate() {
                    for (s, &dj) in st[i * GDN_DIM..(i + 1) * GDN_DIM].iter_mut().zip(&delta) {
                        *s += ki * dj;
                    }
                }
                let out = &mut core[o..o + GDN_DIM];
                for (i, &qi) in qt.iter().enumerate() {
                    for (y, &s) in out.iter_mut().zip(&st[i * GDN_DIM..(i + 1) * GDN_DIM]) {
                        *y += s * qi;
                    }
                }
            }
        }
        for (cr, zr) in core
            .chunks_exact_mut(GDN_DIM)
            .zip(f.z.chunks_exact(GDN_DIM))
        {
            let inv = 1.0
                / (cr.iter().map(|v| v * v).sum::<f32>() / GDN_DIM as f32 + QWEN35_RMS_EPS).sqrt();
            for ((c, &w), &zg) in cr.iter_mut().zip(&self.norm_w).zip(zr) {
                *c = w * (*c * inv) * silu(zg);
            }
        }
        let attn = matmul_xwt(&core, seq, &self.out_w, QWEN35_D_MODEL, hd);
        let mut h1: Vec<f32> = hidden.iter().zip(&attn).map(|(a, b)| a + b).collect();
        let x2 = rmsnorm_zero_centred(&h1, &self.post_ln_w, QWEN35_D_MODEL);
        let g = matmul_xwt(&x2, seq, &self.gate_w, QWEN35_D_FF, QWEN35_D_MODEL);
        let u = matmul_xwt(&x2, seq, &self.up_w, QWEN35_D_FF, QWEN35_D_MODEL);
        let act: Vec<f32> = g.iter().zip(&u).map(|(&a, &b)| silu(a) * b).collect();
        let down = matmul_xwt(&act, seq, &self.down_w, QWEN35_D_MODEL, QWEN35_D_FF);
        for (x, d) in h1.iter_mut().zip(&down) {
            *x += d;
        }
        h1
    }
}

/// Per-token activations of the feature layer's Gated-DeltaNet mixer, laid out `[t][h][d]`.
pub struct GdnFeatures {
    pub token_ids: Vec<u32>,
    pub q: Vec<f32>, // L2-normalized, scaled by 1/sqrt(d_k)
    pub k: Vec<f32>, // L2-normalized
    pub v: Vec<f32>,
    pub beta: Vec<f32>,  // [t][h] sigmoid(b)
    pub decay: Vec<f32>, // [t][h] exp(g), g = -exp(A_log) softplus(a + dt_bias)
}

impl GdnFeatures {
    pub fn len(&self) -> usize {
        self.token_ids.len()
    }

    pub fn is_empty(&self) -> bool {
        self.token_ids.is_empty()
    }

    fn at(x: &[f32], t: usize, h: usize) -> &[f32] {
        let o = (t * GDN_HEADS + h) * GDN_DIM;
        &x[o..o + GDN_DIM]
    }

    pub fn q_head(&self, t: usize, h: usize) -> &[f32] {
        Self::at(&self.q, t, h)
    }

    pub fn k_head(&self, t: usize, h: usize) -> &[f32] {
        Self::at(&self.k, t, h)
    }

    pub fn v_head(&self, t: usize, h: usize) -> &[f32] {
        Self::at(&self.v, t, h)
    }
}

#[inline]
fn dot_f32(a: &[f32], b: &[f32]) -> f32 {
    let mut acc = [0.0f32; 8];
    let mut ca = a.chunks_exact(8);
    let mut cb = b.chunks_exact(8);
    for (x, y) in (&mut ca).zip(&mut cb) {
        for l in 0..8 {
            acc[l] += x[l] * y[l];
        }
    }
    let tail: f32 = ca
        .remainder()
        .iter()
        .zip(cb.remainder())
        .map(|(x, y)| x * y)
        .sum();
    acc.iter().sum::<f32>() + tail
}

#[inline]
fn silu(x: f32) -> f32 {
    x / (1.0 + (-x).exp())
}

#[inline]
fn softplus(x: f32) -> f32 {
    if x > 20.0 {
        x
    } else {
        x.exp().ln_1p()
    }
}

/// `y[t][o] = sum_d x[t][d] w[o][d]`, parallel over output rows.
fn matmul_xwt(x: &[f32], seq: usize, w: &[f32], out_dim: usize, in_dim: usize) -> Vec<f32> {
    let workers = thread::available_parallelism()
        .map_or(4, |n| n.get())
        .min(out_dim);
    let rows_per = out_dim.div_ceil(workers);
    let mut by_row = vec![0.0f32; out_dim * seq];
    thread::scope(|s| {
        for (ci, chunk) in by_row.chunks_mut(rows_per * seq).enumerate() {
            s.spawn(move || {
                for (r, dst) in chunk.chunks_mut(seq).enumerate() {
                    let o = ci * rows_per + r;
                    let wr = &w[o * in_dim..(o + 1) * in_dim];
                    for (t, d) in dst.iter_mut().enumerate() {
                        *d = dot_f32(&x[t * in_dim..(t + 1) * in_dim], wr);
                    }
                }
            });
        }
    });
    let mut y = vec![0.0f32; seq * out_dim];
    for o in 0..out_dim {
        for t in 0..seq {
            y[t * out_dim + o] = by_row[o * seq + t];
        }
    }
    y
}

fn l2_normalize(x: &mut [f32], scale: f32) {
    let inv = 1.0 / (x.iter().map(|v| v * v).sum::<f32>() + 1e-6).sqrt();
    for v in x {
        *v *= inv * scale;
    }
}

/// Locally cached checkpoint: tokenizer + shard + GDN blocks `0..=feature_layer`.
pub struct Qwen35Checkpoint {
    pub dir: PathBuf,
    pub tokenizer: QwenBpeTokenizer,
    pub shard: SafetensorsShard,
    pub blocks: Vec<GdnBlock>,
    pub load_ms: LoadTimings,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct LoadTimings {
    pub tokenizer_ms: f64,
    pub shard_header_ms: f64,
    pub weights_ms: f64,
}

/// Deepest layer reachable through Gated-DeltaNet blocks only (layer 3 is full attention).
pub const QWEN35_MAX_GDN_PREFIX_LAYER: usize = 2;

impl Qwen35Checkpoint {
    /// Opens the snapshot and loads blocks `0..=feature_layer` (`feature_layer <= 2`).
    pub fn open(dir: &Path, feature_layer: usize) -> Result<Self, String> {
        if feature_layer > QWEN35_MAX_GDN_PREFIX_LAYER {
            return Err(format!(
                "feature layer {feature_layer} needs the full-attention layer 3 below it"
            ));
        }
        let t0 = Instant::now();
        let tokenizer = QwenBpeTokenizer::from_file(&dir.join(QWEN35_TOKENIZER))?;
        let tokenizer_ms = ms_since(t0);
        let t0 = Instant::now();
        let shard = SafetensorsShard::open(&dir.join(QWEN35_SAFETENSORS))?;
        let shard_header_ms = ms_since(t0);
        let emb = shard.meta(EMBED)?;
        expect_shape(EMBED, &emb.shape, &[QWEN35_VOCAB, QWEN35_D_MODEL])?;
        if emb.dtype != "BF16" {
            return Err(format!("{EMBED}: expected BF16, got {}", emb.dtype));
        }
        let t0 = Instant::now();
        let blocks = (0..=feature_layer)
            .map(|l| GdnBlock::load(&shard, l))
            .collect::<Result<Vec<_>, _>>()?;
        let weights_ms = ms_since(t0);
        Ok(Self {
            dir: dir.to_path_buf(),
            tokenizer,
            shard,
            blocks,
            load_ms: LoadTimings {
                tokenizer_ms,
                shard_header_ms,
                weights_ms,
            },
        })
    }

    pub fn feature_layer(&self) -> usize {
        self.blocks.len() - 1
    }

    /// Frozen path: BF16 embedding rows -> full GDN blocks `0..feature_layer` -> the feature
    /// layer's mixer inputs `(q, k, v, beta, exp(g))`.
    pub fn extract_features(&self, token_ids: &[u32]) -> Result<GdnFeatures, String> {
        let seq = token_ids.len();
        let rows: Vec<usize> = token_ids.iter().map(|&t| t as usize).collect();
        let mut hidden = self.shard.read_rows_f32(EMBED, &rows)?;
        let (last, below) = self.blocks.split_last().ok_or("no blocks loaded")?;
        for blk in below {
            hidden = blk.forward(&hidden, seq);
        }
        let f = last.mixer_features(&hidden, seq);
        let all =
            f.q.iter()
                .chain(&f.k)
                .chain(&f.v)
                .chain(&f.beta)
                .chain(&f.decay);
        if let Some(bad) = all.into_iter().find(|x| !x.is_finite()) {
            return Err(format!("non-finite activation {bad}"));
        }
        Ok(GdnFeatures {
            token_ids: token_ids.to_vec(),
            q: f.q,
            k: f.k,
            v: f.v,
            beta: f.beta,
            decay: f.decay,
        })
    }
}

/// Snapshot directory from `QWEN35_SNAPSHOT_DIR`, or `None` when unset.
pub fn snapshot_dir_from_env() -> Option<PathBuf> {
    std::env::var_os("QWEN35_SNAPSHOT_DIR").map(PathBuf::from)
}

/// First snapshot of `Qwen/Qwen3.5-0.8B-Base` in the standard HuggingFace hub cache
/// (`$HF_HUB_CACHE`, `$HF_HOME/hub`, or `$HOME/.cache/huggingface/hub`) holding both files.
pub fn discover_hf_cache_snapshot() -> Option<PathBuf> {
    let hub = std::env::var_os("HF_HUB_CACHE")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HF_HOME").map(|h| PathBuf::from(h).join("hub")))
        .or_else(|| {
            std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache/huggingface/hub"))
        })?;
    let snaps = hub
        .join("models--Qwen--Qwen3.5-0.8B-Base")
        .join("snapshots");
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(snaps)
        .ok()?
        .filter_map(|e| e.ok().map(|e| e.path()))
        .collect();
    dirs.sort();
    dirs.into_iter()
        .find(|d| d.join(QWEN35_SAFETENSORS).is_file() && d.join(QWEN35_TOKENIZER).is_file())
}

// ============================================================================
// 5. Public cross-polytope LSH: real key -> unit integer key +-e_i
// ============================================================================

pub struct CrossPolytopeLsh {
    signs: [[f32; GDN_DIM]; 3],
}

fn fwht128(a: &mut [f32; GDN_DIM]) {
    let mut h = 1;
    while h < GDN_DIM {
        for blk in (0..GDN_DIM).step_by(2 * h) {
            for i in blk..blk + h {
                let (x, y) = (a[i], a[i + h]);
                a[i] = x + y;
                a[i + h] = x - y;
            }
        }
        h *= 2;
    }
    let s = 1.0 / (GDN_DIM as f32).sqrt();
    for v in a.iter_mut() {
        *v *= s;
    }
}

impl CrossPolytopeLsh {
    pub fn new(seed: u64) -> Self {
        let mut rng = SplitMix64::new(seed);
        let signs = std::array::from_fn(|_| {
            std::array::from_fn(|_| if rng.next_u64() & 1 == 0 { 1.0 } else { -1.0 })
        });
        Self { signs }
    }

    /// `R x = H D_3 H D_2 H D_1 x` (orthogonal).
    pub fn rotate(&self, x: &[f32]) -> [f32; GDN_DIM] {
        let mut a: [f32; GDN_DIM] = std::array::from_fn(|i| x[i]);
        for d in &self.signs {
            for (v, s) in a.iter_mut().zip(d) {
                *v *= s;
            }
            fwht128(&mut a);
        }
        a
    }

    /// `(i, sign)` with `i = argmax |(R x)_i|` (lowest index on ties).
    pub fn hash(&self, x: &[f32]) -> (usize, i64) {
        let r = self.rotate(x);
        let mut best = 0;
        for i in 1..GDN_DIM {
            if r[i].abs() > r[best].abs() {
                best = i;
            }
        }
        (best, if r[best] < 0.0 { -1 } else { 1 })
    }

    pub fn unit_key(&self, x: &[f32]) -> [i64; GDN_DIM] {
        let (i, s) = self.hash(x);
        let mut k = [0i64; GDN_DIM];
        k[i] = s;
        k
    }
}

// ============================================================================
// 6. 3-custodian plastic memory: client encryption, custodian step, clear shadow
// ============================================================================

/// Fresh per-step, per-head correlations. Moved into [`DarkGdnHead::custodian_step`], so no
/// Beaver triple, rounding pad or lift pad can be used for a second step.
pub struct StepCorrelations {
    cr_p: [Dkop27Corr; GDN_DIM],
    cr_y: [Dkop27Corr; GDN_DIM],
    lift: [RieselLiftCorr; GDN_DIM],
    beaver: BeaverRank1Corr,
}

impl StepCorrelations {
    pub fn sample(rng: &mut TmRng) -> Box<Self> {
        Box::new(Self {
            cr_p: std::array::from_fn(|_| Dkop27Corr::sample(rng)),
            cr_y: std::array::from_fn(|_| Dkop27Corr::sample(rng)),
            lift: std::array::from_fn(|_| RieselLiftCorr::sample(rng)),
            beaver: BeaverRank1Corr::sample(rng),
        })
    }
}

/// Fresh rounding pads for a read-only readout `y = S^T q` (no state update).
pub struct ReadoutCorrelations {
    cr_y: [Dkop27Corr; GDN_DIM],
}

impl ReadoutCorrelations {
    pub fn sample(rng: &mut TmRng) -> Box<Self> {
        Box::new(Self {
            cr_y: std::array::from_fn(|_| Dkop27Corr::sample(rng)),
        })
    }
}

/// Public step schedule `(alpha, beta, k, q)` and the client's private value `v` for one head.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HeadStepInput {
    pub alpha: i64,
    pub beta: i64,
    pub k: [i64; GDN_DIM],
    pub v: [i64; GDN_DIM],
    pub q: [i64; GDN_DIM],
}

impl HeadStepInput {
    /// `S_t = S_{t-1}`, zero key/value/query.
    pub const IDLE: Self = Self {
        alpha: 1,
        beta: 0,
        k: [0; GDN_DIM],
        v: [0; GDN_DIM],
        q: [0; GDN_DIM],
    };
}

/// Client -> custodians message for one head-step.
pub struct ClientStepMsg {
    pub ct_k: TmSubringCt,
    pub ct_q: TmSubringCt,
    pub v_sh: [[u64; GDN_DIM]; 3],
}

pub fn signed_to_p61(x: i64) -> u64 {
    x.rem_euclid(P61 as i64) as u64
}

pub fn p61_to_signed(x: u64) -> i64 {
    if x > P61 / 2 {
        x as i64 - P61 as i64
    } else {
        x as i64
    }
}

pub fn open_p61(sh: &[[u64; GDN_DIM]; 3]) -> [u64; GDN_DIM] {
    std::array::from_fn(|j| add_p61(add_p61(sh[0][j], sh[1][j]), sh[2][j]))
}

pub fn open_signed(sh: &[[u64; GDN_DIM]; 3]) -> [i64; GDN_DIM] {
    open_p61(sh).map(p61_to_signed)
}

/// One head: the client's RLWE secret and the three custodians' share state.
pub struct DarkGdnHead {
    client_key: TmClientKey,
    pub custodians: TmHssHeadState,
}

impl DarkGdnHead {
    /// Enrolls `S_0 = 0`.
    pub fn enroll_zero(rng: &mut TmRng) -> Self {
        let (key, custodians) = TmHssHeadState::enroll(&vec![0i64; GDN_DIM * GDN_DIM], rng);
        Self {
            client_key: key,
            custodians,
        }
    }

    pub fn client_encrypt(&self, inp: &HeadStepInput, rng: &mut TmRng) -> Result<ClientStepMsg, TmRowCapExceeded> {
        let ct_k = self.client_key.encrypt(&inp.k, rng)?;
        let ct_q = self.client_key.encrypt(&inp.q, rng)?;
        let mut v_sh = [[0u64; GDN_DIM]; 3];
        for (j, &vj) in inp.v.iter().enumerate() {
            let v0 = rng.next_p61();
            let v1 = rng.next_p61();
            v_sh[0][j] = v0;
            v_sh[1][j] = v1;
            v_sh[2][j] = sub_p61(sub_p61(signed_to_p61(vj), v0), v1);
        }
        Ok(ClientStepMsg { ct_k, ct_q, v_sh })
    }

    pub fn client_encrypt_query(&self, q: &[i64; GDN_DIM], rng: &mut TmRng) -> Result<TmSubringCt, TmRowCapExceeded> {
        self.client_key.encrypt(q, rng)
    }

    /// One 3-custodian step; consumes its correlations.
    pub fn custodian_step(
        &mut self,
        inp: &HeadStepInput,
        msg: &ClientStepMsg,
        corr: Box<StepCorrelations>,
    ) -> Step3PartyOut {
        self.custodians.step_3custodian_full(
            inp.alpha,
            inp.beta,
            &inp.k,
            &msg.ct_k,
            &msg.v_sh,
            &msg.ct_q,
            &corr.cr_p,
            &corr.cr_y,
            &corr.lift,
            &corr.beaver,
        )
    }

    /// Read-only `[y]_{p61} = [S^T q]` (contraction + rounding, no update); consumes its pads.
    pub fn custodian_readout(
        &self,
        ct_q: &TmSubringCt,
        corr: Box<ReadoutCorrelations>,
    ) -> [[u64; GDN_DIM]; 3] {
        let mut w = [[Q27P61::ZERO; GDN_DIM]; 3];
        for (c, wc) in w.iter_mut().enumerate() {
            self.custodians.contract_custodian(c, ct_q, wc);
        }
        let mut y = [[0u64; GDN_DIM]; 3];
        for j in 0..GDN_DIM {
            let sh = dkop27_round_to_p61([w[0][j], w[1][j], w[2][j]], &corr.cr_y[j]);
            for c in 0..3 {
                y[c][j] = sh[c];
            }
        }
        y
    }

    /// Opens `S` (row-major, mod p61) from one share vector per custodian (`t_u` stores `S^T`).
    pub fn open_state_p61(shares: [&[Q27P61]; 3]) -> Vec<u64> {
        let mut s = vec![0u64; GDN_DIM * GDN_DIM];
        for i in 0..GDN_DIM {
            for j in 0..GDN_DIM {
                let idx = j * GDN_DIM + i;
                s[i * GDN_DIM + j] = add_p61(
                    add_p61(shares[0][idx].1, shares[1][idx].1),
                    shares[2][idx].1,
                );
            }
        }
        s
    }

    pub fn open_own_state_p61(&self) -> Vec<u64> {
        let t = &self.custodians.t_u;
        Self::open_state_p61([&t[0], &t[1], &t[2]])
    }
}

/// Plaintext integer reference of the same recurrence (`S` row-major `S[i][j]`).
#[derive(Clone)]
pub struct ClearGdnHead {
    pub s: Vec<i64>,
}

impl Default for ClearGdnHead {
    fn default() -> Self {
        Self {
            s: vec![0; GDN_DIM * GDN_DIM],
        }
    }
}

pub type ClearStepOut = ([i64; GDN_DIM], [i64; GDN_DIM], [i64; GDN_DIM]);

impl ClearGdnHead {
    pub fn readout(&self, q: &[i64; GDN_DIM]) -> [i64; GDN_DIM] {
        let mut y = [0i64; GDN_DIM];
        for (i, &qi) in q.iter().enumerate() {
            if qi != 0 {
                for (yj, &s) in y.iter_mut().zip(&self.s[i * GDN_DIM..(i + 1) * GDN_DIM]) {
                    *yj += s * qi;
                }
            }
        }
        y
    }

    pub fn step(&mut self, inp: &HeadStepInput) -> ClearStepOut {
        let p = self.readout(&inp.k);
        let u: [i64; GDN_DIM] = std::array::from_fn(|j| inp.v[j] - p[j]);
        for i in 0..GDN_DIM {
            let bk = inp.beta * inp.k[i];
            for (s, &uj) in self.s[i * GDN_DIM..(i + 1) * GDN_DIM].iter_mut().zip(&u) {
                *s = inp.alpha * *s + bk * uj;
            }
        }
        (p, u, self.readout(&inp.q))
    }

    pub fn max_abs(&self) -> i64 {
        self.s.iter().map(|x| x.abs()).max().unwrap_or(0)
    }

    pub fn to_p61(&self) -> Vec<u64> {
        self.s.iter().map(|&x| signed_to_p61(x)).collect()
    }
}

/// `128 * max|S| < 2^25`: the `C_127^(7)` contraction noise stays inside the rounding window.
pub fn within_noise_budget(max_abs_s: i64) -> bool {
    (GDN_DIM as i64) * max_abs_s < QUARTER27 as i64
}

// ============================================================================
// 7. Reverse-time adjoint epoch proof over the executed trajectory
// ============================================================================

/// One head's executed epoch: public schedule, client values and the custodians' output shares.
#[derive(Clone)]
pub struct HeadTrajectory {
    pub s_init: Vec<u64>,
    pub inputs: Vec<HeadStepInput>,
    pub outs: Vec<Step3PartyOut>,
    pub s_final: Vec<u64>,
}

/// Reconstructs the `HeadEpochTrace` (`p_t`, `u_t`, `y_t` opened from the 3 custodian shares).
pub fn trajectory_to_trace(tr: &HeadTrajectory) -> HeadEpochTrace {
    assert_eq!(tr.inputs.len(), GDN_EPOCH_STEPS);
    assert_eq!(tr.outs.len(), GDN_EPOCH_STEPS);
    let n = GDN_EPOCH_STEPS * GDN_DIM;
    let mut t = HeadEpochTrace {
        s_init: tr.s_init.clone(),
        s_final: tr.s_final.clone(),
        alphas: [0; GDN_EPOCH_STEPS],
        betas: [0; GDN_EPOCH_STEPS],
        k_vecs: vec![0; n],
        v_vecs: vec![0; n],
        p_vecs: vec![0; n],
        u_vecs: vec![0; n],
        q_vecs: vec![0; n],
        y_vecs: vec![0; n],
    };
    for (s, (inp, (p_sh, u_sh, y_sh))) in tr.inputs.iter().zip(&tr.outs).enumerate() {
        t.alphas[s] = signed_to_p61(inp.alpha);
        t.betas[s] = signed_to_p61(inp.beta);
        let r = s * GDN_DIM..(s + 1) * GDN_DIM;
        for (dst, &x) in t.k_vecs[r.clone()].iter_mut().zip(&inp.k) {
            *dst = signed_to_p61(x);
        }
        for (dst, &x) in t.v_vecs[r.clone()].iter_mut().zip(&inp.v) {
            *dst = signed_to_p61(x);
        }
        for (dst, &x) in t.q_vecs[r.clone()].iter_mut().zip(&inp.q) {
            *dst = signed_to_p61(x);
        }
        t.p_vecs[r.clone()].copy_from_slice(&open_p61(p_sh));
        t.u_vecs[r.clone()].copy_from_slice(&open_p61(u_sh));
        t.y_vecs[r].copy_from_slice(&open_p61(y_sh));
    }
    t
}

/// Public-coin verifier challenges for one epoch over `heads` heads.
pub struct AdjointCoins {
    pub v_r: [B61Ext5; GDN_DIM],
    pub w: [B61Ext5; GDN_DIM],
    pub gammas: [B61Ext5; GDN_EPOCH_STEPS],
    pub mus: [B61Ext5; GDN_EPOCH_STEPS],
    pub sumcheck: Vec<B61Ext5>,
}

fn rand_ext5(rng: &mut SplitMix64) -> B61Ext5 {
    B61Ext5(std::array::from_fn(|_| rng.next_p61()))
}

impl AdjointCoins {
    pub fn sample(rng: &mut SplitMix64, heads: usize) -> Self {
        let len = heads * GDN_EPOCH_STEPS;
        assert!(len.is_power_of_two(), "heads * T must be a power of two");
        Self {
            v_r: std::array::from_fn(|_| rand_ext5(rng)),
            w: std::array::from_fn(|_| rand_ext5(rng)),
            gammas: std::array::from_fn(|_| rand_ext5(rng)),
            mus: std::array::from_fn(|_| rand_ext5(rng)),
            sumcheck: (0..len.trailing_zeros()).map(|_| rand_ext5(rng)).collect(),
        }
    }
}

pub struct EpochAdjointProof {
    pub sumcheck: SumcheckProofExt5,
}

impl EpochAdjointProof {
    /// Serialized size: claimed sum + 3 evaluations per round + final `(f, g)`, 40 bytes each.
    pub fn byte_len(&self) -> usize {
        (1 + 3 * self.sumcheck.round_evals.len() + 2) * 5 * 8
    }
}

/// Rank-1 factor tables `(f, g)` and the claimed `sum f * g`.
type AdjointFactors = (Vec<B61Ext5>, Vec<B61Ext5>, B61Ext5);

/// Per-head adjoint scans (parallel), concatenated factor tables and their summed claim.
fn adjoint_factors(traces: &[HeadEpochTrace], c: &AdjointCoins) -> Option<AdjointFactors> {
    let per_head: Vec<Option<AdjointFactors>> = thread::scope(|s| {
        let hs: Vec<_> = traces
            .iter()
            .map(|t| {
                s.spawn(move || {
                    verify_head_epoch_reverse_adjoint(t, &c.v_r, &c.w, &c.gammas, &c.mus)
                })
            })
            .collect();
        hs.into_iter()
            .map(|h| h.join().expect("adjoint thread panicked"))
            .collect()
    });
    let mut f = Vec::with_capacity(traces.len() * GDN_EPOCH_STEPS);
    let mut g = Vec::with_capacity(traces.len() * GDN_EPOCH_STEPS);
    let mut sum = B61Ext5::ZERO;
    for r in per_head {
        let (ff, gg, s) = r?;
        f.extend(ff);
        g.extend(gg);
        sum = sum.add(s);
    }
    Some((f, g, sum))
}

/// Prover: adjoint scans over the opened trajectory, then the `B61Ext5` sumcheck over
/// `sum_{h,t} f_{h,t} g_{h,t}`. Returns `None` if any head's trajectory is inconsistent.
pub fn prove_epoch_adjoint(
    traces: &[HeadEpochTrace],
    coins: &AdjointCoins,
) -> Option<EpochAdjointProof> {
    let (f, g, _) = adjoint_factors(traces, coins)?;
    Some(EpochAdjointProof {
        sumcheck: prove_sumcheck_ext5(&f, &g, &coins.sumcheck),
    })
}

/// Verifier: re-runs the per-head forward-terminal and reverse-time adjoint checks, then checks
/// the sumcheck against the claimed total and the factor tables' multilinear evaluations.
pub fn verify_epoch_adjoint(
    traces: &[HeadEpochTrace],
    coins: &AdjointCoins,
    proof: &EpochAdjointProof,
) -> bool {
    let Some((f, g, expected)) = adjoint_factors(traces, coins) else {
        return false;
    };
    let oracle = (
        eval_mle_ext5(&f, &coins.sumcheck),
        eval_mle_ext5(&g, &coins.sumcheck),
    );
    verify_sumcheck_ext5(&proof.sumcheck, expected, &coins.sumcheck, Some(oracle))
}

// ============================================================================
// 8. Continual-memory experiment: episodes A/B/C, recall, unlearning, epoch proof
// ============================================================================

pub const EPISODES: [(&str, &str); 3] = [
    ("A", "Project Aurora vault code is 7391"),
    ("B", "Temporary override token is 4826"),
    ("C", "Primary relay port is 9042"),
];
/// Recall probes per episode: the transitions into its 4 answer digits.
pub const ANSWER_PROBES: usize = 4;
/// Value quantization `v_int = round(v * 2^V_SHIFT)`.
pub const V_SHIFT: u32 = 12;
pub const LSH_SEED: u64 = 0x5157_3335_4c53_4831;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StepKind {
    Write {
        episode: usize,
        write: usize,
    },
    Probe {
        phase: ProbePhase,
        episode: usize,
        write: usize,
    },
    Unlearn {
        write: usize,
    },
    Idle,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ProbePhase {
    PostAdapt,
    PostUnlearn,
}

/// One association `key(token t) -> value(token t+1)` of an episode.
#[derive(Clone, Copy, Debug)]
pub struct WriteSpec {
    pub episode: usize,
    pub t: usize,
}

/// A write that took over a row last written by a different episode.
#[derive(Clone, Copy, Debug)]
pub struct CrossOverwrite {
    pub head: usize,
    pub prev: WriteSpec,
    pub new: WriteSpec,
    pub key_cos: f32,
}

#[derive(Clone, Copy, Debug, Default)]
pub struct PhaseMs {
    pub dealer: f64,
    pub client: f64,
    pub custodians: f64,
}

#[derive(Clone, Debug, Default)]
pub struct RecallStats {
    /// Mean over probes and heads of `cos(y_h, v_h)`.
    pub head_cos: f64,
    /// `cos` of the concatenation over all probes and heads.
    pub concat_cos: f64,
    /// Probes whose 16-head readout is closest (cosine) to its own target among all writes.
    pub top1: usize,
    pub probes: usize,
    /// `||y|| / ||v||` over the concatenation.
    pub residual: f64,
}

#[derive(Clone, Debug)]
pub struct EpisodeTokens {
    pub name: &'static str,
    pub text: &'static str,
    pub ids: Vec<u32>,
    pub pieces: Vec<String>,
    pub tokenize_ms: f64,
    pub extract_ms: f64,
}

/// How a real key (or query) becomes a unit integer key `+-e_row`.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Addressing {
    /// Stateless cross-polytope LSH of the real vector (rows may collide).
    Lsh,
    /// Public per-head key directory. A write whose real key has cosine `>= tau` with a stored key
    /// reuses that row (a delta update of the same cue), otherwise it takes the lowest free row.
    /// A cue reads the row of its best-matching stored key when that cosine is `>= tau`, and reads
    /// nothing otherwise; a stream query `q_t` reads its best-matching stored key (hard attention).
    Directory { tau: f32 },
}

fn cos_f32(a: &[f32], b: &[f32]) -> f32 {
    let ab = dot_f32(a, b);
    let n = (dot_f32(a, a) * dot_f32(b, b)).sqrt();
    if n == 0.0 {
        0.0
    } else {
        ab / n
    }
}

pub fn unit_key(row: usize, sign: i64) -> [i64; GDN_DIM] {
    let mut k = [0i64; GDN_DIM];
    k[row] = sign;
    k
}

struct AddressBook<'a> {
    mode: Addressing,
    lsh: &'a CrossPolytopeLsh,
    keys: Vec<Vec<Option<Vec<f32>>>>, // [head][row], directory mode only
}

impl<'a> AddressBook<'a> {
    fn new(mode: Addressing, lsh: &'a CrossPolytopeLsh, heads: usize) -> Self {
        Self {
            mode,
            lsh,
            keys: vec![vec![None; GDN_DIM]; heads],
        }
    }

    fn best(&self, h: usize, x: &[f32]) -> Option<(usize, f32)> {
        self.keys[h]
            .iter()
            .enumerate()
            .filter_map(|(r, k)| k.as_ref().map(|k| (r, cos_f32(x, k))))
            .max_by(|a, b| a.1.total_cmp(&b.1))
    }

    fn write(&mut self, h: usize, k: &[f32]) -> Result<(usize, i64), String> {
        match self.mode {
            Addressing::Lsh => Ok(self.lsh.hash(k)),
            Addressing::Directory { tau } => {
                if let Some((r, c)) = self.best(h, k) {
                    if c >= tau {
                        return Ok((r, 1));
                    }
                }
                let r = self.keys[h]
                    .iter()
                    .position(Option::is_none)
                    .ok_or_else(|| format!("head {h}: all {GDN_DIM} rows in use"))?;
                self.keys[h][r] = Some(k.to_vec());
                Ok((r, 1))
            }
        }
    }

    fn read(&self, h: usize, x: &[f32], thresholded: bool) -> Option<(usize, i64)> {
        match self.mode {
            Addressing::Lsh => Some(self.lsh.hash(x)),
            Addressing::Directory { tau } => {
                let (r, c) = self.best(h, x)?;
                (!thresholded || c >= tau).then_some((r, 1))
            }
        }
    }

    fn free(&mut self, h: usize, row: usize) {
        if let Some(slot) = self.keys[h].get_mut(row) {
            *slot = None;
        }
    }
}

pub struct ExperimentConfig {
    pub addressing: Addressing,
    pub heads: usize,
    /// Public seed (printed): the verifier's coins.
    pub seed: u64,
    /// Master seed of every key, share, correlation and encryption: secret, never printed.
    pub secret_seed: [u8; 32],
    pub forget: usize,
}

pub struct ExperimentReport {
    pub feature_layer: usize,
    pub addressing: Addressing,
    pub max_cross_key_cos: f32,
    pub probe_misses: usize,
    pub heads: usize,
    pub seed: u64,
    pub episodes: Vec<EpisodeTokens>,
    pub mean_real_beta: f64,
    pub mean_real_decay: f64,
    pub max_abs_v: f64,
    pub max_abs_s: i64,
    pub writes: usize,
    pub enroll_ms: f64,
    pub baseline_ms: PhaseMs,
    pub step_kinds: Vec<StepKind>,
    pub step_ms: Vec<PhaseMs>,
    pub bit_exact_steps: usize,
    pub baseline: Vec<RecallStats>,
    pub post_adapt: Vec<RecallStats>,
    pub post_unlearn: Vec<RecallStats>,
    pub preservation: Vec<f64>,
    pub forget_target_projection: f64,
    pub overwrites: usize,
    pub cross_episode_overwrites: Vec<CrossOverwrite>,
    pub forget_rows_zeroed: usize,
    pub unlearned_rows_vs_counterfactual: (usize, usize, usize),
    pub prove_ms: f64,
    pub verify_ms: f64,
    pub proof_bytes: usize,
    pub sumcheck_rounds: usize,
    pub honest_accepted: bool,
    pub tooth_y_share_rejected: bool,
    pub tooth_state_share_rejected: bool,
    pub tooth_sumcheck_rejected: bool,
}

fn ms_since(t0: Instant) -> f64 {
    t0.elapsed().as_secs_f64() * 1e3
}

/// Secret randomness of one (purpose, head, step): keys, custodian shares, dealer correlations, encryptions.
fn secret_rng(master: &[u8; 32], tag: u8, head: usize, step: usize) -> TmRng {
    TmRng::child(master, tag, head, u32::try_from(step).expect("step index fits u32"))
}

/// Public randomness from the run's printed seed: the verifier's coins only.
fn child_rng(seed: u64, tag: u64, head: usize, step: usize) -> SplitMix64 {
    let mut r = SplitMix64::new(seed ^ tag.rotate_left(48) ^ ((head as u64) << 32) ^ step as u64);
    SplitMix64::new(r.next_u64())
}

fn par_heads<T: Send, F: Fn(usize) -> T + Sync>(n: usize, f: F) -> Vec<T> {
    thread::scope(|s| {
        let f = &f;
        let hs: Vec<_> = (0..n).map(|h| s.spawn(move || f(h))).collect();
        hs.into_iter()
            .map(|h| h.join().expect("head thread panicked"))
            .collect()
    })
}

fn cos(a: &[f64], b: &[f64]) -> f64 {
    let ab: f64 = a.iter().zip(b).map(|(x, y)| x * y).sum();
    let aa: f64 = a.iter().map(|x| x * x).sum();
    let bb: f64 = b.iter().map(|x| x * x).sum();
    if aa == 0.0 || bb == 0.0 {
        0.0
    } else {
        ab / (aa.sqrt() * bb.sqrt())
    }
}

fn norm(a: &[f64]) -> f64 {
    a.iter().map(|x| x * x).sum::<f64>().sqrt()
}

/// Recall statistics for one episode's probes. `y[p][h]` are integer readouts, `targets[w][h]`
/// the float values of every write, `probe_writes[p]` the write each probe asks for.
fn recall_stats(
    y: &[Vec<[i64; GDN_DIM]>],
    probe_writes: &[usize],
    targets: &[Vec<Vec<f64>>],
) -> RecallStats {
    let scale = (1u64 << V_SHIFT) as f64;
    let mut head_cos = 0.0;
    let mut all_y = Vec::new();
    let mut all_v = Vec::new();
    let mut top1 = 0;
    for (yp, &w) in y.iter().zip(probe_writes) {
        let mut cat_y = Vec::new();
        for (h, yh) in yp.iter().enumerate() {
            let yf: Vec<f64> = yh.iter().map(|&x| x as f64 / scale).collect();
            head_cos += cos(&yf, &targets[w][h]);
            cat_y.extend(yf);
        }
        let flat = |w: usize| targets[w].iter().flatten().copied().collect::<Vec<f64>>();
        let scores: Vec<f64> = (0..targets.len()).map(|c| cos(&cat_y, &flat(c))).collect();
        let best = (0..scores.len())
            .max_by(|&a, &b| scores[a].total_cmp(&scores[b]))
            .unwrap();
        if scores[best] > 0.0 && best == w {
            top1 += 1;
        }
        all_v.extend(flat(w));
        all_y.extend(cat_y);
    }
    let heads = y.first().map_or(1, |p| p.len());
    RecallStats {
        head_cos: head_cos / (y.len() * heads) as f64,
        concat_cos: cos(&all_y, &all_v),
        top1,
        probes: y.len(),
        residual: norm(&all_y) / norm(&all_v),
    }
}

/// Runs the full experiment: tokenize + extract (frozen) -> write episodes A, B, C into the
/// 3-custodian memory -> probe -> unlearn `cfg.forget` -> probe -> prove/verify the epoch.
pub fn run_continual_experiment(
    ck: &Qwen35Checkpoint,
    cfg: &ExperimentConfig,
) -> Result<ExperimentReport, String> {
    let heads = cfg.heads;
    assert!((1..=GDN_HEADS).contains(&heads));
    let seed = cfg.seed;

    // (a) Frozen Qwen3.5: tokenize + feature-layer GDN mixer inputs, one independent pass per episode.
    let mut episodes = Vec::new();
    let mut feats = Vec::new();
    for &(name, text) in &EPISODES {
        let t0 = Instant::now();
        let ids = ck.tokenizer.encode(text)?;
        let tokenize_ms = ms_since(t0);
        let t0 = Instant::now();
        let f = ck.extract_features(&ids)?;
        let extract_ms = ms_since(t0);
        if f.len() < ANSWER_PROBES + 1 {
            return Err(format!("episode {name} too short"));
        }
        let pieces = ids.iter().map(|&i| ck.tokenizer.token_text(i)).collect();
        episodes.push(EpisodeTokens {
            name,
            text,
            ids,
            pieces,
            tokenize_ms,
            extract_ms,
        });
        feats.push(f);
    }
    let n_tok: usize = feats.iter().map(GdnFeatures::len).sum();
    let mean_real_beta = feats
        .iter()
        .flat_map(|f| f.beta.iter())
        .map(|&x| x as f64)
        .sum::<f64>()
        / (n_tok * GDN_HEADS) as f64;
    let mean_real_decay = feats
        .iter()
        .flat_map(|f| f.decay.iter())
        .map(|&x| x as f64)
        .sum::<f64>()
        / (n_tok * GDN_HEADS) as f64;

    // Associations and their quantized client inputs.
    let lsh = CrossPolytopeLsh::new(LSH_SEED);
    let writes: Vec<WriteSpec> = feats
        .iter()
        .enumerate()
        .flat_map(|(e, f)| (0..f.len() - 1).map(move |t| WriteSpec { episode: e, t }))
        .collect();
    let probe_writes: Vec<Vec<usize>> = (0..EPISODES.len())
        .map(|e| {
            let ws: Vec<usize> = (0..writes.len())
                .filter(|&w| writes[w].episode == e)
                .collect();
            ws[ws.len() - ANSWER_PROBES..].to_vec()
        })
        .collect();
    let vscale = (1u64 << V_SHIFT) as f32;
    let mut max_abs_v = 0.0f64;
    let real_k = |w: usize, h: usize| feats[writes[w].episode].k_head(writes[w].t, h);
    let real_q = |w: usize, h: usize| feats[writes[w].episode].q_head(writes[w].t, h);
    let mut value_of = vec![vec![[0i64; GDN_DIM]; heads]; writes.len()];
    let mut targets = vec![vec![Vec::new(); heads]; writes.len()];
    for (w, ws) in writes.iter().enumerate() {
        for h in 0..heads {
            let v = feats[ws.episode].v_head(ws.t + 1, h);
            max_abs_v = v.iter().fold(max_abs_v, |m, &x| m.max(x.abs() as f64));
            value_of[w][h] = std::array::from_fn(|j| (v[j] * vscale).round() as i64);
            targets[w][h] = v.iter().map(|&x| x as f64).collect();
        }
    }
    let mut max_cross_key_cos = f32::NEG_INFINITY;
    for h in 0..heads {
        for a in 0..writes.len() {
            for b in a + 1..writes.len() {
                max_cross_key_cos = max_cross_key_cos.max(cos_f32(real_k(a, h), real_k(b, h)));
            }
        }
    }

    // Step schedule (public): writes, post-adapt probes, unlearning, post-unlearn probes, idle pad.
    let mut book = AddressBook::new(cfg.addressing, &lsh, heads);
    let mut kinds = Vec::new();
    let mut inputs: Vec<Vec<HeadStepInput>> = Vec::new();
    let mut owner: Vec<[Option<usize>; GDN_DIM]> = vec![[None; GDN_DIM]; heads];
    let mut write_rows = vec![vec![(0usize, 0i64); heads]; writes.len()];
    let mut overwrites = 0;
    let mut cross_episode_overwrites = Vec::new();
    for (w, ws) in writes.iter().enumerate() {
        let mut row = Vec::with_capacity(heads);
        for (h, own) in owner.iter_mut().enumerate() {
            let (i, sign) = book.write(h, real_k(w, h))?;
            write_rows[w][h] = (i, sign);
            if let Some(prev) = own[i] {
                overwrites += 1;
                if writes[prev].episode != ws.episode {
                    cross_episode_overwrites.push(CrossOverwrite {
                        head: h,
                        prev: writes[prev],
                        new: *ws,
                        key_cos: cos_f32(real_k(prev, h), real_k(w, h)),
                    });
                }
            }
            own[i] = Some(w);
            let q = book
                .read(h, real_q(w, h), false)
                .map_or([0; GDN_DIM], |(r, sg)| unit_key(r, sg));
            row.push(HeadStepInput {
                alpha: 1,
                beta: 1,
                k: unit_key(i, sign),
                v: value_of[w][h],
                q,
            });
        }
        kinds.push(StepKind::Write {
            episode: ws.episode,
            write: w,
        });
        inputs.push(row);
    }
    // Probe addresses are resolved once, after adaptation, from each cue's real key; the same
    // addresses are read at baseline and after unlearning, so those readouts measure what the
    // secret memory holds at the rows that answered each cue.
    let mut probe_misses = 0;
    let probe_keys: Vec<Vec<Vec<[i64; GDN_DIM]>>> = probe_writes
        .iter()
        .map(|pw| {
            pw.iter()
                .map(|&w| {
                    (0..heads)
                        .map(|h| match book.read(h, real_k(w, h), true) {
                            Some((r, sg)) => unit_key(r, sg),
                            None => {
                                probe_misses += 1;
                                [0; GDN_DIM]
                            }
                        })
                        .collect()
                })
                .collect()
        })
        .collect();
    let probe_round =
        |phase: ProbePhase, kinds: &mut Vec<StepKind>, inputs: &mut Vec<Vec<HeadStepInput>>| {
            for (e, pw) in probe_writes.iter().enumerate() {
                for (p, &w) in pw.iter().enumerate() {
                    let row = probe_keys[e][p]
                        .iter()
                        .map(|&k| HeadStepInput {
                            alpha: 1,
                            beta: 0,
                            k,
                            v: [0; GDN_DIM],
                            q: k,
                        })
                        .collect();
                    kinds.push(StepKind::Probe {
                        phase,
                        episode: e,
                        write: w,
                    });
                    inputs.push(row);
                }
            }
        };
    probe_round(ProbePhase::PostAdapt, &mut kinds, &mut inputs);
    // Unlearning: for each write of the forgotten episode, a delta write of v = 0 at its row, on
    // every head where that row is still owned by the forgotten episode.
    let pre_unlearn_owner = owner.clone();
    let mut forget_rows_zeroed = 0;
    for w in (0..writes.len()).filter(|&w| writes[w].episode == cfg.forget) {
        let mut row = Vec::with_capacity(heads);
        for (h, own) in owner.iter_mut().enumerate() {
            let (i, sign) = write_rows[w][h];
            let owned = own[i].is_some_and(|o| writes[o].episode == cfg.forget);
            if owned {
                own[i] = None;
                book.free(h, i);
                forget_rows_zeroed += 1;
            }
            let k = unit_key(i, sign);
            row.push(HeadStepInput {
                alpha: 1,
                beta: i64::from(owned),
                k,
                v: [0; GDN_DIM],
                q: k,
            });
        }
        kinds.push(StepKind::Unlearn { write: w });
        inputs.push(row);
    }
    probe_round(ProbePhase::PostUnlearn, &mut kinds, &mut inputs);
    if kinds.len() > GDN_EPOCH_STEPS {
        return Err(format!(
            "schedule has {} steps > epoch length {GDN_EPOCH_STEPS}",
            kinds.len()
        ));
    }
    while kinds.len() < GDN_EPOCH_STEPS {
        kinds.push(StepKind::Idle);
        inputs.push(vec![HeadStepInput::IDLE; heads]);
    }

    // Enrollment of S_0 = 0 (client key + custodian shares) per head.
    let t0 = Instant::now();
    let mut mem: Vec<DarkGdnHead> = par_heads(heads, |h| {
        DarkGdnHead::enroll_zero(&mut secret_rng(&cfg.secret_seed, 1, h, 0))
    });
    let enroll_ms = ms_since(t0);
    let mut clear = vec![ClearGdnHead::default(); heads];
    let s_init: Vec<Vec<u64>> = mem.iter().map(DarkGdnHead::open_own_state_p61).collect();

    // (d) baseline: read-only probes against S_0 = 0.
    let mut baseline_ms = PhaseMs::default();
    let mut baseline_y = Vec::new();
    for (e, pw) in probe_writes.iter().enumerate() {
        let mut ys = Vec::new();
        for (p, &w) in pw.iter().enumerate() {
            let t0 = Instant::now();
            let corr = par_heads(heads, |h| {
                ReadoutCorrelations::sample(&mut secret_rng(&cfg.secret_seed, 2, h, w))
            });
            baseline_ms.dealer += ms_since(t0);
            let t0 = Instant::now();
            let qk = &probe_keys[e][p];
            let cts = par_heads(heads, |h| {
                mem[h].client_encrypt_query(&qk[h], &mut secret_rng(&cfg.secret_seed, 3, h, w))
            })
            .into_iter()
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| format!("client query refused: {e:?}"))?;
            baseline_ms.client += ms_since(t0);
            let t0 = Instant::now();
            let y_sh: Vec<[[u64; GDN_DIM]; 3]> = thread::scope(|sc| {
                let hs: Vec<_> = mem
                    .iter()
                    .zip(corr)
                    .zip(&cts)
                    .map(|((head, c), ct)| sc.spawn(move || head.custodian_readout(ct, c)))
                    .collect();
                hs.into_iter()
                    .map(|h| h.join().expect("custodian thread panicked"))
                    .collect()
            });
            baseline_ms.custodians += ms_since(t0);
            let y: Vec<[i64; GDN_DIM]> = y_sh.iter().map(open_signed).collect();
            for (h, yh) in y.iter().enumerate() {
                if *yh != clear[h].readout(&qk[h]) {
                    return Err(format!("baseline readout mismatch: episode {e}, head {h}"));
                }
            }
            ys.push(y);
        }
        baseline_y.push(ys);
    }

    // (b) + (c): the 64-step epoch through client encryption and the 3 custodians.
    let mut step_ms = Vec::with_capacity(GDN_EPOCH_STEPS);
    let mut outs: Vec<Vec<Step3PartyOut>> = vec![Vec::with_capacity(GDN_EPOCH_STEPS); heads];
    let mut opened_y: Vec<Vec<[i64; GDN_DIM]>> = Vec::with_capacity(GDN_EPOCH_STEPS);
    let mut max_abs_s = 0i64;
    for (s, row) in inputs.iter().enumerate() {
        let mut ms = PhaseMs::default();
        let t0 = Instant::now();
        let corr = par_heads(heads, |h| {
            StepCorrelations::sample(&mut secret_rng(&cfg.secret_seed, 4, h, s))
        });
        ms.dealer = ms_since(t0);
        let t0 = Instant::now();
        let msgs = par_heads(heads, |h| {
            mem[h].client_encrypt(&row[h], &mut secret_rng(&cfg.secret_seed, 5, h, s))
        })
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .map_err(|e| format!("client step refused: {e:?}"))?;
        ms.client = ms_since(t0);
        let t0 = Instant::now();
        let step_out: Vec<Step3PartyOut> = thread::scope(|sc| {
            let hs: Vec<_> = mem
                .iter_mut()
                .zip(corr)
                .zip(&msgs)
                .zip(row)
                .map(|(((head, c), m), inp)| sc.spawn(move || head.custodian_step(inp, m, c)))
                .collect();
            hs.into_iter()
                .map(|h| h.join().expect("custodian thread panicked"))
                .collect()
        });
        ms.custodians = ms_since(t0);
        step_ms.push(ms);

        let mut ys = Vec::with_capacity(heads);
        for (h, out) in step_out.into_iter().enumerate() {
            let (p, u, y) = clear[h].step(&row[h]);
            max_abs_s = max_abs_s.max(clear[h].max_abs());
            if !within_noise_budget(clear[h].max_abs()) {
                return Err(format!("state left the noise budget at step {s}, head {h}"));
            }
            if open_signed(&out.0) != p || open_signed(&out.1) != u || open_signed(&out.2) != y {
                return Err(format!(
                    "TM-HSS output differs from the clear recurrence at step {s}, head {h}"
                ));
            }
            ys.push(y);
            outs[h].push(out);
        }
        opened_y.push(ys);
    }
    for (h, head) in mem.iter().enumerate() {
        if head.open_own_state_p61() != clear[h].to_p61() {
            return Err(format!(
                "final custodian state differs from the clear state, head {h}"
            ));
        }
    }

    // (d) + (e): recall from the opened probe readouts.
    let gather = |phase: ProbePhase, e: usize| -> Vec<Vec<[i64; GDN_DIM]>> {
        kinds
            .iter()
            .zip(&opened_y)
            .filter(|(k, _)| matches!(k, StepKind::Probe { phase: p, episode, .. } if *p == phase && *episode == e))
            .map(|(_, y)| y.clone())
            .collect()
    };
    let n_ep = EPISODES.len();
    let baseline: Vec<RecallStats> = (0..n_ep)
        .map(|e| recall_stats(&baseline_y[e], &probe_writes[e], &targets))
        .collect();
    let post_adapt: Vec<RecallStats> = (0..n_ep)
        .map(|e| {
            recall_stats(
                &gather(ProbePhase::PostAdapt, e),
                &probe_writes[e],
                &targets,
            )
        })
        .collect();
    let post_unlearn: Vec<RecallStats> = (0..n_ep)
        .map(|e| {
            recall_stats(
                &gather(ProbePhase::PostUnlearn, e),
                &probe_writes[e],
                &targets,
            )
        })
        .collect();
    let flat_y = |ys: Vec<Vec<[i64; GDN_DIM]>>| -> Vec<f64> {
        ys.iter().flatten().flatten().map(|&x| x as f64).collect()
    };
    let preservation: Vec<f64> = (0..n_ep)
        .map(|e| {
            cos(
                &flat_y(gather(ProbePhase::PostUnlearn, e)),
                &flat_y(gather(ProbePhase::PostAdapt, e)),
            )
        })
        .collect();
    let forget_target_projection = {
        let y = flat_y(gather(ProbePhase::PostUnlearn, cfg.forget));
        let scale = (1u64 << V_SHIFT) as f64;
        let v: Vec<f64> = probe_writes[cfg.forget]
            .iter()
            .flat_map(|&w| targets[w].iter().flatten().copied())
            .collect();
        let dot: f64 = y.iter().zip(&v).map(|(a, b)| a / scale * b).sum();
        dot.abs() / v.iter().map(|x| x * x).sum::<f64>()
    };

    // Counterfactual: the clear recurrence trained on every episode except the forgotten one.
    let mut cf = vec![ClearGdnHead::default(); heads];
    for (w, ws) in writes.iter().enumerate() {
        if ws.episode != cfg.forget {
            for (h, c) in cf.iter_mut().enumerate() {
                c.step(&inputs[w][h]);
            }
        }
    }
    let (mut rows_equal, mut rows_diff, mut rows_diff_explained) = (0, 0, 0);
    for ((got, want), owners) in clear.iter().zip(&cf).zip(&pre_unlearn_owner) {
        for (i, owner) in owners.iter().enumerate() {
            let r = i * GDN_DIM..(i + 1) * GDN_DIM;
            if got.s[r.clone()] == want.s[r] {
                rows_equal += 1;
            } else {
                rows_diff += 1;
                // Explained: the forgotten episode had overwritten this row from another episode.
                if owner.is_some_and(|o| writes[o].episode == cfg.forget) {
                    rows_diff_explained += 1;
                }
            }
        }
    }

    // (f) reverse-time adjoint epoch proof over the executed 64-step trajectory.
    let trajectories: Vec<HeadTrajectory> = (0..heads)
        .map(|h| HeadTrajectory {
            s_init: s_init[h].clone(),
            inputs: inputs.iter().map(|r| r[h]).collect(),
            outs: std::mem::take(&mut outs[h]),
            s_final: mem[h].open_own_state_p61(),
        })
        .collect();
    let traces: Vec<HeadEpochTrace> = trajectories.iter().map(trajectory_to_trace).collect();
    let coins = AdjointCoins::sample(&mut child_rng(seed, 6, 0, 0), heads);
    let t0 = Instant::now();
    let proof =
        prove_epoch_adjoint(&traces, &coins).ok_or("prover rejected the honest trajectory")?;
    let prove_ms = ms_since(t0);
    let t0 = Instant::now();
    let honest_accepted = verify_epoch_adjoint(&traces, &coins, &proof);
    let verify_ms = ms_since(t0);

    // #tooth 1: custodian 1 adds 1 to its share of y_t at the first post-adapt probe (head 0).
    let probe_step = kinds
        .iter()
        .position(|k| matches!(k, StepKind::Probe { .. }))
        .unwrap();
    let tooth_y_share_rejected = {
        let mut bad = trajectories[0].clone();
        bad.outs[probe_step].2[1][5] = add_p61(bad.outs[probe_step].2[1][5], 1);
        let mut tr = traces.clone();
        tr[0] = trajectory_to_trace(&bad);
        !verify_epoch_adjoint(&tr, &coins, &proof)
    };
    // #tooth 2: custodian 2 perturbs one entry of its share of the final state S_T^T.
    let tooth_state_share_rejected = {
        let t = &mem[heads - 1].custodians.t_u;
        let mut c2 = t[2].clone();
        c2[3 * GDN_DIM + 7] = c2[3 * GDN_DIM + 7].add(Q27P61(1, 1));
        let mut tr = traces.clone();
        tr[heads - 1].s_final = DarkGdnHead::open_state_p61([&t[0], &t[1], &c2]);
        !verify_epoch_adjoint(&tr, &coins, &proof)
    };
    // #tooth 3: one sumcheck round evaluation is shifted.
    let tooth_sumcheck_rejected = {
        let mut bad = EpochAdjointProof {
            sumcheck: proof.sumcheck.clone(),
        };
        let r = bad.sumcheck.round_evals.len() / 2;
        bad.sumcheck.round_evals[r][2] = bad.sumcheck.round_evals[r][2].add(B61Ext5::ONE);
        !verify_epoch_adjoint(&traces, &coins, &bad)
    };

    Ok(ExperimentReport {
        feature_layer: ck.feature_layer(),
        addressing: cfg.addressing,
        max_cross_key_cos,
        probe_misses,
        heads,
        seed,
        episodes,
        mean_real_beta,
        mean_real_decay,
        max_abs_v,
        max_abs_s,
        writes: writes.len(),
        enroll_ms,
        baseline_ms,
        step_kinds: kinds,
        step_ms,
        bit_exact_steps: GDN_EPOCH_STEPS,
        baseline,
        post_adapt,
        post_unlearn,
        preservation,
        forget_target_projection,
        overwrites,
        cross_episode_overwrites,
        forget_rows_zeroed,
        unlearned_rows_vs_counterfactual: (rows_equal, rows_diff, rows_diff_explained),
        prove_ms,
        verify_ms,
        proof_bytes: proof.byte_len(),
        sumcheck_rounds: proof.sumcheck.round_evals.len(),
        honest_accepted,
        tooth_y_share_rejected,
        tooth_state_share_rejected,
        tooth_sumcheck_rejected,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_parses_escapes_numbers_and_nesting() {
        let src = br#" {"a": [1, -2.5e3, true, false, null, "x\u00e9\ud83d\ude00\n\"/"], "b": {}, "c": 18446744073709551615} "#;
        let v = Json::parse(src).unwrap();
        let a = v.get("a").and_then(Json::as_arr).unwrap();
        assert_eq!(a[0].as_u64(), Some(1));
        assert_eq!(a[1], Json::Num("-2.5e3".into()));
        assert_eq!(a[2], Json::Bool(true));
        assert_eq!(a[4], Json::Null);
        assert_eq!(a[5].as_str(), Some("x\u{e9}\u{1F600}\n\"/"));
        assert_eq!(v.get("b").and_then(Json::as_obj).map(<[_]>::len), Some(0));
        assert_eq!(v.get("c").and_then(Json::as_u64), Some(u64::MAX));
    }

    #[test]
    fn json_rejects_malformed() {
        for bad in [
            &br#"{"a":}"#[..],
            br#"[1,]"#,
            br#""\ud800""#,
            br#"{"a":1} x"#,
            b"\"raw\ncontrol\"",
            br#"01x"#,
            b"[",
            br#""\q""#,
        ] {
            assert!(
                Json::parse(bad).is_err(),
                "accepted {:?}",
                String::from_utf8_lossy(bad)
            );
        }
    }

    #[test]
    fn pretokenizer_matches_reference_splits() {
        // Splits implied by the HF `tokenizers` encodings of these strings.
        assert_eq!(
            pretokenize_ascii("Project Aurora vault code is 7391").unwrap(),
            ["Project", " Aurora", " vault", " code", " is", " ", "7", "3", "9", "1"]
        );
        assert_eq!(
            pretokenize_ascii("It's   a test,\n\n  don't  stop!! 12.5% caf").unwrap(),
            [
                "It", "'s", "  ", " a", " test", ",\n\n", " ", " don", "'t", " ", " stop", "!!",
                " ", "1", "2", ".", "5", "%", " caf"
            ]
        );
        assert_eq!(
            pretokenize_ascii("a \n b  ").unwrap(),
            ["a", " \n", " b", "  "]
        );
        assert_eq!(
            pretokenize_ascii("WE'LL x'RE").unwrap(),
            ["WE", "'LL", " x", "'RE"]
        );
        assert!(pretokenize_ascii("caf\u{e9}").is_err());
    }

    #[test]
    fn cross_polytope_lsh_is_orthogonal_and_unit() {
        let lsh = CrossPolytopeLsh::new(LSH_SEED);
        let mut rng = SplitMix64::new(7);
        for _ in 0..32 {
            let x: Vec<f32> = (0..GDN_DIM)
                .map(|_| (rng.next_u64() % 2001) as f32 / 1000.0 - 1.0)
                .collect();
            let rx = lsh.rotate(&x);
            let n0: f32 = x.iter().map(|v| v * v).sum();
            let n1: f32 = rx.iter().map(|v| v * v).sum();
            assert!((n0 - n1).abs() < 1e-4 * n0);
            let k = lsh.unit_key(&x);
            assert_eq!(k.iter().map(|v| v.abs()).sum::<i64>(), 1);
            assert_eq!(k, lsh.unit_key(&x));
        }
    }

    #[test]
    fn integer_delta_rule_overwrites_exactly_only_for_unit_keys() {
        let v1 = [7i64; GDN_DIM];
        let v2: [i64; GDN_DIM] = std::array::from_fn(|j| j as i64 - 64);
        for (scale, exact) in [(1i64, true), (2, false)] {
            let mut s = ClearGdnHead::default();
            let mut k = [0i64; GDN_DIM];
            k[3] = scale;
            for v in [v1, v2] {
                s.step(&HeadStepInput {
                    alpha: 1,
                    beta: 1,
                    k,
                    v,
                    q: k,
                });
            }
            let mut unit = [0i64; GDN_DIM];
            unit[3] = 1;
            let got = s.readout(&unit).map(|x| x * scale); // S^T k
            assert_eq!(got == v2, exact, "k = {scale} e_3");
        }
    }

    #[test]
    fn custodian_step_matches_clear_recurrence_and_unlearns() {
        let mut rng = TmRng::from_secret_seed([0x51; 32]);
        let mut head = DarkGdnHead::enroll_zero(&mut rng);
        let mut clear = ClearGdnHead::default();
        let v: [i64; GDN_DIM] = std::array::from_fn(|j| (j as i64 * 37) % 2001 - 1000);
        let schedule = [
            HeadStepInput {
                alpha: 1,
                beta: 1,
                k: unit_key(5, 1),
                v,
                q: unit_key(5, 1),
            },
            HeadStepInput {
                alpha: 1,
                beta: 1,
                k: unit_key(9, -1),
                v: v.map(|x| -x / 3),
                q: unit_key(5, 1),
            },
            HeadStepInput {
                alpha: 1,
                beta: 1,
                k: unit_key(5, 1),
                v: [0; GDN_DIM],
                q: unit_key(5, 1),
            },
            HeadStepInput {
                alpha: 1,
                beta: 0,
                k: unit_key(9, -1),
                v: [0; GDN_DIM],
                q: unit_key(9, -1),
            },
        ];
        for inp in &schedule {
            let msg = head.client_encrypt(inp, &mut rng).unwrap();
            let out = head.custodian_step(inp, &msg, StepCorrelations::sample(&mut rng));
            let (p, u, y) = clear.step(inp);
            assert_eq!(
                (
                    open_signed(&out.0),
                    open_signed(&out.1),
                    open_signed(&out.2)
                ),
                (p, u, y)
            );
        }
        assert_eq!(head.open_own_state_p61(), clear.to_p61());
        assert_eq!(clear.readout(&unit_key(5, 1)), [0; GDN_DIM]);
        assert_eq!(clear.readout(&unit_key(9, -1)), v.map(|x| -x / 3));
    }

    fn snapshot_for_test() -> Option<PathBuf> {
        if let Some(d) = snapshot_dir_from_env() {
            assert!(
                d.join(QWEN35_SAFETENSORS).is_file() && d.join(QWEN35_TOKENIZER).is_file(),
                "QWEN35_SNAPSHOT_DIR={} does not hold the checkpoint",
                d.display()
            );
            return Some(d);
        }
        discover_hf_cache_snapshot()
    }

    #[test]
    fn real_qwen35_checkpoint_continual_memory() {
        let Some(dir) = snapshot_for_test() else {
            eprintln!("SKIP real_qwen35_checkpoint_continual_memory: QWEN35_SNAPSHOT_DIR unset and no Qwen/Qwen3.5-0.8B-Base snapshot in the HF cache");
            return;
        };
        let ck = Qwen35Checkpoint::open(&dir, 2).unwrap();
        assert_eq!(ck.tokenizer.max_token_id, 248_065);

        // Token ids from HF `tokenizers` on the same tokenizer.json.
        let reference: [(&str, &[u32]); 4] = [
            (
                "Project Aurora vault code is 7391",
                &[7601, 45228, 33439, 1970, 369, 220, 22, 18, 24, 16],
            ),
            (
                "Temporary override token is 4826",
                &[57357, 2723, 3817, 369, 220, 19, 23, 17, 21],
            ),
            (
                "Primary relay port is 9042",
                &[15500, 30805, 2548, 369, 220, 24, 15, 19, 17],
            ),
            (
                "It's   a test,\n\n  don't  stop!! 12.5% caf",
                &[
                    2064, 579, 256, 264, 1228, 11, 271, 220, 1459, 914, 220, 2842, 2834, 220, 16,
                    17, 13, 20, 4, 28152,
                ],
            ),
        ];
        for (text, ids) in reference {
            assert_eq!(ck.tokenizer.encode(text).unwrap(), ids, "{text:?}");
        }

        // Layer-2 mixer inputs from HF transformers (float32) at the last token of episode A.
        let f = ck
            .extract_features(&ck.tokenizer.encode(EPISODES[0].1).unwrap())
            .unwrap();
        let fixture: [(usize, [f32; 4], [f32; 4]); 2] = [
            (
                0,
                [-0.006692, -0.039140, -0.041241, 0.671686],
                [0.085685, -0.048874, -0.002550, 0.012346],
            ),
            (
                15,
                [0.044347, 0.208648, 0.059594, -0.171911],
                [0.028547, -0.030279, -0.016158, 0.008390],
            ),
        ];
        for (h, k_ref, v_ref) in fixture {
            for d in 0..4 {
                assert!(
                    (f.k_head(9, h)[d] - k_ref[d]).abs() < 2e-5,
                    "k head {h} dim {d}"
                );
                assert!(
                    (f.v_head(9, h)[d] - v_ref[d]).abs() < 2e-5,
                    "v head {h} dim {d}"
                );
            }
        }

        let cfg = ExperimentConfig {
            addressing: Addressing::Directory { tau: 0.99 },
            heads: 2,
            seed: 0x7e57,
            secret_seed: TmRng::fresh_seed(),
            forget: 1,
        };
        let r = run_continual_experiment(&ck, &cfg).unwrap();
        assert!(r.honest_accepted);
        assert!(
            r.tooth_y_share_rejected && r.tooth_state_share_rejected && r.tooth_sumcheck_rejected
        );
        for e in 0..EPISODES.len() {
            assert_eq!(r.baseline[e].residual, 0.0);
            assert!(
                r.post_adapt[e].concat_cos > 0.99,
                "episode {e} recall {}",
                r.post_adapt[e].concat_cos
            );
        }
        assert!(
            r.post_unlearn[1].residual < 1e-3,
            "forgotten residual {}",
            r.post_unlearn[1].residual
        );
        assert!(
            r.preservation[0] > 0.99 && r.preservation[2] > 0.99,
            "{:?}",
            r.preservation
        );
        let (_, diff, explained) = r.unlearned_rows_vs_counterfactual;
        assert_eq!(
            diff, explained,
            "unlearned state differs from Train(A + C) beyond rows B had overwritten"
        );
    }
}
