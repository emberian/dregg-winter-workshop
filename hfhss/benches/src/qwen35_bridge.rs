// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Minimal JSON, Safetensors shard reader, and byte-level BPE tokenizer utilities.

use crate::{GDN_DIM, GDN_HEADS};
use std::collections::{BTreeMap, HashMap};
use std::fs::File;
#[cfg(unix)]
use std::os::unix::fs::FileExt;
use std::path::{Path, PathBuf};

pub use json::Json;

// Stable WASI lacks FileExt. Keep the cursor private and serialize each
// seek + read so shared shards preserve Unix positioned-read semantics.
#[cfg(not(unix))]
struct ShardFile(std::sync::Mutex<File>);

#[cfg(not(unix))]
impl ShardFile {
    fn read_exact_at(&self, buf: &mut [u8], offset: u64) -> std::io::Result<()> {
        use std::io::{Read, Seek, SeekFrom};
        let mut file = self.0.lock().map_err(|_| std::io::Error::other("shard lock poisoned"))?;
        file.seek(SeekFrom::Start(offset))?;
        file.read_exact(buf)
    }
}

#[cfg(unix)]
type ShardFile = File;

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
    file: ShardFile,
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
        #[cfg(not(unix))]
        let file = ShardFile(std::sync::Mutex::new(file));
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

pub const QWEN35_D_FF: usize = 3584;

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

}
