//! GGUF reading and the `PTQ1_0` ternary tensor format.
//!
//! `PTQ1_0` stores 128 ternary weights per 28-byte block:
//!
//! | bytes   | content                                             |
//! |---------|-----------------------------------------------------|
//! | `0..16` | 16 bytes, each holding 5 trits (base-3 packed)       |
//! | `16..24`| 8 bytes, each holding 5 trits                        |
//! | `24..26`| 2 bytes, each holding 4 trits                        |
//! | `26..28`| IEEE half scale, little endian                       |
//!
//! Within a stage, trit `t` of byte `b` is weight `base + t * stage_bytes + b`, where the stage
//! bases are 0, 80 and 120. A byte decodes trit `t` as `((byte * 3^t) & 255) * 3 >> 8`, giving a
//! code in `{0, 1, 2}`; the weight is `(code - 1) * scale`. A tensor with `[out, in]` shape stores
//! each output row as `in / 128` consecutive blocks.
//!
//! The file is never loaded whole: tensor payloads are read with seeks.

use std::collections::HashMap;
use std::fs::File;
use std::io::{BufReader, Read, Seek, SeekFrom};
use std::ops::Range;
use std::path::{Path, PathBuf};

use dragons_breath_core::field::{lift, Mat};

use crate::tiny_llm::{half_to_f32, LlmError, Strip, STRIP_BYTE_LIMIT};

/// `ggml_type` id of `PTQ1_0` in the GGUF files this loader targets.
pub const PTQ1_0_TYPE: u32 = 143;
pub const PTQ1_0_BLOCK_WEIGHTS: usize = 128;
pub const PTQ1_0_BLOCK_BYTES: usize = 28;

/// The three byte stages: `(first byte, bytes, trits per byte, first weight)`.
const STAGES: [(usize, usize, usize, usize); 3] = [(0, 16, 5, 0), (16, 8, 5, 80), (24, 2, 4, 120)];

/// Decode one block into trits in `{-1, 0, 1}` and the half-precision scale bits.
pub fn decode_block(block: &[u8; PTQ1_0_BLOCK_BYTES]) -> ([i8; PTQ1_0_BLOCK_WEIGHTS], u16) {
    let mut trits = [0i8; PTQ1_0_BLOCK_WEIGHTS];
    for (first, bytes, count, base) in STAGES {
        for t in 0..count {
            for b in 0..bytes {
                let v = ((block[first + b] as u32 * 3u32.pow(t as u32)) & 255) * 3 >> 8;
                trits[base + t * bytes + b] = v as i8 - 1;
            }
        }
    }
    (trits, u16::from_le_bytes([block[26], block[27]]))
}

/// Inverse of [`decode_block`]: the first trit of each byte is the most significant base-3 digit,
/// and the value is scaled to a byte by a ceiling division.
pub fn encode_block(trits: &[i8; PTQ1_0_BLOCK_WEIGHTS], scale_bits: u16) -> [u8; PTQ1_0_BLOCK_BYTES] {
    let mut block = [0u8; PTQ1_0_BLOCK_BYTES];
    for (first, bytes, count, base) in STAGES {
        let denom = 3u32.pow(count as u32);
        for b in 0..bytes {
            let mut q = 0u32;
            for t in 0..count {
                q = q * 3 + (trits[base + t * bytes + b] + 1) as u32;
            }
            block[first + b] = ((q * 256 + denom - 1) / denom) as u8;
        }
    }
    block[26..28].copy_from_slice(&scale_bits.to_le_bytes());
    block
}

/// A ternary matrix with one scale per 128 inputs of each output row.
pub struct TernaryMatrix {
    pub out: usize,
    pub inp: usize,
    /// Output-row-major trits in `{-1, 0, 1}`.
    pub trits: Vec<i8>,
    /// `out * inp / 128` scales, row-major.
    pub scales: Vec<f32>,
}

impl TernaryMatrix {
    /// Decode `rows` consecutive output rows' worth of blocks.
    pub fn from_blocks(raw: &[u8], out: usize, inp: usize) -> Result<Self, LlmError> {
        if inp == 0 || inp % PTQ1_0_BLOCK_WEIGHTS != 0 {
            return Err(LlmError::Format("PTQ1_0 input width must be a multiple of 128".into()));
        }
        let blocks = out * inp / PTQ1_0_BLOCK_WEIGHTS;
        if raw.len() != blocks * PTQ1_0_BLOCK_BYTES {
            return Err(LlmError::Format("PTQ1_0 byte length does not match shape".into()));
        }
        let mut trits = Vec::with_capacity(out * inp);
        let mut scales = Vec::with_capacity(blocks);
        for chunk in raw.chunks_exact(PTQ1_0_BLOCK_BYTES) {
            let (t, s) = decode_block(chunk.try_into().unwrap());
            let s = half_to_f32(s);
            if !s.is_finite() {
                return Err(LlmError::Format("non-finite PTQ1_0 scale".into()));
            }
            trits.extend_from_slice(&t);
            scales.push(s);
        }
        Ok(TernaryMatrix { out, inp, trits, scales })
    }

    /// Real value of weight `(row, col)`.
    pub fn value(&self, row: usize, col: usize) -> f32 {
        self.trits[row * self.inp + col] as f32 * self.scales[row * (self.inp / 128) + col / 128]
    }

    /// Output-column strips under the same byte limit as the integer projections
    /// (one byte per trit).
    pub fn strips(&self) -> Vec<Strip> {
        let step = ((STRIP_BYTE_LIMIT - 1) / self.inp).max(1);
        (0..self.out)
            .step_by(step)
            .map(|c0| {
                let c1 = (c0 + step).min(self.out);
                Strip { col_start: c0, col_end: c1, bytes: (c1 - c0) * self.inp }
            })
            .collect()
    }

    /// A strip as an `inp x cols` matrix over `M31`, trits lifted exactly.
    pub fn strip_field_mat(&self, s: &Strip) -> Mat {
        let cols = s.col_end - s.col_start;
        let mut m = Mat::zeros(self.inp, cols);
        for jj in 0..cols {
            let row = &self.trits[(s.col_start + jj) * self.inp..(s.col_start + jj + 1) * self.inp];
            for (k, &t) in row.iter().enumerate() {
                m.d[k * cols + jj] = lift(t as i64);
            }
        }
        m
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum GgufValue {
    U8(u8),
    I8(i8),
    U16(u16),
    I16(i16),
    U32(u32),
    I32(i32),
    U64(u64),
    I64(i64),
    F32(f32),
    F64(f64),
    Bool(bool),
    Str(String),
    Array(Vec<GgufValue>),
}

impl GgufValue {
    pub fn as_u64(&self) -> Option<u64> {
        match *self {
            GgufValue::U8(v) => Some(v as u64),
            GgufValue::U16(v) => Some(v as u64),
            GgufValue::U32(v) => Some(v as u64),
            GgufValue::U64(v) => Some(v),
            _ => None,
        }
    }
    pub fn as_str(&self) -> Option<&str> {
        match self {
            GgufValue::Str(s) => Some(s),
            _ => None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct GgufTensorInfo {
    pub name: String,
    /// GGUF order: `dims[0]` is the contiguous (input) axis.
    pub dims: Vec<u64>,
    pub ggml_type: u32,
    /// Offset from the start of the tensor data section.
    pub offset: u64,
}

pub struct GgufFile {
    path: PathBuf,
    pub version: u32,
    pub metadata: HashMap<String, GgufValue>,
    pub tensors: Vec<GgufTensorInfo>,
    pub data_start: u64,
}

struct Reader<R: Read> {
    r: R,
}

impl<R: Read> Reader<R> {
    fn bytes<const N: usize>(&mut self) -> Result<[u8; N], LlmError> {
        let mut b = [0u8; N];
        self.r.read_exact(&mut b)?;
        Ok(b)
    }
    fn u32(&mut self) -> Result<u32, LlmError> {
        Ok(u32::from_le_bytes(self.bytes()?))
    }
    fn u64(&mut self) -> Result<u64, LlmError> {
        Ok(u64::from_le_bytes(self.bytes()?))
    }
    fn string(&mut self) -> Result<String, LlmError> {
        let n = self.u64()? as usize;
        if n > 1 << 28 {
            return Err(LlmError::Format("gguf string too long".into()));
        }
        let mut v = vec![0u8; n];
        self.r.read_exact(&mut v)?;
        String::from_utf8(v).map_err(|_| LlmError::Format("gguf string is not utf-8".into()))
    }
    fn value(&mut self, ty: u32) -> Result<GgufValue, LlmError> {
        Ok(match ty {
            0 => GgufValue::U8(self.bytes::<1>()?[0]),
            1 => GgufValue::I8(self.bytes::<1>()?[0] as i8),
            2 => GgufValue::U16(u16::from_le_bytes(self.bytes()?)),
            3 => GgufValue::I16(i16::from_le_bytes(self.bytes()?)),
            4 => GgufValue::U32(self.u32()?),
            5 => GgufValue::I32(i32::from_le_bytes(self.bytes()?)),
            6 => GgufValue::F32(f32::from_le_bytes(self.bytes()?)),
            7 => GgufValue::Bool(self.bytes::<1>()?[0] != 0),
            8 => GgufValue::Str(self.string()?),
            9 => {
                let et = self.u32()?;
                let n = self.u64()?;
                let mut v = Vec::new();
                for _ in 0..n {
                    v.push(self.value(et)?);
                }
                GgufValue::Array(v)
            }
            10 => GgufValue::U64(self.u64()?),
            11 => GgufValue::I64(self.u64()? as i64),
            12 => GgufValue::F64(f64::from_le_bytes(self.bytes()?)),
            t => return Err(LlmError::Format(format!("unknown gguf value type {t}"))),
        })
    }
}

impl GgufFile {
    /// Parse the header, metadata and tensor table (versions 2 and 3).
    pub fn open(path: &Path) -> Result<Self, LlmError> {
        let mut rd = Reader { r: BufReader::with_capacity(1 << 20, File::open(path)?) };
        if rd.bytes::<4>()? != *b"GGUF" {
            return Err(LlmError::Format("not a GGUF file".into()));
        }
        let version = rd.u32()?;
        if version != 2 && version != 3 {
            return Err(LlmError::Format(format!("unsupported GGUF version {version}")));
        }
        let n_tensors = rd.u64()?;
        let n_kv = rd.u64()?;
        let mut metadata = HashMap::new();
        for _ in 0..n_kv {
            let k = rd.string()?;
            let ty = rd.u32()?;
            let v = rd.value(ty)?;
            metadata.insert(k, v);
        }
        let mut tensors = Vec::new();
        for _ in 0..n_tensors {
            let name = rd.string()?;
            let nd = rd.u32()? as usize;
            let mut dims = Vec::with_capacity(nd);
            for _ in 0..nd {
                dims.push(rd.u64()?);
            }
            let ggml_type = rd.u32()?;
            let offset = rd.u64()?;
            tensors.push(GgufTensorInfo { name, dims, ggml_type, offset });
        }
        let mut br = rd.r;
        let pos = br.stream_position()?;
        let align = metadata.get("general.alignment").and_then(GgufValue::as_u64).unwrap_or(32);
        let data_start = pos.div_ceil(align) * align;
        Ok(GgufFile { path: path.to_path_buf(), version, metadata, tensors, data_start })
    }

    pub fn tensor(&self, name: &str) -> Option<&GgufTensorInfo> {
        self.tensors.iter().find(|t| t.name == name)
    }

    /// Read `len` bytes at `offset` within a tensor's payload.
    pub fn read_at(&self, info: &GgufTensorInfo, offset: u64, len: usize) -> Result<Vec<u8>, LlmError> {
        let mut f = File::open(&self.path)?;
        f.seek(SeekFrom::Start(self.data_start + info.offset + offset))?;
        let mut v = vec![0u8; len];
        f.read_exact(&mut v)?;
        Ok(v)
    }

    /// Load output rows `rows` of a `PTQ1_0` tensor as a ternary matrix.
    pub fn load_ptq1(&self, name: &str, rows: Range<usize>) -> Result<TernaryMatrix, LlmError> {
        let info = self.tensor(name).ok_or_else(|| LlmError::Format(format!("no tensor {name}")))?;
        if info.ggml_type != PTQ1_0_TYPE || info.dims.len() != 2 {
            return Err(LlmError::Format(format!("{name} is not a 2-D PTQ1_0 tensor")));
        }
        let (inp, out) = (info.dims[0] as usize, info.dims[1] as usize);
        if rows.end > out || rows.start > rows.end {
            return Err(LlmError::Format("row range out of bounds".into()));
        }
        let row_bytes = inp / PTQ1_0_BLOCK_WEIGHTS * PTQ1_0_BLOCK_BYTES;
        let raw = self.read_at(info, (rows.start * row_bytes) as u64, rows.len() * row_bytes)?;
        TernaryMatrix::from_blocks(&raw, rows.len(), inp)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tiny_llm::Checkpoint;

    fn pseudo_trits(seed: u32) -> [i8; 128] {
        let mut s = seed.wrapping_mul(2654435761).wrapping_add(12345);
        let mut t = [0i8; 128];
        for v in t.iter_mut() {
            s ^= s << 13;
            s ^= s >> 17;
            s ^= s << 5;
            *v = (s % 3) as i8 - 1;
        }
        t
    }

    #[test]
    fn block_round_trip() {
        for seed in 0..200 {
            let t = pseudo_trits(seed);
            let scale = 0x3555u16; // about 0.333
            let b = encode_block(&t, scale);
            let (t2, s2) = decode_block(&b);
            assert_eq!(t, t2, "seed {seed}");
            assert_eq!(s2, scale);
        }
    }

    #[test]
    fn every_byte_pattern_round_trips() {
        // All 3^5 five-trit and 3^4 four-trit groups, placed in a single lane.
        for q in 0..243u32 {
            let mut t = [0i8; 128];
            let mut r = q;
            for k in (0..5).rev() {
                t[k * 16] = (r % 3) as i8 - 1;
                r /= 3;
            }
            assert_eq!(decode_block(&encode_block(&t, 0)).0, t);
        }
        for q in 0..81u32 {
            let mut t = [0i8; 128];
            let mut r = q;
            for k in (0..4).rev() {
                t[120 + k * 2] = (r % 3) as i8 - 1;
                r /= 3;
            }
            assert_eq!(decode_block(&encode_block(&t, 0)).0, t);
        }
    }

    #[test]
    fn matrix_from_blocks_and_strips() {
        let (out, inp) = (3, 256);
        let mut raw = vec![];
        let mut expect = vec![];
        for i in 0..out * inp / 128 {
            let t = pseudo_trits(1000 + i as u32);
            raw.extend_from_slice(&encode_block(&t, 0x3c00)); // scale 1.0
            expect.extend_from_slice(&t);
        }
        let m = TernaryMatrix::from_blocks(&raw, out, inp).unwrap();
        assert_eq!(m.trits, expect);
        assert!(m.scales.iter().all(|&s| s == 1.0));
        let strips = m.strips();
        assert_eq!(strips.len(), 1);
        assert_eq!(m.strip_field_mat(&strips[0]).r, inp);
        assert!(TernaryMatrix::from_blocks(&raw[1..], out, inp).is_err());
    }

    /// Cross-check a real `PTQ1_0` tensor against the 2-bit affine transcode of the same layer.
    /// Set `DRAGONS_BREATH_PTQ1_GGUF` to the GGUF and `DRAGONS_BREATH_PTQ1_LAYER0` to the
    /// safetensors holding layer 0 in `weight`/`scales`/`biases` form.
    #[test]
    fn real_ptq1_layer_matches_affine_transcode() {
        let (Some(gguf), Some(st)) = (
            std::env::var_os("DRAGONS_BREATH_PTQ1_GGUF"),
            std::env::var_os("DRAGONS_BREATH_PTQ1_LAYER0"),
        ) else {
            eprintln!("skipped: set DRAGONS_BREATH_PTQ1_GGUF and DRAGONS_BREATH_PTQ1_LAYER0");
            return;
        };
        let g = GgufFile::open(Path::new(&gguf)).unwrap();
        let ck = Checkpoint::open(Path::new(&st)).unwrap();
        let pairs = [
            ("blk.0.ffn_gate.weight", "language_model.model.layers.0.mlp.gate_proj"),
            ("blk.0.ffn_down.weight", "language_model.model.layers.0.mlp.down_proj"),
        ];
        for (gname, sname) in pairs {
            let info = g.tensor(gname).unwrap();
            assert_eq!(info.ggml_type, PTQ1_0_TYPE);
            let m = g.load_ptq1(gname, 0..info.dims[1] as usize).unwrap();
            let words = ck.raw(&format!("{sname}.weight")).unwrap();
            let scales = ck.f32(&format!("{sname}.scales")).unwrap();
            let biases = ck.f32(&format!("{sname}.biases")).unwrap();
            let groups = m.inp / 128;
            assert_eq!(scales.len(), m.out * groups);
            assert_eq!(words.len(), m.out * m.inp / 16 * 4);
            let mut mismatches = 0usize;
            for row in 0..m.out {
                for col in 0..m.inp {
                    let wi = row * (m.inp / 16) + col / 16;
                    let w = u32::from_le_bytes(words[wi * 4..wi * 4 + 4].try_into().unwrap());
                    let code = (w >> (2 * (col % 16))) & 3;
                    let g = row * groups + col / 128;
                    let affine = code as f32 * scales[g] + biases[g];
                    if affine != m.value(row, col) {
                        mismatches += 1;
                    }
                }
            }
            assert_eq!(mismatches, 0, "{gname}: {mismatches} weights differ");
            eprintln!("{gname}: {} x {} weights match the affine transcode", m.out, m.inp);
        }
    }
}
