// SPDX-License-Identifier: Apache-2.0 OR MIT
//! GGUF v3 importer: transcodes native `PTQ1_0` projection tensors into the column-tile `.ptq1`
//! files that [`Ptq1MatrixWorker`] maps, plus a `ModelManifest` over the imported matrices.
//!
//! The reader seeks over the GGUF header and each tensor in turn; it never loads the whole file.
//!
//! # Layout
//!
//! A GGUF `PTQ1_0` tensor with dims `[K, N]` stores `N` output rows, each `K / 128` blocks of
//! `28` bytes: `26` bytes of base-3 packed trits for `128` weights followed by an `f16` group
//! scale `d`. A `.ptq1` file is a sequence of `128 x 128` tiles in `(k-block, column-tile)` order;
//! tile `(bl, bj)` holds the `128` blocks of columns `bj*128 .. bj*128+128` at k-block `bl`
//! followed by one `i8` integer scale `q` per column.
//!
//! # Scale requantization
//!
//! The court and the `StreamReinsPIRe` scan work over integer weights `trit * q` with
//! `1 <= q <= 127`, while GGUF scales are real `f16` values. The importer picks one step per
//! tensor, `step = max(d) / 127`, and sets `q = clamp(round(d / step), 1, 127)`. The trits are
//! copied byte for byte. The block's `f16` tail is rewritten to `q` so the block dequantizes to
//! the integer weight exactly. A matrix's real-valued output is `step * (integer output)`; the
//! step and the relative error of the requantized scales are recorded per matrix in the import
//! manifest.

use std::fs::File;
use std::io::{BufReader, Read, Seek, SeekFrom, Write};
use std::ops::Range;
use std::path::{Path, PathBuf};

use dreggference_wire::channel::{manifest_root, sha256, ManifestEntry};
use dreggference_wire::col_dispute::{PTQ1_BLOCK_BYTES, TILE};
use serde::{Deserialize, Serialize};

use crate::inference::{InferenceError, Ptq1MatrixWorker, PTJ1_TILE_BYTES};

/// `ggml_type` of `PTQ1_0`.
pub const GGML_TYPE_PTQ1_0: u32 = 143;
/// Bytes per `128`-weight `PTQ1_0` block: `26` packed trit bytes and an `f16` scale.
pub const PTQ1_0_BLOCK_BYTES: usize = PTQ1_BLOCK_BYTES;
const GGUF_MAGIC: &[u8; 4] = b"GGUF";
const DEFAULT_ALIGNMENT: u64 = 32;
const MAX_STRING: u64 = 1 << 24;
const MAX_COUNT: u64 = 1 << 22;
const MAX_TENSOR_BYTES: u64 = 1 << 31;

fn bad(msg: impl Into<String>) -> InferenceError {
    InferenceError::Gguf(msg.into())
}

/// One tensor descriptor from the GGUF header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TensorInfo {
    pub name: String,
    pub dims: Vec<u64>,
    pub ggml_type: u32,
    /// Offset from the start of the tensor-data section.
    pub offset: u64,
}

/// Parsed GGUF header: the tensor table and the architecture string.
#[derive(Clone, Debug)]
pub struct GgufHeader {
    pub architecture: Option<String>,
    pub tensors: Vec<TensorInfo>,
    /// Absolute file offset of the tensor-data section.
    pub data_start: u64,
    pub file_len: u64,
}

fn read_exact<R: Read, const N: usize>(r: &mut R) -> Result<[u8; N], InferenceError> {
    let mut b = [0u8; N];
    r.read_exact(&mut b)?;
    Ok(b)
}
fn rd_u32<R: Read>(r: &mut R) -> Result<u32, InferenceError> {
    Ok(u32::from_le_bytes(read_exact(r)?))
}
fn rd_u64<R: Read>(r: &mut R) -> Result<u64, InferenceError> {
    Ok(u64::from_le_bytes(read_exact(r)?))
}

fn rd_string<R: Read>(r: &mut R) -> Result<String, InferenceError> {
    let n = rd_u64(r)?;
    if n > MAX_STRING {
        return Err(bad("string longer than 16 MiB"));
    }
    let mut v = vec![0u8; n as usize];
    r.read_exact(&mut v)?;
    String::from_utf8(v).map_err(|_| bad("string is not UTF-8"))
}

fn skip<R: Seek>(r: &mut R, n: u64) -> Result<(), InferenceError> {
    r.seek(SeekFrom::Current(i64::try_from(n).map_err(|_| bad("skip overflow"))?))?;
    Ok(())
}

fn scalar_size(ty: u32) -> Option<u64> {
    match ty {
        0 | 1 | 7 => Some(1),
        2 | 3 => Some(2),
        4..=6 => Some(4),
        10..=12 => Some(8),
        _ => None,
    }
}

/// Skip a metadata value of GGUF type `ty`.
fn skip_value<R: Read + Seek>(r: &mut R, ty: u32, depth: u32) -> Result<(), InferenceError> {
    if let Some(sz) = scalar_size(ty) {
        return skip(r, sz);
    }
    match ty {
        8 => {
            let n = rd_u64(r)?;
            skip(r, n)
        }
        9 => {
            if depth > 0 {
                return Err(bad("nested metadata arrays are not supported"));
            }
            let item = rd_u32(r)?;
            let n = rd_u64(r)?;
            match (scalar_size(item), item) {
                (Some(sz), _) => skip(r, n.checked_mul(sz).ok_or_else(|| bad("array size overflow"))?),
                (None, 8) => {
                    for _ in 0..n {
                        let l = rd_u64(r)?;
                        skip(r, l)?;
                    }
                    Ok(())
                }
                _ => Err(bad(format!("unsupported array element type {item}"))),
            }
        }
        other => Err(bad(format!("unsupported metadata value type {other}"))),
    }
}

impl GgufHeader {
    /// Parse the header of a GGUF v3 file, leaving `r` positioned arbitrarily.
    pub fn read<R: Read + Seek>(r: &mut R) -> Result<Self, InferenceError> {
        let file_len = r.seek(SeekFrom::End(0))?;
        r.seek(SeekFrom::Start(0))?;
        if &read_exact::<_, 4>(r)? != GGUF_MAGIC {
            return Err(bad("missing GGUF magic"));
        }
        let version = rd_u32(r)?;
        if version != 3 {
            return Err(bad(format!("GGUF version {version} is not supported (need 3)")));
        }
        let n_tensors = rd_u64(r)?;
        let n_kv = rd_u64(r)?;
        if n_tensors > MAX_COUNT || n_kv > MAX_COUNT {
            return Err(bad("implausible tensor or metadata count"));
        }
        let (mut alignment, mut architecture) = (DEFAULT_ALIGNMENT, None);
        for _ in 0..n_kv {
            let key = rd_string(r)?;
            let ty = rd_u32(r)?;
            match (key.as_str(), ty) {
                ("general.alignment", 4) => alignment = u64::from(rd_u32(r)?),
                ("general.architecture", 8) => architecture = Some(rd_string(r)?),
                _ => skip_value(r, ty, 0)?,
            }
        }
        if alignment == 0 || !alignment.is_power_of_two() {
            return Err(bad("alignment is not a power of two"));
        }
        let mut tensors = Vec::with_capacity(n_tensors as usize);
        for _ in 0..n_tensors {
            let name = rd_string(r)?;
            let n_dims = rd_u32(r)?;
            if n_dims == 0 || n_dims > 4 {
                return Err(bad(format!("tensor {name}: {n_dims} dimensions")));
            }
            let dims = (0..n_dims).map(|_| rd_u64(r)).collect::<Result<Vec<_>, _>>()?;
            let ggml_type = rd_u32(r)?;
            let offset = rd_u64(r)?;
            tensors.push(TensorInfo { name, dims, ggml_type, offset });
        }
        let pos = r.stream_position()?;
        let data_start = pos.div_ceil(alignment) * alignment;
        if data_start > file_len {
            return Err(bad("tensor data section starts past the end of the file"));
        }
        Ok(Self { architecture, tensors, data_start, file_len })
    }
}

/// `f16` bits to `f32`.
fn f16_to_f32(h: u16) -> f32 {
    let (s, e, m) = ((h >> 15) & 1, (h >> 10) & 0x1f, u32::from(h & 0x3ff));
    let sign = if s == 1 { -1.0f32 } else { 1.0 };
    match e {
        0 => sign * (m as f32) * 2f32.powi(-24),
        31 if m == 0 => sign * f32::INFINITY,
        31 => f32::NAN,
        _ => sign * (1.0 + m as f32 / 1024.0) * 2f32.powi(i32::from(e) - 15),
    }
}

/// Exact `f16` bits of the integer `1 <= q <= 2048`.
fn f16_of_small_int(q: u32) -> u16 {
    let e = 31 - q.leading_zeros();
    (((e + 15) << 10) | ((q << (10 - e)) & 0x3ff)) as u16
}

/// A 26-byte block that decodes to 128 zero trits: per strip, the first byte whose planes all
/// decode to digit 1 (trit 0).
fn zero_block() -> [u8; 26] {
    let powers = [1u8, 3, 9, 27, 81];
    let byte_for = |planes: usize| {
        (0..=255u8)
            .find(|&b| powers[..planes].iter().all(|&p| (86..=170).contains(&b.wrapping_mul(p))))
            .expect("a zero-trit byte exists")
    };
    let mut z = [0u8; 26];
    z[..24].fill(byte_for(5));
    z[24..].fill(byte_for(4));
    z
}

/// Per-matrix result of a scale requantization; the error statistics cover non-zero groups.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ScaleStats {
    /// Real value of one integer scale unit.
    pub step: f32,
    pub max_rel_err: f32,
    pub mean_rel_err: f32,
}

/// Transcode `n` GGUF rows of `k / 128` blocks into `.ptq1` tiles, returning the tile bytes.
pub fn transcode_tensor(rows: &[u8], k: usize, n: usize) -> Result<(Vec<u8>, ScaleStats), InferenceError> {
    if k < TILE || k % TILE != 0 || n == 0 || n % TILE != 0 {
        return Err(bad(format!("shape {k} x {n} is not a multiple of {TILE}")));
    }
    let kb = k / TILE;
    if rows.len() != n * kb * PTQ1_0_BLOCK_BYTES {
        return Err(bad(format!("tensor holds {} bytes, expected {}", rows.len(), n * kb * PTQ1_0_BLOCK_BYTES)));
    }
    let block = |col: usize, bl: usize| &rows[(col * kb + bl) * PTQ1_0_BLOCK_BYTES..][..PTQ1_0_BLOCK_BYTES];
    let scale = |b: &[u8]| f16_to_f32(u16::from_le_bytes([b[26], b[27]]));
    let mut dmax = 0f32;
    for col in 0..n {
        for bl in 0..kb {
            let d = scale(block(col, bl));
            if !d.is_finite() || d < 0.0 {
                return Err(bad(format!("column {col} group {bl}: scale {d} is not a finite non-negative value")));
            }
            dmax = dmax.max(d);
        }
    }
    if dmax == 0.0 {
        return Err(bad("every group scale is zero"));
    }
    let step = dmax / 127.0;
    let zero = zero_block();
    let mut nonzero_groups = 0usize;
    let (mut max_rel, mut sum_rel) = (0f32, 0f64);
    let tile_cols = n / TILE;
    let mut out = Vec::with_capacity(kb * tile_cols * PTJ1_TILE_BYTES);
    for bl in 0..kb {
        for bj in 0..tile_cols {
            let mut qs = [0u8; TILE];
            for (c, q_out) in qs.iter_mut().enumerate() {
                let b = block(bj * TILE + c, bl);
                let d = scale(b);
                let q = (d / step).round().clamp(1.0, 127.0) as u32;
                if d == 0.0 {
                    // A zero scale is an all-zero group: keep it zero under the minimum integer scale.
                    out.extend_from_slice(&zero);
                } else {
                    let rel = ((q as f32 * step - d) / d).abs();
                    max_rel = max_rel.max(rel);
                    sum_rel += f64::from(rel);
                    nonzero_groups += 1;
                    out.extend_from_slice(&b[..26]);
                }
                out.extend_from_slice(&f16_of_small_int(q).to_le_bytes());
                *q_out = q as u8;
            }
            out.extend_from_slice(&qs);
        }
    }
    let mean_rel_err = (sum_rel / nonzero_groups.max(1) as f64) as f32;
    Ok((out, ScaleStats { step, max_rel_err: max_rel, mean_rel_err }))
}

/// One matrix written by [`import_gguf`].
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ImportedMatrix {
    pub matrix_idx: u32,
    pub tensor: String,
    pub dim_k: u32,
    pub dim_n: u32,
    /// File name relative to the output directory.
    pub file: String,
    pub weight_root: String,
    pub scale_step: f32,
    pub max_scale_rel_err: f32,
    pub mean_scale_rel_err: f32,
}

/// The import manifest written next to the `.ptq1` files.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct ImportManifest {
    pub architecture: Option<String>,
    pub manifest_root: String,
    pub matrices: Vec<ImportedMatrix>,
}

pub const IMPORT_MANIFEST_FILE: &str = "import.json";

impl ImportManifest {
    pub fn load(dir: &Path) -> Result<Self, InferenceError> {
        let raw = std::fs::read(dir.join(IMPORT_MANIFEST_FILE))?;
        serde_json::from_slice(&raw).map_err(|e| bad(format!("{IMPORT_MANIFEST_FILE}: {e}")))
    }

    /// `(K, N, path)` of every matrix in `matrix_idx` order.
    pub fn matrix_specs(&self, dir: &Path) -> Vec<(u32, u32, PathBuf)> {
        self.matrices.iter().map(|m| (m.dim_k, m.dim_n, dir.join(&m.file))).collect()
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Block index of a `blk.<i>.<name>` tensor.
fn layer_of(name: &str) -> Option<u32> {
    name.strip_prefix("blk.")?.split('.').next()?.parse().ok()
}

/// Whether to import `t`: a 2-D `PTQ1_0` projection of a transformer block in `layers`.
fn selected(t: &TensorInfo, layers: &Option<Range<u32>>) -> bool {
    t.ggml_type == GGML_TYPE_PTQ1_0
        && t.dims.len() == 2
        && layer_of(&t.name).is_some_and(|l| layers.as_ref().is_none_or(|r| r.contains(&l)))
}

fn file_stem(name: &str) -> String {
    name.chars().map(|c| if c.is_ascii_alphanumeric() || c == '.' || c == '_' { c } else { '_' }).collect()
}

/// Import the `PTQ1_0` projection tensors of `gguf` (blocks in `layers`, or all) into `out_dir`.
/// Matrices are indexed in file order. Returns the manifest, also written as `import.json`.
pub fn import_gguf(gguf: &Path, out_dir: &Path, layers: Option<Range<u32>>) -> Result<ImportManifest, InferenceError> {
    let mut f = BufReader::new(File::open(gguf)?);
    let header = GgufHeader::read(&mut f)?;
    std::fs::create_dir_all(out_dir)?;
    let picked: Vec<&TensorInfo> = header.tensors.iter().filter(|t| selected(t, &layers)).collect();
    if picked.is_empty() {
        return Err(bad("no PTQ1_0 projection tensors selected"));
    }
    if picked.len() > dreggference_wire::protocol::MAX_MANIFEST_MATRICES as usize {
        return Err(bad(format!("{} matrices exceed the manifest limit; narrow --layers", picked.len())));
    }
    let mut matrices = Vec::with_capacity(picked.len());
    let mut entries = Vec::with_capacity(picked.len());
    for (idx, t) in picked.iter().enumerate() {
        let (k, n) = (t.dims[0], t.dims[1]);
        let bytes = (k / TILE as u64)
            .checked_mul(n)
            .and_then(|b| b.checked_mul(PTQ1_0_BLOCK_BYTES as u64))
            .filter(|&b| b <= MAX_TENSOR_BYTES)
            .ok_or_else(|| bad(format!("tensor {}: implausible size", t.name)))?;
        let start = header.data_start.checked_add(t.offset).ok_or_else(|| bad("tensor offset overflow"))?;
        if start.checked_add(bytes).is_none_or(|end| end > header.file_len) {
            return Err(bad(format!("tensor {} extends past the end of the file", t.name)));
        }
        f.seek(SeekFrom::Start(start))?;
        let mut rows = vec![0u8; bytes as usize];
        f.read_exact(&mut rows)?;
        let (tiles, stats) = transcode_tensor(&rows, k as usize, n as usize)
            .map_err(|e| bad(format!("tensor {}: {e}", t.name)))?;
        let file = format!("{idx:04}-{}.ptq1", file_stem(&t.name));
        let path = out_dir.join(&file);
        let mut w = tempfile::NamedTempFile::new_in(out_dir)?;
        w.write_all(&tiles)?;
        w.as_file().sync_all()?;
        w.persist(&path).map_err(|e| e.error)?;
        let worker = Ptq1MatrixWorker::from_mmap(1, k as u32, n as u32, &path)?;
        let root = worker.weight_root()?;
        entries.push(ManifestEntry { matrix_idx: idx as u32, dim_k: k as u32, dim_n: n as u32, matrix_ptq1_root: root });
        matrices.push(ImportedMatrix {
            matrix_idx: idx as u32,
            tensor: t.name.clone(),
            dim_k: k as u32,
            dim_n: n as u32,
            file,
            weight_root: hex(&root),
            scale_step: stats.step,
            max_scale_rel_err: stats.max_rel_err,
            mean_scale_rel_err: stats.mean_rel_err,
        });
    }
    let root = manifest_root(sha256, &entries).ok_or_else(|| bad("failed to compute the ModelManifest root"))?;
    let manifest = ImportManifest { architecture: header.architecture, manifest_root: hex(&root), matrices };
    let json = serde_json::to_vec_pretty(&manifest).map_err(|e| bad(e.to_string()))?;
    std::fs::write(out_dir.join(IMPORT_MANIFEST_FILE), json)?;
    Ok(manifest)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A trit group to a 26-byte packed block, by inverting the decoder over all byte values.
    fn pack_trits(trits: &[i8; 128]) -> [u8; 26] {
        let powers = [1u8, 3, 9, 27, 81];
        let strips: [(usize, usize, usize); 3] = [(0, 16, 5), (16, 24, 5), (24, 26, 4)];
        let mut out = [0u8; 26];
        let mut row = 0;
        for (lo, hi, planes) in strips {
            let width = hi - lo;
            for i in 0..width {
                // Find the byte whose decoded planes equal this lane's trits.
                let want: Vec<i8> = (0..planes).map(|p| trits[row + p * width + i]).collect();
                let found = (0..=255u8).find(|&b| {
                    (0..planes).all(|p| {
                        let digit = b.wrapping_mul(powers[p]);
                        (((u16::from(digit) * 3) >> 8) as i16 - 1) as i8 == want[p]
                    })
                });
                out[lo + i] = found.expect("every trit tuple is representable");
            }
            row += width * planes;
        }
        assert_eq!(row, 128);
        out
    }

    fn lcg(seed: &mut u64) -> u64 {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        *seed >> 33
    }

    /// `n` rows x `kb` blocks of random trits with random positive f16 scales.
    fn gguf_rows(k: usize, n: usize, seed: &mut u64) -> (Vec<u8>, Vec<i8>, Vec<f32>) {
        let kb = k / 128;
        let mut rows = Vec::new();
        let mut trits_all = vec![0i8; k * n]; // input-major K x N
        let mut scales = vec![0f32; n * kb];
        for col in 0..n {
            for bl in 0..kb {
                let mut t = [0i8; 128];
                for (e, v) in t.iter_mut().enumerate() {
                    *v = (lcg(seed) % 3) as i8 - 1;
                    trits_all[(bl * 128 + e) * n + col] = *v;
                }
                // Halving the exponent makes the scale a non-integer in general.
                let mut d_bits = f16_of_small_int(100 + (lcg(seed) % 100) as u32) - (1 << 10);
                if col % 5 == 3 && bl == 0 {
                    d_bits = 0; // a zero-scale group whose trits are non-zero
                }
                scales[col * kb + bl] = f16_to_f32(d_bits);
                rows.extend_from_slice(&pack_trits(&t));
                rows.extend_from_slice(&d_bits.to_le_bytes());
            }
        }
        (rows, trits_all, scales)
    }

    fn put_string(v: &mut Vec<u8>, s: &str) {
        v.extend_from_slice(&(s.len() as u64).to_le_bytes());
        v.extend_from_slice(s.as_bytes());
    }

    /// A small GGUF v3: arch + a big string + a string array + a u32 array of metadata, a PTQ1_0
    /// tensor per `(name, k, n)`, and a float norm tensor between them.
    fn write_gguf(path: &Path, tensors: &[(&str, usize, usize)], rows: &[Vec<u8>]) {
        let mut h = Vec::new();
        h.extend_from_slice(b"GGUF");
        h.extend_from_slice(&3u32.to_le_bytes());
        h.extend_from_slice(&((tensors.len() + 1) as u64).to_le_bytes());
        h.extend_from_slice(&4u64.to_le_bytes());
        put_string(&mut h, "general.architecture");
        h.extend_from_slice(&8u32.to_le_bytes());
        put_string(&mut h, "qwen35");
        put_string(&mut h, "tokenizer.chat_template");
        h.extend_from_slice(&8u32.to_le_bytes());
        put_string(&mut h, &"x".repeat(100_000));
        put_string(&mut h, "tokenizer.tokens");
        h.extend_from_slice(&9u32.to_le_bytes());
        h.extend_from_slice(&8u32.to_le_bytes());
        h.extend_from_slice(&3u64.to_le_bytes());
        for s in ["a", "bb", "ccc"] {
            put_string(&mut h, s);
        }
        put_string(&mut h, "tokenizer.scores");
        h.extend_from_slice(&9u32.to_le_bytes());
        h.extend_from_slice(&6u32.to_le_bytes());
        h.extend_from_slice(&5u64.to_le_bytes());
        h.extend_from_slice(&[0u8; 20]);
        // Tensor table: a norm vector first, then the projections.
        let mut data = vec![0u8; 512];
        let mut infos = Vec::new();
        put_string(&mut infos, "output_norm.weight");
        infos.extend_from_slice(&1u32.to_le_bytes());
        infos.extend_from_slice(&128u64.to_le_bytes());
        infos.extend_from_slice(&0u32.to_le_bytes());
        infos.extend_from_slice(&0u64.to_le_bytes());
        for ((name, k, n), r) in tensors.iter().zip(rows) {
            put_string(&mut infos, name);
            infos.extend_from_slice(&2u32.to_le_bytes());
            infos.extend_from_slice(&(*k as u64).to_le_bytes());
            infos.extend_from_slice(&(*n as u64).to_le_bytes());
            infos.extend_from_slice(&GGML_TYPE_PTQ1_0.to_le_bytes());
            infos.extend_from_slice(&(data.len() as u64).to_le_bytes());
            data.extend_from_slice(r);
            while data.len() % 32 != 0 {
                data.push(0);
            }
        }
        h.extend_from_slice(&infos);
        while h.len() % 32 != 0 {
            h.push(0);
        }
        h.extend_from_slice(&data);
        std::fs::write(path, h).unwrap();
    }

    #[test]
    fn imports_projection_tensors_into_tiles_that_decode_to_trit_times_scale() {
        let dir = tempfile::tempdir().unwrap();
        let mut seed = 7;
        let specs = [("blk.0.attn_qkv.weight", 256usize, 128usize), ("blk.1.ffn_down.weight", 384, 256)];
        let src: Vec<_> = specs.iter().map(|&(_, k, n)| gguf_rows(k, n, &mut seed)).collect();
        let gguf = dir.path().join("m.gguf");
        write_gguf(&gguf, &specs, &src.iter().map(|s| s.0.clone()).collect::<Vec<_>>());

        let out = dir.path().join("out");
        let m = import_gguf(&gguf, &out, None).unwrap();
        assert_eq!(m.architecture.as_deref(), Some("qwen35"));
        assert_eq!(m.matrices.len(), 2);
        assert_eq!(m, ImportManifest::load(&out).unwrap());
        for (i, ((_, k, n), (_, trits, scales))) in specs.iter().zip(&src).enumerate() {
            let im = &m.matrices[i];
            assert_eq!((im.dim_k as usize, im.dim_n as usize), (*k, *n));
            let w = Ptq1MatrixWorker::from_mmap(1, *k as u32, *n as u32, &out.join(&im.file)).unwrap();
            let int_w = w.decode_int_weights().unwrap();
            let kb = k / 128;
            for kk in 0..*k {
                for c in 0..*n {
                    let d = scales[c * kb + kk / 128];
                    let q = if d == 0.0 { 0 } else { (d / im.scale_step).round().clamp(1.0, 127.0) as i16 };
                    assert_eq!(int_w[kk * n + c], i16::from(trits[kk * n + c]) * q, "k={kk} col={c}");
                }
            }
            assert!(im.max_scale_rel_err < 0.01, "scales span under 2x, so q >= 64 and the error is under 1%");
            assert_eq!(im.weight_root, hex(&w.weight_root().unwrap()));
        }
    }

    #[test]
    fn layer_filter_selects_blocks_and_skips_non_projections() {
        let dir = tempfile::tempdir().unwrap();
        let mut seed = 9;
        let specs = [("blk.0.attn_qkv.weight", 128usize, 128usize), ("blk.1.ffn_up.weight", 128, 128), ("blk.2.ffn_up.weight", 128, 128)];
        let rows: Vec<_> = specs.iter().map(|&(_, k, n)| gguf_rows(k, n, &mut seed).0).collect();
        let gguf = dir.path().join("m.gguf");
        write_gguf(&gguf, &specs, &rows);
        let m = import_gguf(&gguf, &dir.path().join("o"), Some(1..3)).unwrap();
        assert_eq!(m.matrices.iter().map(|x| x.tensor.as_str()).collect::<Vec<_>>(), ["blk.1.ffn_up.weight", "blk.2.ffn_up.weight"]);
        assert!(import_gguf(&gguf, &dir.path().join("o2"), Some(7..9)).is_err());
    }

    #[test]
    fn malformed_files_are_refused() {
        let dir = tempfile::tempdir().unwrap();
        let mut seed = 3;
        let specs = [("blk.0.attn_qkv.weight", 256usize, 128usize)];
        let rows = vec![gguf_rows(256, 128, &mut seed).0];
        let gguf = dir.path().join("m.gguf");
        write_gguf(&gguf, &specs, &rows);
        let good = std::fs::read(&gguf).unwrap();
        let try_bytes = |b: &[u8]| {
            let p = dir.path().join("x.gguf");
            std::fs::write(&p, b).unwrap();
            import_gguf(&p, &dir.path().join("xo"), None).is_err()
        };
        assert!(!try_bytes(&good));
        assert!(try_bytes(&good[..good.len() - 1]), "tensor past EOF");
        let mut v = good.clone();
        v[4] = 2;
        assert!(try_bytes(&v), "wrong version");
        let mut v = good.clone();
        v[0] = b'X';
        assert!(try_bytes(&v), "wrong magic");
        // A negative scale in one block.
        let mut neg_rows = rows[0].clone();
        neg_rows[26..28].copy_from_slice(&0xBC00u16.to_le_bytes()); // f16 -1.0
        write_gguf(&gguf, &specs, &[neg_rows]);
        assert!(import_gguf(&gguf, &dir.path().join("neg"), None).is_err());
    }
}
