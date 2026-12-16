"""Build the WASI buyer's model modules from the native node.

Keep arithmetic, quantization, probe preparation and the model pin in one
place. A changed or ambiguous section boundary must fail the build.
"""
from source import edit, emit, item, section, source, splice, until

# Security profile and error vocabulary. Exclude mmap and subprocess code.
inference = source("inference")
emit("inference", """
use dark_pouw::stream_reinspire::{StreamError, StreamReinsPireProfile, StreamReject};
use thiserror::Error;
""" + section(inference, "/// Shipping post-quantum security tier", "impl From<StreamError>")
     + item(inference, "impl From<StreamError>"))

math = source("verifiable_math")
emit("verifiable_math", section(math, "const LOG2_E:", "pub fn sample_verifiable_token")
     + item(math, "pub fn sample_verifiable_token")
     + item(math, "pub fn stapled_prompt_digest_for_tokens"))

gguf = source("gguf_import")
gguf = (section(gguf, "use std::fs::File;", "/// Transcode `n` GGUF rows")
        + section(gguf, "/// Quantize post-Hadamard activations", "/// Compute the 2-level `Dispute58`"))
gguf = edit(gguf, "use crate::inference::{InferenceError, Ptq1MatrixWorker, SecurityTier, PTQ1_TILE_BYTES};",
             "use crate::inference::InferenceError;")
gguf = edit(gguf, "mod direct;", "mod direct {\n" + source("gguf_import/direct") + "\n}")
emit("gguf_import", gguf)

engine = until(source("bonsai_engine"), "// Share exactly the engine test weights")
# The 2B model ties the vocabulary head to token_embd.weight. Share those
# immutable bytes when the loader clones the embedding for the head. Wrapping
# the Vec itself also avoids a temporary copy into an Arc<[u8]> allocation.
engine = edit(engine, "pub raw_blocks: Vec<u8>,", "pub raw_blocks: std::sync::Arc<Vec<u8>>,")
engine = edit(engine, "pub token_embd_raw: Vec<u8>,", "pub token_embd_raw: std::sync::Arc<Vec<u8>>,")
engine = edit(engine, "\n            raw_blocks,\n", "\n            raw_blocks: raw_blocks.into(),\n")
engine = edit(engine, "\n                raw_blocks,\n", "\n                raw_blocks: raw_blocks.into(),\n")
engine = edit(engine, "        if ek != d || en != config.vocab_size {",
               "        let token_embd_raw = std::sync::Arc::new(token_embd_raw);\n"
               "        if ek != d || en != config.vocab_size {")
emit("bonsai_engine", """
use std::{collections::HashMap, fs::File, io::{BufReader, Read}, path::Path, time::Instant};
use dark_pouw::{
    bonsai_ternary_pouw::IntWeight,
    stream_reinspire::{StreamLayerParams, StreamParams},
    xof::Digest,
};
use crate::{
    http_node::STREAM_CRS,
    inference::{InferenceError, SecurityTier},
    gguf_import::{
        quantize_ptq1_columns, quantize_q4_0_columns, GgufHeader,
        PrismHadamardMeta, ScaleQuantMode, GGML_TYPE_PTQ1_0, GGML_TYPE_Q4_0,
    },
    verifiable_math::sample_verifiable_token,
};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
""" + section(engine, "use bonsai_model::algebraic::", "use dark_3pc_core::")
     + section(engine, "use bonsai_model::fast_lm_head::{", "use crate::binwire::")
     + section(engine, "static ONES_SIGN_BUF:", "/// Center residue")
     + section(engine, "fn engine_err(", "/// Cleartext exact FP32 reference backend")
     + section(engine, "fn public_balanced_radix_plan_i16_raw(", "/// Public worst-case `i16` balanced-radix plan for `BSGS")
     + item(engine, "pub fn split_balanced_radix_i16(")
     + section(engine, "fn run_projection<", "pub fn generate_greedy_verifiable<")
     + item(engine, "pub fn generate_greedy_verifiable<"))

# Retain the exact length, SHA-256, pinned byte reader and architecture checks.
# There is no worker cache on the buyer. Hand the owned model to the decoder.
paid = source("paid_service")
emit("paid_service", """
use crate::bonsai_engine::{BonsaiGgufModel, BonsaiRunConfig};
use dreggference_wire::receipt::sha256;
use std::{fs, io::Cursor, path::Path};
""" + section(paid, "const SHA256:", "/// Only checked model bytes")
     + "pub struct PaidModel(BonsaiGgufModel);\n"
     + section(paid, "impl PaidModel {", "    fn from_weights(")
     + """
    fn from_weights(model: BonsaiGgufModel) -> Self { Self(model) }
    pub fn into_weights(self) -> BonsaiGgufModel { self.0 }
}
""")
# The buyer has an exclusive, private, symlink-free WASI filesystem. Unix uid
# and mode checks cannot represent that boundary. Retain exclusive creation,
# regular-file and length checks, MACs, retirement writes and atomic renames.
sketch = source("dsketch")
sketch = (section(sketch, "use std::collections::HashSet;", "/// Per-user state directory")
          + section(sketch, "impl SketchMacKey {", "    /// The key at `keyfile`")
          + section(sketch, "    pub fn load(path: &Path)", "/// Packing used by `build-dsketch`")
          + item(sketch, "struct GgufMatrix {")
          + item(sketch, "pub fn validate_packed_record(")
          + section(sketch, "pub fn build_dsketch_from_loaded(", "/// Stream `gguf` into a fresh `DRGSKT04` of"))
sketch = edit(sketch, "use crate::inference::{InferenceError, Ptq1MatrixWorker, StreamReinsPireServer};",
               "use crate::inference::InferenceError;")
sketch = edit(sketch, "w_matrix_root, w_matrix_root_from_ptq1_tiles,", "w_matrix_root,")
sketch = edit(sketch, "use std::os::unix::fs::{DirBuilderExt, FileExt, MetadataExt, OpenOptionsExt};", """
// Stable Rust has no WASI FileExt. These handles are private to this
// synchronous operation and all positioned accesses seek explicitly.
trait PositionedIo {
    fn read_exact_at(&self, buf: &mut [u8], off: u64) -> std::io::Result<()>;
    fn write_all_at(&self, buf: &[u8], off: u64) -> std::io::Result<()>;
}
impl PositionedIo for File {
    fn read_exact_at(mut self: &Self, buf: &mut [u8], off: u64) -> std::io::Result<()> {
        self.seek(SeekFrom::Start(off))?;
        self.read_exact(buf)
    }
    fn write_all_at(mut self: &Self, buf: &[u8], off: u64) -> std::io::Result<()> {
        self.seek(SeekFrom::Start(off))?;
        self.write_all(buf)
    }
}
""")
sketch = edit(sketch, ".read(true).custom_flags(libc::O_NOFOLLOW)", ".read(true)")
sketch = edit(sketch, "        // SAFETY: `geteuid` has no preconditions.\n        let uid = unsafe { libc::geteuid() };", "")
sketch = splice(sketch, "        if md.uid() != uid {", "        if md.len() != SKETCH_SECRET_LEN")
sketch = edit(sketch, "            .mode(0o600)\n            .custom_flags(libc::O_NOFOLLOW)", "")
# Even with a local accelerator, don't spawn a second reader on WASI.
# The native canary and audit comparisons above this loop are unchanged.
sketch = edit(sketch, "    if accelerated {\n        // Overlap decoding",
               "    if accelerated && cfg!(not(target_os = \"wasi\")) {\n        // Overlap decoding")
emit("dsketch", sketch)
