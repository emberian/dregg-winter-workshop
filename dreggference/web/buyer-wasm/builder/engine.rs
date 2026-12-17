//! The model loader and arithmetic use the native Rust items unchanged.
//! Only the buyer's owned weights are needed, not the node's worker cache.
use super::{omit, replace, splice, Build};

pub(super) fn generate(b: &Build) {
    let inference = b.parse("inference");
    b.emit("inference", &[
        "use dark_pouw::stream_reinspire::{StreamError, StreamReinsPireProfile, StreamReject}; use thiserror::Error;",
        inference.range(inference.index("SecurityTier"), inference.index("MmapBacking")-1),
    ].join("\n"));

    let math = b.parse("verifiable_math");
    b.emit(
        "verifiable_math",
        &[
            math.through("LOG2_E", "sample_verifiable_token"),
            math.item("stapled_prompt_digest_for_tokens"),
        ]
        .join("\n"),
    );

    let gguf = b.parse("gguf_import");
    let mut selected = [
        gguf.before("transcode_tensor"),
        gguf.through("quantize_activations_absmax", "w_matrix_root"),
    ]
    .join("\n");
    replace(
        &mut selected,
        "use crate::inference::{InferenceError, Ptq1MatrixWorker, SecurityTier, PTQ1_TILE_BYTES};",
        "use crate::inference::InferenceError;",
    );
    replace(
        &mut selected,
        "mod direct;",
        &format!("mod direct {{\n{}\n}}", b.read("gguf_import/direct")),
    );
    b.emit("gguf_import", &selected);

    let engine = b.parse("bonsai_engine");
    b.emit("bonsai_engine",&[
        r#"
use std::{collections::HashMap, fs::File, io::{BufReader, Read}, path::Path, time::Instant};
use dark_pouw::{bonsai_ternary_pouw::IntWeight, stream_reinspire::{StreamLayerParams, StreamParams}, xof::Digest};
use crate::{
    http_node::STREAM_CRS,
    inference::{InferenceError, SecurityTier},
    gguf_import::{quantize_ptq1_columns, quantize_q4_0_columns, GgufHeader, PrismHadamardMeta,
        ScaleQuantMode, GGML_TYPE_PTQ1_0, GGML_TYPE_Q4_0},
    verifiable_math::sample_verifiable_token,
};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
"#,
        &engine.imports("bonsai_model"),
        engine.item("ONES_SIGN_BUF"),
        engine.through("engine_err", "BonsaiProjectionBackend"),
        engine.through("public_balanced_radix_plan_i16_raw", "public_balanced_radix_plan_i16"),
        engine.item("split_balanced_radix_i16"),
        engine.through("run_projection", "generate_greedy_verifiable"),
        &format!("pub mod probe {{\n{}\n}}", b.read("bonsai_engine/probe")),
    ].join("\n"));

    let paid = b.parse("paid_service");
    b.emit(
        "paid_service",
        &[
            r#"
use crate::bonsai_engine::{BonsaiGgufModel, BonsaiRunConfig};
use dreggference_wire::receipt::sha256;
use std::{fs, io::Cursor, path::Path};
"#,
            paid.through("REGISTERED", "SHA256"),
            paid.item("config"),
            paid.item("hex"),
            "pub struct PaidModel(BonsaiGgufModel); impl PaidModel {",
            paid.method("PaidModel", "load"),
            "fn from_weights(model: BonsaiGgufModel) -> Self { Self(model) }
         pub fn into_weights(self) -> BonsaiGgufModel { self.0 }
        }",
        ]
        .join("\n"),
    );

    sketch(b);
}

fn sketch(b: &Build) {
    let native = b.parse("dsketch");
    let mut s = [
        native.before("direct_dsketch_entry_name"),
        native.item("GgufMatrix"),
        native.item("validate_packed_record"),
        native.through("build_dsketch_from_loaded", "build_from_matrices"),
    ]
    .join("\n");
    for item in [
        native.item("default_state_dir"),
        native.method("SketchMacKey", "load_or_create"),
    ] {
        omit(&mut s, item);
    }
    replace(
        &mut s,
        "use crate::inference::{InferenceError, Ptq1MatrixWorker, StreamReinsPireServer};",
        "use crate::inference::InferenceError;",
    );
    omit(&mut s, "w_matrix_root_from_ptq1_tiles,");
    replace(
        &mut s,
        "use std::os::unix::fs::{DirBuilderExt, FileExt, MetadataExt, OpenOptionsExt};",
        include_str!("positioned_io.rs"),
    );
    // The guest sees a private, symlink-free volume without Unix owners.
    // Preserve file type, length, MAC, nonce and exclusive-creation checks.
    // Retire through the authenticated handle itself. WASI need not open
    // another path or emulate the Unix device + inode identity check.
    replace(
        &mut s,
        "let mut file = File::open(path)?;",
        "let mut file = OpenOptions::new().read(true).write(true).open(path)?;",
    );
    replace(
        &mut s,
        "fn retire_packed(&self, path:",
        "fn retire_packed(&self, _path:",
    );
    splice(
        &mut s,
        "        let target = OpenOptions::new().write(true).open(path)?;",
        "        zero_range(&target, e.offset, e.len)?;",
        "        let target = &self.file;\n",
    );
    replace(
        &mut s,
        "zero_range(&target, e.offset, e.len)?;",
        "zero_range(target, e.offset, e.len)?;",
    );
    replace(
        &mut s,
        ".read(true).custom_flags(libc::O_NOFOLLOW)",
        ".read(true)",
    );
    omit(&mut s,"        // SAFETY: `geteuid` has no preconditions.\n        let uid = unsafe { libc::geteuid() };");
    splice(
        &mut s,
        "        if md.uid() != uid {",
        "        if md.len() != SKETCH_SECRET_LEN",
        "",
    );
    replace(
        &mut s,
        ".mode(0o600)\n            .custom_flags(libc::O_NOFOLLOW)",
        "",
    );
    // WASI uses a single reader, including when preparation uses WebGPU.
    replace(
        &mut s,
        "if accelerated {",
        "if accelerated && cfg!(not(target_os = \"wasi\")) {",
    );
    b.emit("dsketch", &s);
}
