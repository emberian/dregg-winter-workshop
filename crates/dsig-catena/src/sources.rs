//! Catena sources: the upstream core stdlib (from the pinned catena-lang) and `.hex` files
//! vendored byte for byte from `hellas-ai/catena-models`.
//!
//! catena-models is an application crate (model loaders, an HTTP server, tokenizers); depending
//! on it to read four text files would pull all of that in, so the files are copied under
//! `fixtures/catena-models/` with their upstream revision and SHA-256 recorded in
//! `fixtures/catena-models/PROVENANCE.md`, and `tests/provenance.rs` checks the hashes.
//! catena-models is MIT OR Apache-2.0.

/// The catena-models revision the fixtures were copied from.
pub const CATENA_MODELS_REV: &str = "6ba010accb0192aaaf531c146bf6ed8295ee6d9c";

/// `src/catena/memory.hex`: `u64` helpers (`stdlib.models.memory.u64.*`) over `stdlib.numeric`.
pub const MEMORY_HEX: &str = include_str!("../fixtures/catena-models/memory.hex");
/// `src/catena/numeric.hex`.
pub const NUMERIC_HEX: &str = include_str!("../fixtures/catena-models/numeric.hex");
/// `src/catena/qwen35_tile.hex`: dialect-independent register tuples of the Qwen3.5 BF16 tile.
pub const QWEN35_TILE_HEX: &str = include_str!("../fixtures/catena-models/qwen35_tile.hex");
/// `src/catena/qwen35_tile_hip.hex`: the HIP wave32 16x16 tile layout (`stdlib.qwen35.tile.*`).
pub const QWEN35_TILE_HIP_HEX: &str = include_str!("../fixtures/catena-models/qwen35_tile_hip.hex");

/// `fixtures/kernels/qwen35_quantized_group_delta.hex`: NOT a catena-models file. A `u64`
/// fixed-point kernel written for dsig after catena-models' `qwen35_group_projection.hex` and
/// `qwen35_register_delta.hex`, compiled by upstream catena-lang like any other source.
pub const QWEN35_QUANTIZED_GROUP_DELTA_HEX: &str =
    include_str!("../fixtures/kernels/qwen35_quantized_group_delta.hex");

/// The vendored files with their upstream paths and SHA-256 digests (hex).
pub const VENDORED: &[(&str, &str, &str)] = &[
    (
        "src/catena/memory.hex",
        MEMORY_HEX,
        "f64d0d4c885ab9257b046ac46f24bbe981bb5f3707ebf830636342f7631aad6c",
    ),
    (
        "src/catena/numeric.hex",
        NUMERIC_HEX,
        "9358ac72b8753f0215eb05c6a74997106879502a22694744ccf330f4d5919a1c",
    ),
    (
        "src/catena/qwen35_tile.hex",
        QWEN35_TILE_HEX,
        "097012b7cec81b2934584ed4ef02360444c23f8c9f1abecd9df254a3e368c005",
    ),
    (
        "src/catena/qwen35_tile_hip.hex",
        QWEN35_TILE_HIP_HEX,
        "3385c3525c37f7c47901384c525887fb7fea9b0ae308541123cc48bf79670901",
    ),
];

/// Upstream core stdlib (catena-lang `stdlib::core_sources`) followed by `extra`.
pub fn with_core_stdlib<'a>(extra: &[&'a str]) -> Vec<&'a str> {
    let mut all: Vec<&'a str> = catena_lang::stdlib::core_sources().collect();
    all.extend_from_slice(extra);
    all
}

/// The sources catena-models compiles the Qwen3.5 HIP tile from (`catena.rs::program_sources`
/// with `GpuDialect::Hip`): core stdlib, `memory.hex`, `numeric.hex`, the shared tile file and
/// the HIP tile file.
pub fn qwen35_tile_hip() -> Vec<&'static str> {
    with_core_stdlib(&[
        MEMORY_HEX,
        NUMERIC_HEX,
        QWEN35_TILE_HEX,
        QWEN35_TILE_HIP_HEX,
    ])
}
