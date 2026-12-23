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

/// [`with_core_stdlib`] with the matrix multiplication helpers (`gpu/matmul.hex`) as well.
pub fn with_full_stdlib<'a>(extra: &[&'a str]) -> Vec<&'a str> {
    let mut all: Vec<&'a str> = catena_lang::stdlib::sources().collect();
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

/// Build a right-nested Catena product type `({a ({b c} *)} *)` of `items`.
fn nested_product(items: &[String]) -> String {
    assert!(!items.is_empty());
    let mut it = items.iter().rev();
    let mut acc = it.next().unwrap().clone();
    for item in it {
        acc = format!("({{{item} {acc}}} *)");
    }
    acc
}

/// Keep only top-level `(theory ...)` and `(def ...)` declarations from `src`, stripping bare
/// kernel-body snippets (as used in `qwen3_tts.hex` and `qwen3_tts_codec.hex` where Rust splices
/// body fragments into generated launches). Normal `.hex` files are returned unchanged.
fn strip_top_level_snippets(src: &str) -> String {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    let mut kept_all = true;
    while i < bytes.len() {
        let b = bytes[i];
        if b == b'#' {
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if b == b'(' {
            let start = i;
            let mut depth = 0usize;
            while i < bytes.len() {
                match bytes[i] {
                    b'#' => {
                        while i < bytes.len() && bytes[i] != b'\n' {
                            i += 1;
                        }
                        continue;
                    }
                    b'(' => depth += 1,
                    b')' => {
                        depth -= 1;
                        if depth == 0 {
                            i += 1;
                            break;
                        }
                    }
                    _ => {}
                }
                i += 1;
            }
            let form = &src[start..i];
            let head = form[1..].trim_start();
            if head.starts_with("theory")
                || head.starts_with("def")
                || head.starts_with("extend")
            {
                out.push_str(form);
                out.push('\n');
            } else {
                kept_all = false;
            }
        } else {
            kept_all = false;
            i += 1;
        }
    }
    if kept_all { src.to_owned() } else { out }
}

/// Instantiate catena-models template placeholders (`@name@` and `{{KEY}}`) with concrete,
/// dimensionally consistent model parameters, and strip bare top-level snippet fragments so
/// templated `.hex` sources parse and compile through upstream `catena-lang`.
pub fn instantiate_template(src: &str) -> String {
    let mut out = src.to_owned();

    // 1. Flux transformer `@name@` constants (matching `catena-models/src/flux/graph.rs`).
    if out.contains('@') {
        let h: u64 = 3072;
        let ff: u64 = 12288;
        let heads: u64 = 24;
        let head_dim: u64 = 128;
        let text_seq: u64 = 512;
        for (name, val) in [
            ("hidden", h),
            ("twice-hidden", 2 * h),
            ("ff", ff),
            ("combined", h + ff),
            ("gate-offset", 5 * h),
            ("twice-ff", 2 * ff),
            ("qkv-ff", 3 * h + 2 * ff),
            ("text-count", text_seq * h),
            ("heads", heads),
            ("head-dim", head_dim),
            ("ff-mod-offset", 3 * h),
            ("qkv-offset", 3 * h),
        ] {
            out = out.replace(&format!("@{name}@"), &format!("(const.u64.0x{val:016X})"));
        }
    }

    // 2. `{{KEY}}` placeholders (Qwen3.5, LFM3, Whisper, Flux, OmniVoice, state_layout).
    if out.contains("{{") {
        // Non-numeric / structural placeholders first.
        out = out.replace("{{DTYPE}}", "bf16");
        out = out.replace("{{WIDE_TILE}}", "m64n64k32");
        out = out.replace(
            "{{VALUE_BODY}}",
            " ((const.u32.0x00000000 u32.bitcast-f32) [value.])",
        );
        out = out.replace("CONSTANT-NAME", "const0");
        if out.contains("{{WEIGHTS}}") {
            let ref_mem = "((cap.ref mem) val)".to_owned();
            let layer = nested_product(&vec![ref_mem; 11]);
            let weights = nested_product(&vec![layer; 2]);
            out = out.replace("{{WEIGHTS}}", &weights);
        }

        // Float bit patterns (32-bit hex).
        let scale_bits = (64.0f32).sqrt().recip().to_bits();
        let eps_bits = 1e-6f32.to_bits();
        let f32_params: &[(&str, u32)] = &[
            ("RMS_EPSILON_BITS", eps_bits),
            ("DELTA_SCALE_BITS", scale_bits),
            ("SCALE_BITS", scale_bits),
            ("ATTENTION_SCALE_BITS", scale_bits),
            ("HEAD_DIM_F32", 64.0f32.to_bits()),
            ("HEAD_F32", 64.0f32.to_bits()),
            ("HIDDEN_F32", 1024.0f32.to_bits()),
            ("VALUE_DIM_F32", 64.0f32.to_bits()),
        ];
        for &(key, bits) in f32_params {
            out = out.replace(&format!("{{{{{key}}}}}"), &format!("{bits:08X}"));
        }

        // Integer model parameters (context-sensitive width for `const.u32.0x` vs `const.u64.0x`).
        let int_params: &[(&str, u64)] = &[
            ("LAYERS", 2),
            ("HIDDEN_SIZE", 1024),
            ("PAD_HIDDEN_SIZE", 1024),
            ("HIDDEN_STAGES", 10),
            ("HIDDEN_PAIRS", 512),
            ("INTERMEDIATE_SIZE", 2048),
            ("INTERMEDIATE", 2048),
            ("INTERMEDIATE_PAIRS", 1024),
            ("SHARED_INTERMEDIATE", 1024),
            ("SHARED_SIZE", 1024),
            ("SHARED_PAIRS", 512),
            ("EXPERTS", 8),
            ("EXPERT_COUNT", 8),
            ("ROUTER_ROWS", 9),
            ("TOP_K", 2),
            ("QUERY_HEADS", 16),
            ("KV_HEADS", 4),
            ("QUERY_HEADS_PER_KV_HEAD", 4),
            ("HEADS_PER_KV", 4),
            ("HEAD_DIM", 64),
            ("HEAD_HALF_DIM", 32),
            ("PAD_HEAD_DIM", 64),
            ("HEAD_STAGES", 6),
            ("ROPE_DIM", 64),
            ("ROPE_HALF_DIM", 32),
            ("HEIGHT_END", 16),
            ("WIDTH_END", 16),
            ("QUERY_SIZE", 1024),
            ("DOUBLE_QUERY_SIZE", 2048),
            ("QUERY_PACKING", 2),
            ("FULL_PREP_HEADS", 20),
            ("KEY_VALUE_SIZE", 256),
            ("KV_LAYER_SIZE", 512),
            ("KV_STRIDE", 512),
            ("KEY_HEADS", 4),
            ("KEY_DIM", 64),
            ("KEY_SIZE", 256),
            ("VALUE_HEADS", 8),
            ("VALUE_DIM", 64),
            ("VALUE_SIZE", 512),
            ("VALUE_BLOCKS", 64),
            ("QKV_SIZE", 1024),
            ("CONV_KERNEL", 4),
            ("CONV_HEADS", 16),
            ("CONV_STATE_SIZE", 3072),
            ("RECURRENT_SIZE", 32768),
            ("SHADOW_SIZE", 65536),
            ("LINEAR_STRIDE", 35840),
            ("ACTIVE_SIZE", 4096),
            ("TOTAL_ACTIVE_SIZE", 5120),
            ("ACTIVE_WIDTH_PAIRS", 2560),
            ("ROUTER_F32", 65536),
            ("SHARED_ROUTER_F32", 65544),
            ("IDS_U64", 32784),
            ("PROBS_F32", 65576),
            ("ACTIVE_BF16", 131160),
            ("ACTIVE_PAIRS", 65580),
            ("SHARED_ACTIVE_PAIRS", 67628),
            ("DIM", 512),
            ("FF", 2048),
            ("HEADS", 8),
            ("SOURCE", 1500),
            ("CAPACITY", 448),
            ("COUNT", 1),
        ];
        for &(key, val) in int_params {
            let pat32 = format!("const.u32.0x{{{{{key}}}}}");
            if out.contains(&pat32) {
                out = out.replace(&pat32, &format!("const.u32.0x{:08X}", val as u32));
            }
            let pat = format!("{{{{{key}}}}}");
            if out.contains(&pat) {
                out = out.replace(&pat, &format!("{val:016X}"));
            }
        }
    }

    strip_top_level_snippets(&out)
}

/// Prepare `.hex` sources for metacat loading by instantiating any template placeholders
/// (`@name@`, `{{KEY}}`) and stripping bare top-level snippet fragments.
pub fn prepare_sources<'a>(texts: impl IntoIterator<Item = &'a str>) -> Vec<String> {
    texts.into_iter().map(instantiate_template).collect()
}
