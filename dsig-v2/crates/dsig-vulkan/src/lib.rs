//! `dsig-vulkan`: a zero-external-dependency Vulkan compute runtime (dynamic loader FFI for
//! Unix and Windows) with a persistent VRAM buffer pool, cached device CRS/tables, zero-copy
//! little-endian host transfers, and GPU kernels that reproduce dsig-v2 prover work bit for bit:
//!
//! * [`keccak`]: batched `Keccak-p[1600]` traces (natural per-round states and VRAM-resident
//!   bitsliced 64-instance block layout for the binary-field Keccak GKR prover);
//! * [`keccak_gkr`]: the Keccak GKR prover's passes over its whole trace (the skip grid's product
//!   and mixed sums as one GF(2) bit-matrix product, and the layer table) on a VRAM-resident
//!   trace, attached to `dsig_keccak_gkr` as its `KeccakGkrAccelerator`;
//! * [`lastproof`]: interleaved prime-field codes, SHA-256 caps and openings, and cells reductions.
//! * [`merkle`]: `TurboSHAKE256` 400-bit and 256-bit tree-salted/index-tweaked Merkle trees,
//!   including VRAM-resident [`merkle::GpuMerkleTree`] and [`merkle::GpuSaltedMerkleTree`] that
//!   download only the root/cap on commit and gather only deduplicated Octopus siblings on open;
//! * [`ring`]: batched `Ring71` (`Z_{p61}[X]/Phi_71(X)`) 144-slot CRT forward transforms and
//!   OuterLab71 tier-1 commitments backed by VRAM-cached [`ring::GpuCrs`];
//! * [`binpcs`]: Phase-F 48-byte addressed `BinMerkleTree`, `GF(2^64)` Möbius + Lin–Chung–Han
//!   additive Reed–Solomon coset encoder, VRAM-resident BaseFold lockstep sumcheck + codeword
//!   folding (`GF(2^64) -> GF(2^320)` & `GF(2^320) -> GF(2^320)`), and bit-exact GPU provers for
//!   `BinPcs`, `PrefixBinPcs` (transparent, hiding, and split DA/trace), and `UniformPlan` (`ZKU1`).
//! * [`tiles`]: tables longer than the largest storage buffer of the device, held in several, and
//!   the passes of `binpcs` over them;
//! * [`whir`]: batched GPU WHIR Reed–Solomon LDE, 50-byte non-ZK and ZK fiber Merkle commitments,
//!   and `Ext5` fiber folding.
//!
//! There is no silent CPU fallback: [`Device::open`] returns a typed [`VulkanError`] when no
//! loader or no suitable GPU exists, and the CPU reference implementations live in [`cpu`] as a
//! separate, explicit API.

#![deny(warnings)]

use std::cell::{Cell, OnceCell, RefCell};
use std::fmt;
use std::rc::Rc;

pub mod binpcs;
pub mod cpu;
pub mod field_bench;
mod ffi;
pub mod gf64_elim;
pub mod keccak;
pub mod keccak_gkr;
pub mod lastproof;
pub mod m61_gemm;
pub mod merkle;
pub mod pointer_link;
pub mod pow;
pub mod radix8;
pub mod ring;
pub mod service;
pub mod sidecar;
pub mod skip;
pub mod sumcheck;
pub mod tiles;
pub mod whir;
pub mod wiring;
pub mod zerocheck;
pub mod zoda;

pub use ffi::{Account, DeviceInfo, EngineMeter, SharedKey};
pub(crate) use ffi::DeviceCache;
use ffi::{Engine, KernelSpec, Op, RawBuffer};

/// Device bytes a buffer of `need` bytes takes on a device of `info` (its pool bucket): what a
/// phase's reservation counts for each buffer it will hold.
pub fn buffer_bytes(info: &DeviceInfo, need: u64) -> u64 {
    ffi::bucket_of(need, info.max_storage_buffer_range as u64)
}

/// Why the Vulkan runtime could not be used or a submission failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VulkanError {
    /// This platform has no supported Vulkan loader.
    UnsupportedPlatform(&'static str),
    /// No candidate loader library could be opened.
    LoaderUnavailable { tried: Vec<String> },
    /// A required entry point is missing.
    SymbolMissing(&'static str),
    /// No hardware GPU with `shaderInt64` and a compute queue (the reasons per device).
    NoSuitableDevice(String),
    /// A Vulkan call returned a non-success `VkResult`.
    Vk { op: &'static str, code: i32 },
    /// No memory type satisfies the request.
    NoMemoryType,
    /// A buffer or dispatch exceeds a device limit.
    TooLarge { bytes: u64, limit: u64 },
    /// A job records more dispatches than the descriptor pool holds.
    TooManyDispatches(usize),
    /// A transfer or fill falls outside its buffer.
    OutOfBounds,
    /// A dispatch was given the wrong number of buffers.
    BindingMismatch { expected: usize, got: usize },
    /// An allocation would take a prover phase past the device bytes it reserved (`estimate`,
    /// of which `used` are allocated): the phase's estimate is wrong. Outside every phase,
    /// `estimate` is the room the open phases leave.
    OverEstimate { phase: &'static str, estimate: u64, used: u64, need: u64 },
    /// A phase reserving `need` bytes can never be granted: `room` bytes of the `capacity` are
    /// free with no other phase open (the rest is resident outside every phase).
    NoRoom { phase: &'static str, need: u64, capacity: u64, room: u64 },
    /// The device refused an allocation that its budget had room for: `allocated` of
    /// `capacity` bytes were in use, so the driver holds more than the budget allows it.
    DeviceFull { phase: &'static str, estimate: u64, used: u64, need: u64, allocated: u64, capacity: u64 },
}

impl fmt::Display for VulkanError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedPlatform(why) => write!(f, "unsupported platform: {why}"),
            Self::LoaderUnavailable { tried } => write!(f, "no Vulkan loader could be loaded (tried {})", tried.join(", ")),
            Self::SymbolMissing(s) => write!(f, "Vulkan entry point {s} is missing"),
            Self::NoSuitableDevice(why) => write!(f, "no suitable Vulkan GPU: {why}"),
            Self::Vk { op, code } => write!(f, "{op} failed with VkResult {code}"),
            Self::NoMemoryType => write!(f, "no suitable Vulkan memory type"),
            Self::TooLarge { bytes, limit } => write!(f, "request of {bytes} exceeds device limit {limit}"),
            Self::TooManyDispatches(n) => write!(f, "job records {n} dispatches, more than the descriptor pool holds"),
            Self::OutOfBounds => write!(f, "transfer outside buffer bounds"),
            Self::BindingMismatch { expected, got } => write!(f, "kernel expects {expected} buffers, got {got}"),
            Self::OverEstimate { phase, estimate, used, need } => {
                write!(f, "{phase}: {need} more device bytes would pass its reservation of {estimate} ({used} in use)")
            }
            Self::NoRoom { phase, need, capacity, room } => {
                write!(f, "{phase} reserves {need} device bytes, more than the {room} of {capacity} free with no other phase open")
            }
            Self::DeviceFull { phase, estimate, used, need, allocated, capacity } => write!(
                f,
                "{phase}: the device refused {need} bytes (reservation {estimate}, {used} in use) with {allocated} of {capacity} allocated"
            ),
        }
    }
}

impl std::error::Error for VulkanError {}

/// Errors of the kernel APIs (GPU and CPU paths alike).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Error {
    Vulkan(VulkanError),
    /// An input word is not a canonical field element (`>= p`): `count` offending words, the
    /// lowest at word `index`.
    NonCanonical { index: usize, count: usize },
    /// An input has the wrong shape (length, power of two, variable count).
    Shape(String),
    /// The request is outside what the kernels implement.
    Unsupported(&'static str),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Vulkan(e) => write!(f, "{e}"),
            Self::NonCanonical { index, count } => write!(f, "{count} non-canonical field element(s), first at word {index}"),
            Self::Shape(s) => write!(f, "bad input shape: {s}"),
            Self::Unsupported(s) => write!(f, "unsupported: {s}"),
        }
    }
}

impl std::error::Error for Error {}

impl From<VulkanError> for Error {
    fn from(e: VulkanError) -> Self {
        Self::Vulkan(e)
    }
}

/// The compute kernels, in pipeline order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kernel {
    KeccakTrace = 0,
    MerkleLeaf = 1,
    MerkleNode = 2,
    KeccakGkrGrid = 3,
    RingNtt = 4,
    OuterLab71DecomposeNtt = 5,
    OuterLab71Ajtai = 6,
    WhirLde = 7,
    WhirFold = 8,
    SaltedMerkleLeaf = 9,
    SaltedMerkleNode = 10,
    Radix8AjtaiPacked = 11,
    Radix8AjtaiWmma = 12,
    SlabSumcheck = 13,
    SlabSumcatsBitsliced = 14,
    M61Gemm = 15,
    BinMerkleLeaf = 16,
    BinMerkleNode = 17,
    BinPcsMobius = 18,
    BinPcsLchFft = 19,
    BinPcsCodeFold = 20,
    BinPcsLaneW = 21,
    BinPcsSumcheck = 22,
    TurboShakePowGrind = 23,
    Gf64PanelElim = 24,
    PointerLinkRow = 25,
    KeccakGkrScale = 26,
    KeccakGkrReduce = 27,
    KeccakGkrLut = 28,
    KeccakGkrTable = 29,
    BinPcsFirstStage = 30,
    KeccakGkrTail = 31,
    KeccakGkrFold = 32,
    KeccakGkrLinear = 33,
    SlabWordValues = 34,
    SlabZerocheck = 35,
    SkipProducts = 36,
    SlabClaimWeights = 37,
    BinextMulBitsliced = 38,
    BinextMulTable = 39,
    BinextMulShared = 40,
    ArxOperands = 41,
    SidecarFpOpsFp25519 = 42,
    SidecarEcfftLayerFp25519 = 43,
    SidecarLeafFp25519 = 44,
    SidecarNode = 45,
    SidecarGkrWeightsFp25519 = 46,
    SidecarGkrPhaseFp25519 = 47,
    SidecarGkrFoldFp25519 = 48,
    SidecarEcfftPointsFp25519 = 49,
    SidecarEcfftPsiFp25519 = 50,
    SidecarGkrEvalFp25519 = 51,
    SidecarFpOpsBls381 = 52,
    SidecarEcfftLayerBls381 = 53,
    SidecarLeafBls381 = 54,
    SidecarGkrWeightsBls381 = 55,
    SidecarGkrPhaseBls381 = 56,
    SidecarGkrFoldBls381 = 57,
    SidecarGkrEvalBls381 = 58,
    SidecarEcfftPointsBls381 = 59,
    SidecarEcfftPsiBls381 = 60,
    SidecarEcfftTileFp25519 = 61,
    SidecarEcfftTileBls381 = 62,
    SidecarFormTermFp25519 = 63,
    SidecarFormTermBls381 = 64,
    BinPcsLchFftGlobal = 65,
    SidecarXof = 66,
    SidecarEcfftRadix8Fp25519 = 67,
    SidecarEcfftRadix8Bls381 = 68,
    WiringEntries = 69,
    SidecarGkrCombineFp25519 = 70,
    SidecarGkrCombineBls381 = 71,
    SidecarAxpyFp25519 = 72,
    SidecarAxpyBls381 = 73,
    WordBitSums = 74,
    SlabFoldSlots = 75,
    ArxRun = 76,
    BinPcsMobius192 = 77,
    BinPcsCodeFold192 = 78,
    BinPcsLaneW192 = 79,
    BinPcsSumcheck192 = 80,
    BinPcsFirstStage192 = 81,
    DuplexRound = 82,
    DuplexRound192 = 83,
    BinPcsCodeOrder = 84,
    WordLaneRows = 85,
    ZodaTranspose = 86,
    OuterLab71BitsNtt = 87,
    SlabSumcheck192 = 88,
    SlabWordValues192 = 89,
    SlabClaimWeights192 = 90,
    SlabZerocheck192 = 91,
    WordBitSums192 = 92,
    PointerLinkRow192 = 93,
    SlabFoldSlots192 = 94,
    BinMerkleLeafKeccak = 95,
    BinMerkleNodeKeccak = 96,
    KeccakGkrScale192 = 97,
    KeccakGkrGrid192 = 98,
    KeccakGkrLut192 = 99,
    KeccakGkrTable192 = 100,
    KeccakGkrTail192 = 101,
    KeccakGkrFold192 = 102,
    BinPcsTilePair = 103,
    LastTransform = 104,
    LastHash = 105,
    LastSum = 106,
    LastCells = 107,
    LastHashedR0 = 108,
    LastHashedRound = 109,
    LastHashedFold = 110,
}

/// A kernel written for both challenge fields (its source includes `shaders/include/bx_width.glsl`
/// and compiles to one module a field): [`Self::at`] is its [`Kernel`] at `E`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Wide {
    BinPcsMobius,
    BinPcsCodeFold,
    BinPcsLaneW,
    BinPcsSumcheck,
    BinPcsFirstStage,
    DuplexRound,
    SlabSumcheck,
    SlabWordValues,
    SlabClaimWeights,
    SlabZerocheck,
    WordBitSums,
    PointerLinkRow,
    SlabFoldSlots,
    KeccakGkrScale,
    KeccakGkrGrid,
    KeccakGkrLut,
    KeccakGkrTable,
    KeccakGkrTail,
    KeccakGkrFold,
}

impl Wide {
    /// The module of this kernel compiled for `E` (`GF(2^320)` or `GF(2^192)`).
    pub(crate) fn at<E: dsig_binfield::ChallengeField>(self) -> Kernel {
        let narrow = match E::WORDS {
            5 => false,
            3 => true,
            w => unreachable!("a challenge field of {w} words"),
        };
        match (self, narrow) {
            (Self::BinPcsMobius, false) => Kernel::BinPcsMobius,
            (Self::BinPcsMobius, true) => Kernel::BinPcsMobius192,
            (Self::BinPcsCodeFold, false) => Kernel::BinPcsCodeFold,
            (Self::BinPcsCodeFold, true) => Kernel::BinPcsCodeFold192,
            (Self::BinPcsLaneW, false) => Kernel::BinPcsLaneW,
            (Self::BinPcsLaneW, true) => Kernel::BinPcsLaneW192,
            (Self::BinPcsSumcheck, false) => Kernel::BinPcsSumcheck,
            (Self::BinPcsSumcheck, true) => Kernel::BinPcsSumcheck192,
            (Self::BinPcsFirstStage, false) => Kernel::BinPcsFirstStage,
            (Self::BinPcsFirstStage, true) => Kernel::BinPcsFirstStage192,
            (Self::DuplexRound, false) => Kernel::DuplexRound,
            (Self::DuplexRound, true) => Kernel::DuplexRound192,
            (Self::SlabSumcheck, false) => Kernel::SlabSumcheck,
            (Self::SlabSumcheck, true) => Kernel::SlabSumcheck192,
            (Self::SlabWordValues, false) => Kernel::SlabWordValues,
            (Self::SlabWordValues, true) => Kernel::SlabWordValues192,
            (Self::SlabClaimWeights, false) => Kernel::SlabClaimWeights,
            (Self::SlabClaimWeights, true) => Kernel::SlabClaimWeights192,
            (Self::SlabZerocheck, false) => Kernel::SlabZerocheck,
            (Self::SlabZerocheck, true) => Kernel::SlabZerocheck192,
            (Self::WordBitSums, false) => Kernel::WordBitSums,
            (Self::WordBitSums, true) => Kernel::WordBitSums192,
            (Self::PointerLinkRow, false) => Kernel::PointerLinkRow,
            (Self::PointerLinkRow, true) => Kernel::PointerLinkRow192,
            (Self::SlabFoldSlots, false) => Kernel::SlabFoldSlots,
            (Self::SlabFoldSlots, true) => Kernel::SlabFoldSlots192,
            (Self::KeccakGkrScale, false) => Kernel::KeccakGkrScale,
            (Self::KeccakGkrScale, true) => Kernel::KeccakGkrScale192,
            (Self::KeccakGkrGrid, false) => Kernel::KeccakGkrGrid,
            (Self::KeccakGkrGrid, true) => Kernel::KeccakGkrGrid192,
            (Self::KeccakGkrLut, false) => Kernel::KeccakGkrLut,
            (Self::KeccakGkrLut, true) => Kernel::KeccakGkrLut192,
            (Self::KeccakGkrTable, false) => Kernel::KeccakGkrTable,
            (Self::KeccakGkrTable, true) => Kernel::KeccakGkrTable192,
            (Self::KeccakGkrTail, false) => Kernel::KeccakGkrTail,
            (Self::KeccakGkrTail, true) => Kernel::KeccakGkrTail192,
            (Self::KeccakGkrFold, false) => Kernel::KeccakGkrFold,
            (Self::KeccakGkrFold, true) => Kernel::KeccakGkrFold192,
        }
    }
}

/// The SPIR-V module that `build.rs` compiles under this name in `OUT_DIR`.
macro_rules! spirv {
    ($name:literal) => {
        include_bytes!(concat!(env!("OUT_DIR"), "/shaders/", $name, ".spv"))
    };
}

/// `(SPIR-V, storage-buffer bindings, required subgroup size, requires subgroup32, requires KHR_coopmat int8)`
/// per [`Kernel`], compiled by `build.rs`.
const KERNELS: [(&[u8], usize, Option<u32>, bool, bool); 111] = [
    (spirv!("keccak_trace"), 3, None, false, false),
    (spirv!("merkle_leaf"), 2, None, false, false),
    (spirv!("merkle_node"), 1, None, false, false),
    // Both grid variants use 81 × 12 invocations and workgroup barriers, with no subgroup operations.
    (spirv!("keccak_gkr_grid"), 4, None, false, false),
    (spirv!("ring_ntt"), 4, None, false, false),
    (spirv!("outerlab_decompose_ntt"), 4, None, false, false),
    (spirv!("outerlab_ajtai"), 3, None, false, false),
    (spirv!("whir_lde"), 3, None, false, false),
    (spirv!("whir_fold"), 4, None, false, false),
    (spirv!("salted_merkle_leaf"), 2, None, false, false),
    (spirv!("salted_merkle_node"), 1, None, false, false),
    (spirv!("radix8_ajtai_packed"), 3, None, false, false),
    (spirv!("radix8_ajtai_wmma"), 3, Some(32), true, true),
    (spirv!("slab_sumcheck"), 5, Some(32), true, false),
    (spirv!("slab_sumcats_bitsliced"), 5, Some(32), true, false),
    (spirv!("m61_gemm"), 5, None, false, false),
    (spirv!("bin_merkle_leaf"), 2, None, false, false),
    (spirv!("bin_merkle_node"), 2, None, false, false),
    (spirv!("binpcs_mobius"), 3, None, false, false),
    (spirv!("binpcs_lch_fft"), 3, Some(32), true, false),
    (spirv!("binpcs_code_fold"), 4, Some(32), true, false),
    (spirv!("binpcs_lane_w"), 5, Some(32), true, false),
    (spirv!("binpcs_sumcheck"), 6, Some(32), true, false),
    (spirv!("turboshake_pow_grind"), 2, None, false, false),
    (spirv!("gf64_panel_elim"), 3, None, false, false),
    (spirv!("pointer_link_row"), 5, Some(32), true, false),
    (spirv!("keccak_gkr_scale"), 3, None, false, false),
    (spirv!("keccak_gkr_reduce"), 2, None, false, false),
    (spirv!("keccak_gkr_lut"), 2, None, false, false),
    (spirv!("keccak_gkr_table"), 3, None, false, false),
    (spirv!("binpcs_first_stage"), 4, Some(32), true, false),
    (spirv!("keccak_gkr_tail"), 4, Some(32), true, false),
    (spirv!("keccak_gkr_fold"), 3, None, false, false),
    (spirv!("keccak_gkr_linear"), 3, None, false, false),
    (spirv!("slab_word_values"), 3, None, false, false),
    (spirv!("slab_zerocheck"), 4, Some(32), true, false),
    (spirv!("skip_products"), 4, Some(32), true, false),
    (spirv!("slab_claim_weights"), 4, Some(32), true, false),
    (spirv!("binext_mul_bench_bitsliced"), 3, Some(32), true, false),
    (spirv!("binext_mul_bench_table"), 3, None, false, false),
    (spirv!("binext_mul_bench_shared"), 3, None, false, false),
    (spirv!("arx_operands"), 4, None, false, false),
    (spirv!("sidecar_fp_ops_fp25519"), 3, None, false, false),
    (spirv!("sidecar_ecfft_layer_fp25519"), 5, None, false, false),
    (spirv!("sidecar_leaf_fp25519"), 4, None, false, false),
    (spirv!("sidecar_node"), 1, None, false, false),
    (spirv!("sidecar_gkr_weights_fp25519"), 2, None, false, false),
    (spirv!("sidecar_gkr_phase_fp25519"), 7, None, false, false),
    (spirv!("sidecar_gkr_fold_fp25519"), 6, None, false, false),
    (spirv!("sidecar_ecfft_points_fp25519"), 5, None, false, false),
    (spirv!("sidecar_ecfft_psi_fp25519"), 5, None, false, false),
    (spirv!("sidecar_gkr_eval_fp25519"), 6, None, false, false),
    (spirv!("sidecar_fp_ops_bls381"), 3, None, false, false),
    (spirv!("sidecar_ecfft_layer_bls381"), 5, None, false, false),
    (spirv!("sidecar_leaf_bls381"), 4, None, false, false),
    (spirv!("sidecar_gkr_weights_bls381"), 2, None, false, false),
    (spirv!("sidecar_gkr_phase_bls381"), 7, None, false, false),
    (spirv!("sidecar_gkr_fold_bls381"), 6, None, false, false),
    (spirv!("sidecar_gkr_eval_bls381"), 6, None, false, false),
    (spirv!("sidecar_ecfft_points_bls381"), 5, None, false, false),
    (spirv!("sidecar_ecfft_psi_bls381"), 5, None, false, false),
    (spirv!("sidecar_ecfft_tile_fp25519"), 5, None, false, false),
    (spirv!("sidecar_ecfft_tile_bls381"), 5, None, false, false),
    (spirv!("sidecar_form_term_fp25519"), 3, None, false, false),
    (spirv!("sidecar_form_term_bls381"), 3, None, false, false),
    (spirv!("binpcs_lch_fft_global"), 3, Some(32), true, false),
    (spirv!("sidecar_xof"), 3, None, false, false),
    (spirv!("sidecar_ecfft_radix8_fp25519"), 5, None, false, false),
    (spirv!("sidecar_ecfft_radix8_bls381"), 5, None, false, false),
    (spirv!("wiring_entries"), 4, None, false, false),
    (spirv!("sidecar_gkr_combine_fp25519"), 3, None, false, false),
    (spirv!("sidecar_gkr_combine_bls381"), 3, None, false, false),
    (spirv!("sidecar_axpy_fp25519"), 3, None, false, false),
    (spirv!("sidecar_axpy_bls381"), 3, None, false, false),
    (spirv!("word_bit_sums"), 3, Some(32), true, false),
    (spirv!("slab_fold_slots"), 3, None, false, false),
    (spirv!("arx_run"), 6, None, false, false),
    (spirv!("binpcs_mobius_192"), 3, None, false, false),
    (spirv!("binpcs_code_fold_192"), 4, Some(32), true, false),
    (spirv!("binpcs_lane_w_192"), 5, Some(32), true, false),
    (spirv!("binpcs_sumcheck_192"), 6, Some(32), true, false),
    (spirv!("binpcs_first_stage_192"), 4, Some(32), true, false),
    (spirv!("duplex_round"), 4, None, false, false),
    (spirv!("duplex_round_192"), 4, None, false, false),
    (spirv!("binpcs_code_order"), 2, None, false, false),
    (spirv!("word_lane_rows"), 3, None, false, false),
    (spirv!("zoda_transpose"), 2, None, false, false),
    (spirv!("outerlab_bits_ntt"), 3, None, false, false),
    (spirv!("slab_sumcheck_192"), 5, Some(32), true, false),
    (spirv!("slab_word_values_192"), 3, None, false, false),
    (spirv!("slab_claim_weights_192"), 4, Some(32), true, false),
    (spirv!("slab_zerocheck_192"), 4, Some(32), true, false),
    (spirv!("word_bit_sums_192"), 3, Some(32), true, false),
    (spirv!("pointer_link_row_192"), 5, Some(32), true, false),
    (spirv!("slab_fold_slots_192"), 3, None, false, false),
    (spirv!("bin_merkle_leaf_keccak"), 2, None, false, false),
    (spirv!("bin_merkle_node_keccak"), 2, None, false, false),
    (spirv!("keccak_gkr_scale_192"), 3, None, false, false),
    (spirv!("keccak_gkr_grid_192"), 4, None, false, false),
    (spirv!("keccak_gkr_lut_192"), 2, None, false, false),
    (spirv!("keccak_gkr_table_192"), 3, None, false, false),
    (spirv!("keccak_gkr_tail_192"), 4, Some(32), true, false),
    (spirv!("keccak_gkr_fold_192"), 3, None, false, false),
    (spirv!("binpcs_tile_pair"), 2, None, false, false),
    (spirv!("last_transform"), 4, None, false, false),
    (spirv!("last_hash"), 3, None, false, false),
    (spirv!("last_sum"), 3, None, false, false),
    (spirv!("last_cells"), 3, None, false, false),
    (spirv!("last_hashed_r0"), 3, None, false, false),
    (spirv!("last_hashed_round"), 4, None, false, false),
    (spirv!("last_hashed_fold"), 3, None, false, false),
];

pub(crate) fn spirv_words(bytes: &[u8]) -> Vec<u32> {
    assert!(bytes.len().is_multiple_of(4) && bytes.len().ge(&20), "SPIR-V module is word-aligned");
    let words: Vec<u32> = bytes.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
    assert_eq!(words[0], 0x0723_0203, "SPIR-V magic");
    words
}

/// Host<->device traffic of a [`Device`] since it opened: every upload, download and gathered
/// download of its jobs, and how many jobs (one submission each) carried them.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct TransferStats {
    pub jobs: u64,
    pub uploads: u64,
    pub upload_bytes: u64,
    pub downloads: u64,
    pub download_bytes: u64,
}

impl TransferStats {
    /// The traffic between `earlier` and `self`.
    pub fn since(&self, earlier: &Self) -> Self {
        Self {
            jobs: self.jobs - earlier.jobs,
            uploads: self.uploads - earlier.uploads,
            upload_bytes: self.upload_bytes - earlier.upload_bytes,
            downloads: self.downloads - earlier.downloads,
            download_bytes: self.download_bytes - earlier.download_bytes,
        }
    }
}

fn traffic_trace() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| std::env::var_os("DSIG_VK_TRAFFIC").is_some_and(|v| v != "0"))
}

unsafe extern "C" {
    fn atexit(f: extern "C" fn()) -> i32;
}

/// `DSIG_VK_JOBS`: every job the host waited on, by the line that ran it, over the process: count,
/// wall and timed kernel milliseconds, bytes up and down; printed to stderr at exit, the lines with
/// the most wall time first. Where the host waits on the device, and how often.
type JobTable = std::collections::BTreeMap<(&'static str, u32), [f64; 5]>;
static JOBS: std::sync::Mutex<Option<JobTable>> = std::sync::Mutex::new(None);
/// Under `DSIG_VK_JOBS`, the calls a prover thread waited on the GPU service for, by calling line:
/// count and wall milliseconds from sending to the answer (queueing on the service included).
static CALLS: std::sync::Mutex<Option<JobTable>> = std::sync::Mutex::new(None);

/// Count one wait of a prover thread on the service under `DSIG_VK_JOBS`.
pub(crate) fn count_call(at: &'static std::panic::Location<'static>, t0: std::time::Instant) {
    let wall = t0.elapsed().as_secs_f64() * 1e3;
    let mut g = CALLS.lock().unwrap_or_else(|e| e.into_inner());
    let row = g.get_or_insert_with(JobTable::new).entry((at.file(), at.line())).or_insert([0.0; 5]);
    row[0] += 1.0;
    row[1] += wall;
}

pub(crate) fn jobs_table_on() -> bool {
    static ON: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ON.get_or_init(|| {
        let on = std::env::var_os("DSIG_VK_JOBS").is_some_and(|v| v != "0");
        if on {
            *JOBS.lock().unwrap_or_else(|e| e.into_inner()) = Some(JobTable::new());
            // SAFETY: registers a plain function with the C runtime once.
            unsafe { atexit(print_jobs) };
        }
        on
    })
}

extern "C" fn print_jobs() {
    use std::io::Write as _;
    let guard = JOBS.lock().unwrap_or_else(|e| e.into_inner());
    let Some(t) = guard.as_ref() else { return };
    let sum = |i: usize| t.values().map(|v| v[i]).sum::<f64>();
    let _ = writeln!(std::io::stderr().lock(), "[vk-jobs] {} jobs, {:.1} ms wall, {:.1} ms kernels, {} B up, {} B down", sum(0), sum(1), sum(2), sum(3), sum(4));
    let mut rows: Vec<_> = t.iter().collect();
    rows.sort_by(|a, b| b.1[1].total_cmp(&a.1[1]));
    for ((file, line), v) in rows {
        let _ = writeln!(
            std::io::stderr().lock(),
            "[vk-jobs] {:>7} jobs {:>10.2} ms wall {:>10.2} ms kernels {:>8.3} ms/job {:>12} B up {:>12} B down  {file}:{line}",
            v[0],
            v[1],
            v[2],
            v[1] / v[0],
            v[3],
            v[4]
        );
    }
    drop(guard);
    let guard = CALLS.lock().unwrap_or_else(|e| e.into_inner());
    let Some(t) = guard.as_ref() else { return };
    let _ = writeln!(std::io::stderr().lock(), "[vk-calls] {} waits on the service, {:.1} ms wall", t.values().map(|v| v[0]).sum::<f64>(), t.values().map(|v| v[1]).sum::<f64>());
    let mut rows: Vec<_> = t.iter().collect();
    rows.sort_by(|a, b| b.1[1].total_cmp(&a.1[1]));
    for ((file, line), v) in rows {
        let _ = writeln!(std::io::stderr().lock(), "[vk-calls] {:>7} waits {:>10.2} ms wall {:>8.3} ms/wait  {file}:{line}", v[0], v[1], v[1] / v[0]);
    }
}

/// An open GPU with its selected kernel pipelines and a persistent VRAM buffer pool.
/// Single-threaded: jobs are synchronous. [`service::GpuService`] owns one on its own thread and
/// serves provers on other threads.
pub struct Device {
    eng: Rc<Engine>,
    last_kernel_ns: Cell<Option<f64>>,
    transfers: Cell<TransferStats>,
    ntt_tables_buf: OnceCell<Buffer>,
    scratch_words: RefCell<Vec<u64>>,
}

/// A device-local storage buffer backed by [`Device`]'s persistent VRAM pool; returned to the
/// pool on drop. A buffer leaves the pool (eviction, oversize, or dropping the [`Device`]) only
/// after a device-side zero fill, and the host-visible staging bytes of every job are zeroed
/// once the job's results have been read; a buffer reused from the pool within this process
/// may still hold the previous job's contents.
pub struct Buffer {
    eng: Rc<Engine>,
    raw: RawBuffer,
}

impl Drop for Buffer {
    fn drop(&mut self) {
        self.eng.release_buffer(self.raw);
    }
}

impl Buffer {
    pub fn size(&self) -> u64 {
        self.raw.logical_size
    }

    pub fn capacity(&self) -> u64 {
        self.raw.size
    }

    /// The whole buffer as a binding.
    pub(crate) fn whole(&self) -> View<'_> {
        View { buffer: self, offset: 0, bytes: self.size() }
    }

    /// `bytes` of the buffer from byte `offset` (a multiple of 256) as a binding: a kernel's word 0
    /// is the word there.
    pub(crate) fn part(&self, offset: u64, bytes: u64) -> View<'_> {
        View { buffer: self, offset, bytes }
    }
}

/// What one binding of a [`Step::DispatchOn`] sees: a buffer, or a part of it.
#[derive(Clone, Copy)]
pub(crate) struct View<'a> {
    buffer: &'a Buffer,
    offset: u64,
    bytes: u64,
}

/// One step of a [`Device::run`] job.
pub(crate) enum Step<'a> {
    Upload(&'a Buffer, &'a [u8]),
    UploadAt(&'a Buffer, u64, &'a [u8]),
    Zero(&'a Buffer, u64),
    /// Zero `size` bytes of the buffer from byte `offset` (both multiples of 4).
    ZeroAt(&'a Buffer, u64, u64),
    Copy(&'a Buffer, u64, &'a Buffer, u64, u64),
    Dispatch(Kernel, Vec<&'a Buffer>, [u32; 4], u32),
    Dispatch8(Kernel, Vec<&'a Buffer>, [u32; 8], u32),
    /// [`Step::Dispatch8`] on parts of buffers.
    DispatchOn(Kernel, Vec<View<'a>>, [u32; 8], u32),
    Download(&'a Buffer, u64, u64),
    DownloadGather(&'a Buffer, &'a [u64], u64),
    TimerStart,
    TimerStop,
}

impl Device {
    /// Load the Vulkan loader and open the best hardware GPU with `shaderInt64`.
    pub fn open() -> Result<Self, VulkanError> {
        Self::open_inner(None, true, false)
    }

    /// Open just the last-proof pipelines, with their own small persistent
    /// cache. Other dispatches return an unavailable-pipeline error.
    pub fn open_lastproof() -> Result<Self, VulkanError> {
        Self::open_inner(None, true, true)
    }

    #[cfg(test)]
    fn open_with_cache_dir(cache_dir: Option<&std::path::Path>) -> Result<Self, VulkanError> {
        Self::open_inner(cache_dir, false, false)
    }

    fn open_inner(cache_dir: Option<&std::path::Path>, use_default_dir: bool, last_only: bool) -> Result<Self, VulkanError> {
        let words: Vec<(Vec<u32>, usize, Option<u32>, bool, bool)> = KERNELS
            .iter()
            .enumerate()
            .map(|(i, &(b, n, sg, rsg, cm))| {
                if last_only && !(Kernel::LastTransform as usize..=Kernel::LastHashedFold as usize).contains(&i) {
                    (vec![], 0, None, false, false)
                } else {
                    (spirv_words(b), n, sg, rsg, cm)
                }
            })
            .collect();
        let refs: Vec<KernelSpec<'_>> = words
            .iter()
            .map(|(w, n, sg, rsg, cm)| KernelSpec {
                words: w.as_slice(),
                bindings: *n,
                required_subgroup_size: *sg,
                requires_subgroup_size_32: *rsg,
                requires_coopmat_int8: *cm,
            })
            .collect();
        let eng = if use_default_dir {
            Engine::open(&refs)?
        } else {
            Engine::open_with_cache_dir(&refs, cache_dir)?
        };
        Ok(Self {
            eng: Rc::new(eng),
            last_kernel_ns: Cell::new(None),
            transfers: Cell::new(TransferStats::default()),
            ntt_tables_buf: OnceCell::new(),
            scratch_words: RefCell::new(Vec::new()),
        })
    }

    pub fn info(&self) -> &DeviceInfo {
        &self.eng.info
    }

    /// `(count, total_bytes)` of free device-local buffers currently cached in the VRAM pool.
    pub fn pool_stats(&self) -> (usize, u64) {
        self.eng.pool_stats()
    }

    /// Device time between the timer markers of the last kernel job (GPU timestamps), if the
    /// queue supports timestamps.
    pub fn last_kernel_ms(&self) -> Option<f64> {
        self.last_kernel_ns.get().map(|ns| ns / 1e6)
    }

    /// Host<->device traffic of every job run on this device so far.
    pub fn transfer_stats(&self) -> TransferStats {
        self.transfers.get()
    }

    /// Jobs, their wall time, the time the queue held them, and device-local memory, so far.
    pub fn meter(&self) -> EngineMeter {
        self.eng.meter()
    }

    /// Start [`EngineMeter::vram_peak`] over from the bytes allocated now.
    pub fn reset_vram_peak(&self) {
        self.eng.reset_vram_peak()
    }

    /// Ask `holder` for room whenever an allocation needs it, after the idle pool.
    pub(crate) fn add_cache(&self, holder: std::rc::Weak<dyn DeviceCache>) {
        self.eng.add_cache(holder)
    }

    /// Bytes of device memory the buffers may take together: the device-local heap less the
    /// driver's share.
    pub fn capacity(&self) -> u64 {
        self.eng.capacity()
    }

    /// Bytes a new account may reserve now: the capacity less the open accounts' estimates and
    /// what is resident outside them that no cache can give back.
    pub fn headroom(&self) -> u64 {
        self.eng.headroom()
    }

    /// Open an account reserving `estimate` bytes for `phase`; buffers acquired while it is
    /// current ([`Self::set_account`]) are charged to it, and none may take it past `estimate`.
    /// The caller checks [`Self::headroom`] first.
    pub fn open_account(&self, phase: &'static str, estimate: u64) -> u64 {
        self.eng.open_account(phase, estimate)
    }

    /// Close account `id`, returning its estimate and peak; its buffers still live stay resident.
    pub fn close_account(&self, id: u64) -> Option<Account> {
        self.eng.close_account(id)
    }

    /// Charge buffers acquired from now on to account `id` (0: none); returns the previous one.
    pub fn set_account(&self, id: u64) -> u64 {
        self.eng.set_account(id)
    }

    pub fn account(&self, id: u64) -> Option<Account> {
        self.eng.account(id)
    }

    /// Under `DSIG_VK_VRAM_TRACE`, close an interval of the current account: print its bytes now,
    /// the most since the last mark and each site's most in between.
    pub fn trace_mark(&self, label: &str) {
        self.eng.trace_mark(label)
    }

    /// Hold (`true`) or let go of shared object `key`, which its cache keeps while held.
    pub fn pin(&self, key: SharedKey, hold: bool) {
        self.eng.pin(key, hold)
    }

    pub(crate) fn is_pinned(&self, key: SharedKey) -> bool {
        self.eng.is_pinned(key)
    }

    /// Whether `b` is charged to an open account.
    pub(crate) fn charged_to_open(&self, b: &Buffer) -> bool {
        self.eng.charged_to_open(&b.raw)
    }

    #[track_caller]
    pub(crate) fn buffer(&self, bytes: u64) -> Result<Buffer, Error> {
        let raw = self.eng.acquire_buffer(bytes, core::panic::Location::caller(), false)?;
        Ok(Buffer { eng: self.eng.clone(), raw })
    }

    pub(crate) fn ntt_tables_buffer(&self) -> Result<&Buffer, Error> {
        if let Some(b) = self.ntt_tables_buf.get() {
            return Ok(b);
        }
        let tab = ring::ntt_tables();
        let bytes = words_as_bytes(&tab);
        let buf = self.buffer(bytes.len() as u64)?;
        self.run_with(&[Step::Upload(&buf, bytes)], |_| ())?;
        let _ = self.ntt_tables_buf.set(buf);
        Ok(self.ntt_tables_buf.get().expect("just initialized"))
    }

    /// Run `steps` as one submission and pass borrowed `HOST_CACHED` staging slices directly to `f`.
    /// `DSIG_VK_TRAFFIC=1` prints every job that moves at least 64 KiB, with its caller's line, its
    /// wall time (staging, transfers, kernels and the wipe) and its timed kernel time.
    #[track_caller]
    pub(crate) fn run_with<R>(&self, steps: &[Step<'_>], f: impl FnOnce(&[&[u8]]) -> R) -> Result<R, Error> {
        let before = self.transfers.get();
        let mut traffic = before;
        traffic.jobs += 1;
        for s in steps {
            match s {
                Step::Upload(_, data) | Step::UploadAt(_, _, data) => {
                    traffic.uploads += 1;
                    traffic.upload_bytes += data.len() as u64;
                }
                Step::Download(_, _, len) => {
                    traffic.downloads += 1;
                    traffic.download_bytes += len;
                }
                Step::DownloadGather(_, offsets, elem_len) => {
                    traffic.downloads += 1;
                    traffic.download_bytes += offsets.len() as u64 * elem_len;
                }
                _ => {}
            }
        }
        self.transfers.set(traffic);
        let moved = traffic.since(&before);
        let traced = (traffic_trace() && moved.upload_bytes + moved.download_bytes >= 1 << 16).then(std::time::Instant::now);
        let counted = jobs_table_on().then(std::time::Instant::now);
        let ops: Vec<Op<'_>> = steps
            .iter()
            .map(|s| match s {
                Step::Upload(b, data) => Op::Upload { dst: &b.raw, offset: 0, data },
                Step::UploadAt(b, offset, data) => Op::Upload { dst: &b.raw, offset: *offset, data },
                Step::Zero(b, size) => Op::Fill { dst: &b.raw, offset: 0, size: *size, value: 0 },
                Step::ZeroAt(b, offset, size) => Op::Fill { dst: &b.raw, offset: *offset, size: *size, value: 0 },
                Step::Copy(src, src_off, dst, dst_off, size) => Op::Copy {
                    src: &src.raw,
                    src_offset: *src_off,
                    dst: &dst.raw,
                    dst_offset: *dst_off,
                    size: *size,
                },
                Step::Dispatch(k, bufs, push, groups) => {
                    let mut p = [0u8; ffi::PUSH_BYTES];
                    for (i, w) in push.iter().enumerate() {
                        p[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
                    }
                    Op::Dispatch { kernel: *k as usize, buffers: bufs.iter().map(|b| (&b.raw, 0, b.size())).collect(), push: p, groups: *groups }
                }
                Step::Dispatch8(k, bufs, push, groups) => {
                    let mut p = [0u8; ffi::PUSH_BYTES];
                    for (i, w) in push.iter().enumerate() {
                        p[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
                    }
                    Op::Dispatch { kernel: *k as usize, buffers: bufs.iter().map(|b| (&b.raw, 0, b.size())).collect(), push: p, groups: *groups }
                }
                Step::DispatchOn(k, views, push, groups) => {
                    let mut p = [0u8; ffi::PUSH_BYTES];
                    for (i, w) in push.iter().enumerate() {
                        p[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
                    }
                    let buffers = views.iter().map(|v| (&v.buffer.raw, v.offset, v.bytes)).collect();
                    Op::Dispatch { kernel: *k as usize, buffers, push: p, groups: *groups }
                }
                Step::Download(b, offset, len) => Op::Download { src: &b.raw, offset: *offset, len: *len },
                Step::DownloadGather(b, offsets, elem_len) => Op::DownloadGather { src: &b.raw, offsets, elem_len: *elem_len },
                Step::TimerStart => Op::TimestampBegin,
                Step::TimerStop => Op::TimestampEnd,
            })
            .collect();
        let mut ts = None;
        let out = self.eng.run_with(&ops, |slices, kernel_ns| {
            ts = kernel_ns;
            f(slices)
        })?;
        if ts.is_some() {
            self.last_kernel_ns.set(ts);
        }
        if let Some(t0) = counted {
            let at = std::panic::Location::caller();
            let wall = t0.elapsed().as_secs_f64() * 1e3;
            let kernel = ts.map_or(0.0, |ns| ns / 1e6);
            let mut g = JOBS.lock().unwrap_or_else(|e| e.into_inner());
            if let Some(t) = g.as_mut() {
                let row = t.entry((at.file(), at.line())).or_insert([0.0; 5]);
                row[0] += 1.0;
                row[1] += wall;
                row[2] += kernel;
                row[3] += moved.upload_bytes as f64;
                row[4] += moved.download_bytes as f64;
            }
        }
        if let Some(t0) = traced {
            let at = std::panic::Location::caller();
            let wall = t0.elapsed().as_secs_f64() * 1e3;
            let kernel = ts.map_or(0.0, |ns| ns / 1e6);
            eprintln!(
                "[vk] up {:>11} B  down {:>11} B  {wall:8.2} ms wall {kernel:8.2} ms kernels  {}:{}",
                moved.upload_bytes,
                moved.download_bytes,
                at.file(),
                at.line()
            );
        }
        Ok(out)
    }

    pub(crate) fn with_fp_words<R>(&self, fps: &[dsig_field::fp::Fp], f: impl FnOnce(&[u64]) -> R) -> R {
        let mut scratch = self.scratch_words.borrow_mut();
        scratch.clear();
        scratch.extend(fps.iter().map(|x| x.value()));
        f(&scratch)
    }
}

/// Zero-copy view of `u32` words as little-endian bytes on little-endian targets.
#[cfg(target_endian = "little")]
#[inline(always)]
pub(crate) fn u32s_as_bytes(words: &[u32]) -> &[u8] {
    // SAFETY: `u32` has no padding, alignment >= 1, and target is little-endian.
    unsafe { core::slice::from_raw_parts(words.as_ptr().cast::<u8>(), core::mem::size_of_val(words)) }
}

/// Read little-endian bytes into `Vec<u32>`.
#[cfg(target_endian = "little")]
#[inline]
pub(crate) fn copy_bytes_to_u32s(bytes: &[u8]) -> Vec<u32> {
    assert!(bytes.len().is_multiple_of(4));
    let n = bytes.len() / 4;
    let mut out: Vec<u32> = Vec::with_capacity(n);
    if n > 0 {
        // SAFETY: `bytes` has `4 * n` initialized bytes and `out` has capacity `n`.
        unsafe {
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), out.as_mut_ptr().cast::<u8>(), bytes.len());
            out.set_len(n);
        }
    }
    out
}

/// Zero-copy view of `u64` words as little-endian bytes on little-endian targets.
#[cfg(target_endian = "little")]
#[inline(always)]
pub(crate) fn words_as_bytes(words: &[u64]) -> &[u8] {
    // SAFETY: `u64` has no padding, alignment >= 1, and target is little-endian.
    unsafe { core::slice::from_raw_parts(words.as_ptr().cast::<u8>(), core::mem::size_of_val(words)) }
}

/// Zero-copy view of `GF2_64` elements (`#[repr(transparent)]` over `u64`) as little-endian bytes.
#[cfg(target_endian = "little")]
#[inline(always)]
pub(crate) fn gf64s_as_bytes(elems: &[dsig_binfield::GF2_64]) -> &[u8] {
    const _: () = assert!(core::mem::size_of::<dsig_binfield::GF2_64>() == 8);
    // SAFETY: `GF2_64` is `#[repr(transparent)]` over `u64` with zero padding on little-endian.
    unsafe { core::slice::from_raw_parts(elems.as_ptr().cast::<u8>(), core::mem::size_of_val(elems)) }
}

/// Zero-copy view of `BinExt` elements (`#[repr(transparent)]` over `[GF2_64; 5]`) as little-endian bytes.
#[cfg(target_endian = "little")]
#[inline(always)]
pub(crate) fn binexts_as_bytes(elems: &[dsig_binfield::BinExt]) -> &[u8] {
    const _: () = assert!(core::mem::size_of::<dsig_binfield::BinExt>() == dsig_binfield::BIN_EXT_BYTES);
    // SAFETY: `BinExt` is `#[repr(transparent)]` over `[GF2_64; 5]` (40 contiguous bytes, zero padding).
    unsafe { core::slice::from_raw_parts(elems.as_ptr().cast::<u8>(), core::mem::size_of_val(elems)) }
}

/// Single-`memcpy` readback of little-endian bytes into `Vec<BinExt>`.
#[cfg(target_endian = "little")]
#[inline]
pub(crate) fn copy_bytes_to_binexts(bytes: &[u8]) -> Vec<dsig_binfield::BinExt> {
    assert!(bytes.len().is_multiple_of(dsig_binfield::BIN_EXT_BYTES));
    let n = bytes.len() / dsig_binfield::BIN_EXT_BYTES;
    let mut out: Vec<dsig_binfield::BinExt> = Vec::with_capacity(n);
    if n > 0 {
        // SAFETY: `BinExt` is `#[repr(transparent)]` over `[GF2_64; 5]` (40 initialized bytes each).
        unsafe {
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), out.as_mut_ptr().cast::<u8>(), bytes.len());
            out.set_len(n);
        }
    }
    out
}

/// Whether an element of `E` is exactly its `E::WORDS` limbs (`E::words` borrows them from the
/// element's first byte, and the element has no other bytes), so that a slice of elements is the
/// packed little-endian bytes the kernels of both fields read and write.
fn packed_limbs<E: dsig_binfield::ChallengeField>() -> bool {
    let x = E::ZERO;
    core::mem::size_of::<E>() == E::BYTES && x.words().len() == E::WORDS && core::ptr::addr_eq(x.words().as_ptr(), &x)
}

/// Zero-copy view of elements of a challenge field as their packed little-endian bytes.
#[cfg(target_endian = "little")]
#[inline]
pub(crate) fn exts_as_bytes<E: dsig_binfield::ChallengeField>(elems: &[E]) -> &[u8] {
    assert!(packed_limbs::<E>(), "an element of the challenge field is its limbs");
    // SAFETY: an element is `E::WORDS` contiguous `GF2_64` (`u64`) limbs and nothing else.
    unsafe { core::slice::from_raw_parts(elems.as_ptr().cast::<u8>(), core::mem::size_of_val(elems)) }
}

/// Single-`memcpy` readback of packed little-endian bytes into elements of a challenge field.
#[cfg(target_endian = "little")]
pub(crate) fn copy_bytes_to_exts<E: dsig_binfield::ChallengeField>(bytes: &[u8]) -> Vec<E> {
    assert!(packed_limbs::<E>(), "an element of the challenge field is its limbs");
    assert!(bytes.len().is_multiple_of(E::BYTES), "whole elements");
    let n = bytes.len() / E::BYTES;
    let mut out: Vec<E> = Vec::with_capacity(n);
    // SAFETY: an element is `E::WORDS` `u64` limbs, every bit pattern of which is an element.
    unsafe {
        core::ptr::copy_nonoverlapping(bytes.as_ptr(), out.as_mut_ptr().cast::<u8>(), bytes.len());
        out.set_len(n);
    }
    out
}

/// The elements of a challenge field in packed little-endian bytes (`E::BYTES` bytes each, its
/// limbs low first), as the kernels of both fields write them.
pub(crate) fn bytes_exts<E: dsig_binfield::ChallengeField>(bytes: &[u8]) -> Vec<E> {
    assert!(bytes.len().is_multiple_of(E::BYTES), "whole elements");
    bytes.chunks_exact(E::BYTES).map(E::from_bytes).collect()
}

/// Zero-copy view of `Keccak` states (`[u64; 25]`) as little-endian bytes on little-endian targets.
#[cfg(target_endian = "little")]
#[inline(always)]
pub(crate) fn states_as_bytes(states: &[dsig_field::keccak::State]) -> &[u8] {
    // SAFETY: `[u64; 25]` is contiguous `u64`s with no padding and target is little-endian.
    unsafe { core::slice::from_raw_parts(states.as_ptr().cast::<u8>(), core::mem::size_of_val(states)) }
}

/// Fast readback of little-endian bytes into `Vec<u64>`, parallelizing page faults and copies
/// across the persistent worker pool when the payload is multi-megabyte.
#[cfg(target_endian = "little")]
#[inline]
pub(crate) fn copy_bytes_to_words(bytes: &[u8]) -> Vec<u64> {
    assert!(bytes.len().is_multiple_of(8));
    let n = bytes.len() / 8;
    let mut out: Vec<u64> = Vec::with_capacity(n);
    if n == 0 {
        return out;
    }
    if n <= (1 << 20) {
        // SAFETY: `bytes` has `8 * n` valid initialized bytes and `out` has capacity `n`.
        unsafe {
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), out.as_mut_ptr().cast::<u8>(), bytes.len());
            out.set_len(n);
        }
    } else {
        dsig_field::par::for_each_chunk_mut(&mut out.spare_capacity_mut()[..n], 1 << 18, |off, chunk| {
            let byte_off = off * 8;
            let byte_len = chunk.len() * 8;
            // SAFETY: disjoint non-overlapping slices of `bytes` and `out`'s spare capacity.
            unsafe {
                core::ptr::copy_nonoverlapping(bytes.as_ptr().add(byte_off), chunk.as_mut_ptr().cast::<u8>(), byte_len);
            }
        });
        // SAFETY: `for_each_chunk_mut` initialized every slot in `0..n`.
        unsafe { out.set_len(n) };
    }
    out
}

/// Single-`memcpy` readback of little-endian bytes into `Vec<State>` (`[u64; 25]`).
#[cfg(target_endian = "little")]
#[inline]
pub(crate) fn copy_bytes_to_states(bytes: &[u8]) -> Vec<dsig_field::keccak::State> {
    assert!(bytes.len().is_multiple_of(200));
    let n = bytes.len() / 200;
    let mut out: Vec<dsig_field::keccak::State> = Vec::with_capacity(n);
    if n > 0 {
        // SAFETY: `State = [u64; 25]` is 200 contiguous initialized bytes on little-endian.
        unsafe {
            core::ptr::copy_nonoverlapping(bytes.as_ptr(), out.as_mut_ptr().cast::<u8>(), bytes.len());
            out.set_len(n);
        }
    }
    out
}

/// Read the `[count, first_index]` device validation flag of an Fp kernel.
pub(crate) fn check_err_flag(bytes: &[u8]) -> Result<(), Error> {
    let count = u32::from_le_bytes(bytes[0..4].try_into().unwrap()) as usize;
    let index = u32::from_le_bytes(bytes[4..8].try_into().unwrap()) as usize;
    if count == 0 { Ok(()) } else { Err(Error::NonCanonical { index, count }) }
}

/// Initial contents of the device validation flag.
pub(crate) const ERR_FLAG_INIT: [u8; 8] = [0, 0, 0, 0, 0xff, 0xff, 0xff, 0xff];

/// `ceil(n / 64)` workgroups.
pub(crate) fn groups64(n: usize) -> Result<u32, Error> {
    u32::try_from(n.div_ceil(64)).map_err(|_| Error::Shape(format!("{n} items exceed the dispatch range")))
}

pub(crate) fn to_u32(n: usize, what: &str) -> Result<u32, Error> {
    u32::try_from(n).map_err(|_| Error::Shape(format!("{what} = {n} exceeds u32")))
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Each module's storage buffers are bindings `0..n` of descriptor set 0 with `n` the count its
    /// `KERNELS` row declares (a pipeline's set layout is built from that count), and no kernel
    /// asks for more bindings than the runtime builds layouts for.
    #[test]
    fn embedded_spirv_modules_are_well_formed() {
        const OP_DECORATE: u32 = 71;
        const DECORATION_BINDING: u32 = 33;
        const DECORATION_DESCRIPTOR_SET: u32 = 34;
        for (kernel, (bytes, bindings, _, _, _)) in KERNELS.iter().enumerate() {
            let w = spirv_words(bytes);
            let mut found = Vec::new();
            let mut i = 5;
            while i < w.len() {
                let (count, op) = ((w[i] >> 16) as usize, w[i] & 0xffff);
                assert!(count > 0 && i + count <= w.len(), "kernel {kernel}: the instruction at word {i} leaves the module");
                if op == OP_DECORATE && count == 4 && w[i + 2] == DECORATION_BINDING {
                    found.push(w[i + 3] as usize);
                }
                if op == OP_DECORATE && count == 4 && w[i + 2] == DECORATION_DESCRIPTOR_SET {
                    assert_eq!(w[i + 3], 0, "kernel {kernel}: a buffer outside descriptor set 0");
                }
                i += count;
            }
            found.sort_unstable();
            assert_eq!(found, (0..*bindings).collect::<Vec<_>>(), "kernel {kernel}: its KERNELS row declares {bindings} bindings");
            assert!((1..=ffi::MAX_BINDINGS).contains(bindings), "kernel {kernel}: {bindings} bindings");
        }
    }

    /// One range makes the grid reduction a copy. Supply an extra workgroup
    /// of valid input and output so a padded group that runs would be visible.
    #[test]
    fn dispatch_grid_gpu_writes_the_second_row_and_skips_padding() {
        let dev = match Device::open() {
            Ok(dev) => dev,
            Err(e) if std::env::var_os("DSIG_VULKAN_REQUIRE_GPU").is_none() => {
                eprintln!("skipped: no Vulkan device ({e})");
                return;
            }
            Err(e) => panic!("dispatch grid needs a Vulkan device: {e}"),
        };
        const GROUPS: u32 = 65_537;
        const N: u32 = (GROUPS + 1) * 64;
        const BYTES: u64 = 4 * N as u64;
        let src = dev.buffer(BYTES).unwrap();
        let dst = dev.buffer(BYTES).unwrap();
        let tail = BYTES - 512;
        let steps = [
            Step::Zero(&src, BYTES),
            Step::Zero(&dst, BYTES),
            Step::UploadAt(&src, tail, &[0xab; 512]),
            Step::Dispatch(Kernel::KeccakGkrReduce, vec![&src, &dst], [N, 1, 0, 0], GROUPS),
            Step::Download(&dst, tail, 512),
        ];
        dev.run_with(&steps, |data| {
            assert_eq!(&data[0][..256], &[0xab; 256]);
            assert_eq!(&data[0][256..], &[0; 256]);
        }).unwrap();
    }

    #[test]
    fn open_reports_a_typed_error_or_a_device() {
        match Device::open() {
            Ok(d) => eprintln!("Vulkan device: {} ({})", d.info().name, d.info().device_type),
            Err(e) => {
                eprintln!("skipped: no Vulkan device ({e})");
                if cfg!(target_os = "macos") {
                    assert!(matches!(e, VulkanError::UnsupportedPlatform(_) | VulkanError::LoaderUnavailable { .. }));
                }
            }
        }
    }

    #[test]
    fn pipeline_cache_cold_then_warm_open() {
        let dir = std::env::temp_dir().join(format!("dsig-vk-warm-test-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);

        let t0 = std::time::Instant::now();
        let dev_cold = match Device::open_with_cache_dir(Some(&dir)) {
            Ok(d) => d,
            Err(e) => {
                let _ = std::fs::remove_dir_all(&dir);
                eprintln!("skipped: no Vulkan device ({e})");
                return;
            }
        };
        let cold_ms = t0.elapsed().as_secs_f64() * 1e3;
        drop(dev_cold);

        let cache_files: Vec<_> = std::fs::read_dir(&dir)
            .unwrap()
            .filter_map(|e| e.ok().map(|e| e.path()))
            .filter(|p| p.extension().is_some_and(|x| x == "vkcache"))
            .collect();
        assert_eq!(cache_files.len(), 1, "cold open must write one .vkcache file");
        let cache_file = &cache_files[0];
        let cache_bytes = std::fs::metadata(cache_file).unwrap().len();
        assert!(cache_bytes > 108, "pipeline cache file must hold non-empty driver data");

        let t1 = std::time::Instant::now();
        let dev_warm = Device::open_with_cache_dir(Some(&dir)).expect("warm open");
        let warm_ms = t1.elapsed().as_secs_f64() * 1e3;
        eprintln!(
            "[vk-cache] {} cold={cold_ms:.1} ms warm={warm_ms:.1} ms cache_bytes={cache_bytes}",
            dev_warm.info().name
        );

        // Verify a cached pipeline executes bit-identically to CPU.
        let input: Vec<u64> = (0..256).map(|i| (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ 0xa5a5_5a5a).collect();
        let gpu_out = dev_warm.binpcs_mobius_gf64(&input).expect("cached mobius pipeline");
        let mut cpu_out: Vec<dsig_binfield::GF2_64> = input.iter().map(|&w| dsig_binfield::GF2_64(w)).collect();
        dsig_binfield::poly::mobius_gf64(&mut cpu_out);
        assert_eq!(gpu_out, cpu_out);
        drop(dev_warm);

        // Corrupt the on-disk cache file and verify Engine::open_with_cache_dir recovers cleanly
        // (tested on one kernel so recovery stays fast even when driver compilation is cold).
        let one_words = spirv_words(KERNELS[Kernel::BinPcsMobius as usize].0);
        let one_spec = [KernelSpec {
            words: &one_words,
            bindings: KERNELS[Kernel::BinPcsMobius as usize].1,
            required_subgroup_size: KERNELS[Kernel::BinPcsMobius as usize].2,
            requires_subgroup_size_32: KERNELS[Kernel::BinPcsMobius as usize].3,
            requires_coopmat_int8: KERNELS[Kernel::BinPcsMobius as usize].4,
        }];
        let one_dir = dir.join("corrupt-recovery");
        let eng1 = Engine::open_with_cache_dir(&one_spec, Some(&one_dir)).expect("single-kernel cold open");
        drop(eng1);
        let one_cache = std::fs::read_dir(&one_dir)
            .unwrap()
            .filter_map(|e| e.ok().map(|e| e.path()))
            .find(|p| p.extension().is_some_and(|x| x == "vkcache"))
            .expect("single-kernel cache file written");
        let mut raw = std::fs::read(&one_cache).unwrap();
        let last = raw.len() - 1;
        raw[last] ^= 0xff;
        std::fs::write(&one_cache, &raw).unwrap();
        let eng2 = Engine::open_with_cache_dir(&one_spec, Some(&one_dir)).expect("recover from corrupt cache");
        drop(eng2);

        let _ = std::fs::remove_dir_all(&dir);
    }
}
