//! `dsig-vulkan`: a zero-external-dependency Vulkan compute runtime (raw `dlopen` FFI of
//! `libvulkan.so.1`) and GPU kernels that reproduce dsig-v2 prover work bit for bit:
//!
//! * [`keccak`]: batched `Keccak-p[1600]` traces (natural per-round states and the bitsliced
//!   64-instance block layout the binary-field Keccak GKR prover consumes);
//! * [`gkr`]: the first instance-variable round of the GKR main (`chi`) sumcheck over a full
//!   bitsliced layer table, with `GF(2^320)` arithmetic on the device;
//! * [`merkle`]: `TurboSHAKE256` 400-bit Merkle trees (leaf layer + every internal level);
//! * [`ring`]: batched width-64 negacyclic NTTs over `F_p[X]/(X^64 + 1)` and the Akita tier-1
//!   leaf commitment (balanced decomposition, NTT, Ajtai matrix accumulate).
//!
//! There is no silent CPU fallback: [`Device::open`] returns a typed [`VulkanError`] when no
//! loader or no suitable GPU exists, and the CPU reference implementations live in [`cpu`] as a
//! separate, explicit API.

#![deny(warnings)]

use std::cell::Cell;
use std::fmt;
use std::rc::Rc;

pub mod cpu;
mod ffi;
pub mod gkr;
pub mod keccak;
pub mod merkle;
pub mod ring;

pub use ffi::DeviceInfo;
use ffi::{Engine, Op, RawBuffer};

/// Why the Vulkan runtime could not be used or a submission failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum VulkanError {
    /// This platform has no supported Vulkan loader.
    UnsupportedPlatform(&'static str),
    /// No candidate loader library could be `dlopen`ed.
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
    GkrChiRound = 3,
    RingNtt = 4,
    AkitaDecomposeNtt = 5,
    AkitaAjtai = 6,
}

/// `(SPIR-V, storage-buffer bindings)` per [`Kernel`], compiled by `tools/regenerate_spirv.sh`.
const KERNELS: [(&[u8], usize); 7] = [
    (include_bytes!("../shaders/keccak_trace.spv"), 3),
    (include_bytes!("../shaders/merkle_leaf.spv"), 2),
    (include_bytes!("../shaders/merkle_node.spv"), 1),
    (include_bytes!("../shaders/gkr_chi_round.spv"), 3),
    (include_bytes!("../shaders/ring_ntt.spv"), 4),
    (include_bytes!("../shaders/akita_decompose_ntt.spv"), 4),
    (include_bytes!("../shaders/akita_ajtai.spv"), 3),
];

pub(crate) fn spirv_words(bytes: &[u8]) -> Vec<u32> {
    assert!(bytes.len().is_multiple_of(4) && bytes.len() >= 20, "SPIR-V module is word-aligned");
    let words: Vec<u32> = bytes.chunks_exact(4).map(|c| u32::from_le_bytes(c.try_into().unwrap())).collect();
    assert_eq!(words[0], 0x0723_0203, "SPIR-V magic");
    words
}

/// An open GPU with every kernel pipeline built. Single-threaded: jobs are synchronous.
pub struct Device {
    eng: Rc<Engine>,
    last_kernel_ns: Cell<Option<f64>>,
}

/// A device-local storage buffer, freed on drop.
pub struct Buffer {
    eng: Rc<Engine>,
    raw: RawBuffer,
}

impl Drop for Buffer {
    fn drop(&mut self) {
        self.eng.destroy_buffer(&self.raw);
    }
}

impl Buffer {
    pub fn size(&self) -> u64 {
        self.raw.size
    }
}

/// One step of a [`Device::run`] job.
pub(crate) enum Step<'a> {
    Upload(&'a Buffer, &'a [u8]),
    Zero(&'a Buffer, u64),
    Dispatch(Kernel, Vec<&'a Buffer>, [u32; 4], u32),
    Download(&'a Buffer, u64, u64),
    TimerStart,
    TimerStop,
}

impl Device {
    /// Load the Vulkan loader and open the best hardware GPU with `shaderInt64`.
    pub fn open() -> Result<Self, VulkanError> {
        let words: Vec<(Vec<u32>, usize)> = KERNELS.iter().map(|&(b, n)| (spirv_words(b), n)).collect();
        let refs: Vec<(&[u32], usize)> = words.iter().map(|(w, n)| (w.as_slice(), *n)).collect();
        let eng = Engine::open(&refs)?;
        Ok(Self { eng: Rc::new(eng), last_kernel_ns: Cell::new(None) })
    }

    pub fn info(&self) -> &DeviceInfo {
        &self.eng.info
    }

    /// Device time between the timer markers of the last kernel job (GPU timestamps), if the
    /// queue supports timestamps.
    pub fn last_kernel_ms(&self) -> Option<f64> {
        self.last_kernel_ns.get().map(|ns| ns / 1e6)
    }

    pub(crate) fn buffer(&self, bytes: u64) -> Result<Buffer, Error> {
        Ok(Buffer { eng: self.eng.clone(), raw: self.eng.create_buffer(bytes)? })
    }

    /// Run `steps` as one submission and return the downloads in order.
    pub(crate) fn run(&self, steps: &[Step<'_>]) -> Result<Vec<Vec<u8>>, Error> {
        let ops: Vec<Op<'_>> = steps
            .iter()
            .map(|s| match s {
                Step::Upload(b, data) => Op::Upload { dst: &b.raw, offset: 0, data },
                Step::Zero(b, size) => Op::Fill { dst: &b.raw, offset: 0, size: size.next_multiple_of(4), value: 0 },
                Step::Dispatch(k, bufs, push, groups) => {
                    let mut p = [0u8; ffi::PUSH_BYTES];
                    for (i, w) in push.iter().enumerate() {
                        p[4 * i..4 * i + 4].copy_from_slice(&w.to_le_bytes());
                    }
                    Op::Dispatch { kernel: *k as usize, buffers: bufs.iter().map(|b| &b.raw).collect(), push: p, groups: *groups }
                }
                Step::Download(b, offset, len) => Op::Download { src: &b.raw, offset: *offset, len: *len },
                Step::TimerStart => Op::TimestampBegin,
                Step::TimerStop => Op::TimestampEnd,
            })
            .collect();
        let out = self.eng.run(&ops)?;
        if out.kernel_ns.is_some() {
            self.last_kernel_ns.set(out.kernel_ns);
        }
        Ok(out.downloads)
    }
}

/// `u64` words as little-endian bytes.
pub(crate) fn words_to_bytes(words: &[u64]) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 * words.len());
    for w in words {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out
}

/// Little-endian bytes as `u64` words.
pub(crate) fn bytes_to_words(bytes: &[u8]) -> Vec<u64> {
    bytes.chunks_exact(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect()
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

    #[test]
    fn embedded_spirv_modules_are_well_formed() {
        for (bytes, bindings) in KERNELS {
            let w = spirv_words(bytes);
            assert!(w.len() > 100);
            assert!((1..=4).contains(&bindings));
        }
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
}
