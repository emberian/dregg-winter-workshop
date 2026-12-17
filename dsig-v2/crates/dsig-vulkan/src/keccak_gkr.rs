//! The Keccak GKR prover's passes over the whole trace on the GPU
//! ([`dsig_keccak_gkr::KeccakGkrAccelerator`]): the trace stays in VRAM, and each layer asks for
//! the sums over its skip grid (product sums and mixed points from one GF(2) bit-matrix product,
//! `keccak_gkr_scale` + `keccak_gkr_grid` + `keccak_gkr_reduce`) and for its table
//! (`keccak_gkr_lut` + `keccak_gkr_table`). The definitions are in [`dsig_keccak_gkr::accel`];
//! every value is a sum of the same field products the CPU forms, so a proof made inside
//! [`dsig_keccak_gkr::with_keccak_gkr_accelerator`] has the CPU proof's bytes.
//!
//! Attach [`GpuKeccakGkrAccelerator`] by scope; inside it a device error panics with its cause
//! (no quiet return to the CPU). The `*_checked` methods return typed errors instead.

use std::cell::Cell;
use std::rc::Rc;

use dsig_binfield::BinExt;
use dsig_field::keccak::State;
use dsig_field::keccak::bitsliced::{Block, maps};
use dsig_keccak_gkr::accel::{GRID_POINTS, MIN_INSTANCES};
use dsig_keccak_gkr::rmfe::{PRODUCT_BITS, clmul32, embed};
use dsig_keccak_gkr::{DeviceTrace, KeccakGkrAccelerator, Variant};

use crate::cpu::{STATE_BITS, trace_rounds};
use crate::keccak::GpuTrace;
use crate::{Buffer, Device, Error, Kernel, Step, binexts_as_bytes, copy_bytes_to_binexts, u32s_as_bytes};

/// Words of the constants buffer (`shaders/include/keccak_gkr.glsl`).
const CONST_WORDS: usize = 1536 + STATE_BITS;
/// `u32` words of the grid sums: 81 points, 47 coefficients, 10 words each.
const GRID_WORDS: usize = GRID_POINTS * PRODUCT_BITS * 10;
/// Largest number of group ranges the grid kernel splits a layer into (3 workgroups each).
const MAX_RANGES: usize = 80;

/// Read little-endian bytes into `BinExt`s, the copy spread over the worker threads (a layer's table
/// is 32 MiB at 2^17 permutations).
fn binexts_par(bytes: &[u8]) -> Vec<BinExt> {
    let n = bytes.len() / 40;
    let mut out: Vec<BinExt> = Vec::with_capacity(n);
    dsig_field::par::for_each_chunk_mut(&mut out.spare_capacity_mut()[..n], 1 << 14, |off, chunk| {
        // SAFETY: `BinExt` is `#[repr(transparent)]` over `[GF2_64; 5]`, 40 bytes with no padding
        // and no invalid patterns; the chunk is `40 * len` bytes of `out`'s spare capacity,
        // disjoint from `bytes`.
        unsafe {
            core::ptr::copy_nonoverlapping(bytes.as_ptr().add(40 * off), chunk.as_mut_ptr().cast::<u8>(), 40 * chunk.len());
        }
    });
    // SAFETY: the loop above wrote every element of `0..n`.
    unsafe { out.set_len(n) };
    out
}

fn constants() -> Vec<u32> {
    let mut c = Vec::with_capacity(CONST_WORDS);
    c.extend((0..256u16).map(embed));
    c.extend((0..256u16).map(|v| embed(v << 8)));
    let ones = embed(0xffff);
    for h in 0..2 {
        for v in 0..256u16 {
            let p = clmul32(ones, embed(v << (8 * h)));
            c.push(p as u32);
            c.push((p >> 32) as u32);
        }
    }
    c.extend(maps().rho_pi_src.iter().map(|&s| s as u32));
    debug_assert_eq!(c.len(), CONST_WORDS);
    c
}

/// Kernel time and calls of the Keccak GKR kernels.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct KeccakGkrGpuStats {
    pub traces: usize,
    pub grid_calls: usize,
    pub table_calls: usize,
    pub trace_kernel_ms: f64,
    /// The per-group weights (`keccak_gkr_scale`).
    pub scale_kernel_ms: f64,
    /// The bit-matrix product and its reduction (`keccak_gkr_grid`, `keccak_gkr_reduce`).
    pub grid_kernel_ms: f64,
    pub table_kernel_ms: f64,
}

/// The Keccak GKR accelerator on a Vulkan device.
#[derive(Clone)]
pub struct GpuKeccakGkrAccelerator {
    dev: Rc<Device>,
    consts: Rc<Buffer>,
    stats: Rc<Cell<KeccakGkrGpuStats>>,
}

impl GpuKeccakGkrAccelerator {
    /// Upload the kernels' constants to `dev`; `Unsupported` without compute subgroup size 32
    /// (the bitsliced weights kernel needs it).
    pub fn new(dev: Rc<Device>) -> Result<Self, Error> {
        if !dev.info().has_subgroup_size_control_32 {
            return Err(Error::Unsupported("VK_EXT_subgroup_size_control (compute subgroup size 32) not supported on this GPU"));
        }
        let words = constants();
        let bytes = u32s_as_bytes(&words);
        let consts = dev.buffer(bytes.len() as u64)?;
        dev.run_with(&[Step::Upload(&consts, bytes)], |_| ())?;
        Ok(Self { dev, consts: Rc::new(consts), stats: Rc::new(Cell::new(KeccakGkrGpuStats::default())) })
    }

    pub fn device(&self) -> &Rc<Device> {
        &self.dev
    }

    pub fn stats(&self) -> KeccakGkrGpuStats {
        self.stats.get()
    }

    fn record(&self, f: impl FnOnce(&mut KeccakGkrGpuStats, f64)) {
        let mut s = self.stats.get();
        f(&mut s, self.dev.last_kernel_ms().unwrap_or(0.0));
        self.stats.set(s);
    }

    /// The trace of `inputs` in VRAM (`Keccak24` or `TurboShake12`, at least
    /// [`MIN_INSTANCES`] permutations, a power of two).
    pub fn trace_checked(&self, variant: Variant, inputs: &[State]) -> Result<GpuKeccakTrace, Error> {
        let (rounds, _) = trace_rounds(variant)?;
        if inputs.len() < MIN_INSTANCES || !inputs.len().is_power_of_two() {
            return Err(Error::Shape(format!("{} permutations: the GKR kernels take a power of two from {MIN_INSTANCES}", inputs.len())));
        }
        let trace = self.dev.keccak_trace_resident(variant, inputs)?;
        self.record(|s, ms| {
            s.traces += 1;
            s.trace_kernel_ms += ms;
        });
        let groups = inputs.len() / MIN_INSTANCES;
        let ranges = groups.div_ceil(groups.div_ceil(groups.min(MAX_RANGES)));
        let dev = &self.dev;
        let bufs = LayerBuffers {
            weights: dev.buffer((STATE_BITS * 40) as u64)?,
            eq_hi: dev.buffer((groups * 40) as u64)?,
            scaled: dev.buffer((groups * STATE_BITS * 40) as u64)?,
            partial: dev.buffer((ranges * GRID_WORDS * 4) as u64)?,
            sums: dev.buffer((GRID_WORDS * 4) as u64)?,
            coef: dev.buffer((MIN_INSTANCES * 40) as u64)?,
            lut: dev.buffer(32 * 256 * 40)?,
            table: dev.buffer((groups * STATE_BITS * 40) as u64)?,
        };
        Ok(GpuKeccakTrace { accel: self.clone(), trace, layers: rounds + 1, bufs })
    }
}

/// A Keccak trace in VRAM with the GKR layer kernels.
pub struct GpuKeccakTrace {
    accel: GpuKeccakGkrAccelerator,
    trace: GpuTrace,
    layers: usize,
    bufs: LayerBuffers,
}

/// The layer kernels' buffers, made once per trace (every layer has the same shapes).
struct LayerBuffers {
    weights: Buffer,
    eq_hi: Buffer,
    /// `eq_hi[g] w[j]`, `groups * 1600` elements.
    scaled: Buffer,
    partial: Buffer,
    sums: Buffer,
    coef: Buffer,
    lut: Buffer,
    table: Buffer,
}

impl GpuKeccakTrace {
    fn groups(&self) -> usize {
        self.trace.count / MIN_INSTANCES
    }

    fn check_layer(&self, layer: usize) -> Result<(), Error> {
        if layer >= self.layers {
            return Err(Error::Shape(format!("layer {layer} of a trace with {} layers", self.layers)));
        }
        Ok(())
    }

    /// The bitsliced blocks of trace layer `layer`.
    pub fn layer_checked(&self, layer: usize) -> Result<Vec<Block>, Error> {
        self.check_layer(layer)?;
        let block_bytes = (STATE_BITS * 8) as u64;
        let offsets: Vec<u64> = (0..self.trace.blocks).map(|b| (b * self.layers + layer) as u64 * block_bytes).collect();
        self.accel.dev.run_with(&[Step::DownloadGather(&self.trace.buffer, &offsets, block_bytes)], |s| {
            let bytes = s[0];
            dsig_field::par::map_range(self.trace.blocks, 8, |b| {
                let mut blk = [0u64; STATE_BITS];
                for (w, c) in blk.iter_mut().zip(bytes[b * STATE_BITS * 8..(b + 1) * STATE_BITS * 8].chunks_exact(8)) {
                    *w = u64::from_le_bytes(c.try_into().expect("eight bytes"));
                }
                blk
            })
        })
    }

    /// `R[t][c]` of [`dsig_keccak_gkr::accel`] for trace layer `layer`.
    pub fn grid_sums_checked(&self, layer: usize, weights: &[BinExt], eq_hi: &[BinExt]) -> Result<Vec<[BinExt; PRODUCT_BITS]>, Error> {
        self.check_layer(layer)?;
        let groups = self.groups();
        if weights.len() != STATE_BITS || eq_hi.len() != groups {
            return Err(Error::Shape(format!(
                "{} weights (want {STATE_BITS}), {} group weights (want {groups})",
                weights.len(),
                eq_hi.len()
            )));
        }
        let dev = &self.accel.dev;
        let gpw = groups.div_ceil(groups.min(MAX_RANGES));
        let ranges = groups.div_ceil(gpw);
        let b = &self.bufs;
        let push = [self.layers as u32, layer as u32, crate::to_u32(groups, "groups")?, gpw as u32];
        let scale = [
            Step::Upload(&b.weights, binexts_as_bytes(weights)),
            Step::Upload(&b.eq_hi, binexts_as_bytes(eq_hi)),
            Step::TimerStart,
            Step::Dispatch(
                Kernel::KeccakGkrScale,
                vec![&b.weights, &b.eq_hi, &b.scaled],
                [crate::to_u32(groups * STATE_BITS, "weights")?, 0, 0, 0],
                crate::groups64(groups * STATE_BITS)?,
            ),
            Step::TimerStop,
        ];
        dev.run_with(&scale, |_| ())?;
        self.accel.record(|s, ms| s.scale_kernel_ms += ms);
        let steps = [
            Step::TimerStart,
            Step::Dispatch(Kernel::KeccakGkrGrid, vec![&self.trace.buffer, &b.scaled, &self.accel.consts, &b.partial], push, 3 * ranges as u32),
            Step::Dispatch(Kernel::KeccakGkrReduce, vec![&b.partial, &b.sums], [GRID_WORDS as u32, ranges as u32, 0, 0], crate::groups64(GRID_WORDS)?),
            Step::TimerStop,
            Step::Download(&b.sums, 0, (GRID_WORDS * 4) as u64),
        ];
        let flat = dev.run_with(&steps, |s| copy_bytes_to_binexts(s[0]))?;
        self.accel.record(|s, ms| {
            s.grid_calls += 1;
            s.grid_kernel_ms += ms;
        });
        Ok(flat.chunks_exact(PRODUCT_BITS).map(|c| c.try_into().expect("47 coefficients")).collect())
    }

    /// `T[g 1600 + j]` of [`dsig_keccak_gkr::accel`] for trace layer `layer` and `coef` (256).
    pub fn table_checked(&self, layer: usize, coef: &[BinExt]) -> Result<Vec<BinExt>, Error> {
        self.check_layer(layer)?;
        if coef.len() != MIN_INSTANCES {
            return Err(Error::Shape(format!("{} table coefficients (want {MIN_INSTANCES})", coef.len())));
        }
        let dev = &self.accel.dev;
        let groups = self.groups();
        let out_bytes = (groups * STATE_BITS * 40) as u64;
        let b = &self.bufs;
        let steps = [
            Step::Upload(&b.coef, binexts_as_bytes(coef)),
            Step::TimerStart,
            Step::Dispatch(Kernel::KeccakGkrLut, vec![&b.coef, &b.lut], [0; 4], crate::groups64(32 * 256 * 10)?),
            Step::Dispatch(
                Kernel::KeccakGkrTable,
                vec![&self.trace.buffer, &b.lut, &self.accel.consts, &b.table],
                [self.layers as u32, layer as u32, 0, 0],
                crate::to_u32(5 * groups, "workgroups")?,
            ),
            Step::TimerStop,
            Step::Download(&b.table, 0, out_bytes),
        ];
        let table = dev.run_with(&steps, |s| binexts_par(s[0]))?;
        self.accel.record(|s, ms| {
            s.table_calls += 1;
            s.table_kernel_ms += ms;
        });
        Ok(table)
    }
}

impl DeviceTrace for GpuKeccakTrace {
    fn layer(&self, layer: usize) -> Vec<Block> {
        self.layer_checked(layer).unwrap_or_else(|e| panic!("Vulkan Keccak trace download failed inside the GPU accelerator scope: {e}"))
    }

    fn grid_sums(&self, layer: usize, weights: &[BinExt], eq_hi: &[BinExt]) -> Vec<[BinExt; PRODUCT_BITS]> {
        self.grid_sums_checked(layer, weights, eq_hi)
            .unwrap_or_else(|e| panic!("Vulkan Keccak GKR grid sums failed inside the GPU accelerator scope: {e}"))
    }

    fn table(&self, layer: usize, coef: &[BinExt]) -> Vec<BinExt> {
        self.table_checked(layer, coef).unwrap_or_else(|e| panic!("Vulkan Keccak GKR table failed inside the GPU accelerator scope: {e}"))
    }
}

impl KeccakGkrAccelerator for GpuKeccakGkrAccelerator {
    fn trace(&self, variant: Variant, inputs: &[State]) -> Box<dyn DeviceTrace> {
        match self.trace_checked(variant, inputs) {
            Ok(t) => Box::new(t),
            Err(e) => panic!("Vulkan Keccak trace failed inside the GPU accelerator scope: {e}"),
        }
    }
}
