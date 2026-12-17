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
    let mut out = vec![BinExt::ZERO; bytes.len() / 40];
    dsig_field::par::for_each_chunk_mut(&mut out, 1 << 14, |off, chunk| {
        let src = &bytes[40 * off..40 * (off + chunk.len())];
        // SAFETY: `BinExt` is `#[repr(transparent)]` over `[GF2_64; 5]`, 40 bytes with no padding,
        // so the chunk is `40 * len` initialized bytes and every byte pattern is a value.
        let dst = unsafe { core::slice::from_raw_parts_mut(chunk.as_mut_ptr().cast::<u8>(), 40 * chunk.len()) };
        dst.copy_from_slice(src);
    });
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
    /// Upload the kernels' constants to `dev`.
    pub fn new(dev: Rc<Device>) -> Result<Self, Error> {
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
        Ok(GpuKeccakTrace { accel: self.clone(), trace, layers: rounds + 1 })
    }
}

/// A Keccak trace in VRAM with the GKR layer kernels.
pub struct GpuKeccakTrace {
    accel: GpuKeccakGkrAccelerator,
    trace: GpuTrace,
    layers: usize,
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
        let n = groups * STATE_BITS;
        let wbuf = dev.buffer((STATE_BITS * 40) as u64)?;
        let eqbuf = dev.buffer((groups * 40) as u64)?;
        let wg = dev.buffer((n * 40) as u64)?;
        let partial = dev.buffer((ranges * GRID_WORDS * 4) as u64)?;
        let out = dev.buffer((GRID_WORDS * 4) as u64)?;
        let push = [self.layers as u32, layer as u32, crate::to_u32(groups, "groups")?, gpw as u32];
        let scale = [
            Step::Upload(&wbuf, binexts_as_bytes(weights)),
            Step::Upload(&eqbuf, binexts_as_bytes(eq_hi)),
            Step::TimerStart,
            Step::Dispatch(Kernel::KeccakGkrScale, vec![&wbuf, &eqbuf, &wg], [crate::to_u32(n, "weights")?, 0, 0, 0], crate::groups64(n)?),
            Step::TimerStop,
        ];
        dev.run_with(&scale, |_| ())?;
        self.accel.record(|s, ms| s.scale_kernel_ms += ms);
        let steps = [
            Step::TimerStart,
            Step::Dispatch(Kernel::KeccakGkrGrid, vec![&self.trace.buffer, &wg, &self.accel.consts, &partial], push, 3 * ranges as u32),
            Step::Dispatch(Kernel::KeccakGkrReduce, vec![&partial, &out], [GRID_WORDS as u32, ranges as u32, 0, 0], crate::groups64(GRID_WORDS)?),
            Step::TimerStop,
            Step::Download(&out, 0, (GRID_WORDS * 4) as u64),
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
        let cbuf = dev.buffer((MIN_INSTANCES * 40) as u64)?;
        let lut = dev.buffer(32 * 256 * 40)?;
        let out = dev.buffer(out_bytes)?;
        let steps = [
            Step::Upload(&cbuf, binexts_as_bytes(coef)),
            Step::TimerStart,
            Step::Dispatch(Kernel::KeccakGkrLut, vec![&cbuf, &lut], [0; 4], crate::groups64(32 * 256 * 10)?),
            Step::Dispatch(
                Kernel::KeccakGkrTable,
                vec![&self.trace.buffer, &lut, &self.accel.consts, &out],
                [self.layers as u32, layer as u32, 0, 0],
                crate::to_u32(5 * groups, "workgroups")?,
            ),
            Step::TimerStop,
            Step::Download(&out, 0, out_bytes),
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
