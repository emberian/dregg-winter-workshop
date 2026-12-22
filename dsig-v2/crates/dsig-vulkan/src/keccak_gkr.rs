//! The Keccak GKR prover's passes over the whole trace on the GPU
//! ([`dsig_keccak_gkr::KeccakGkrAccelerator`]): the trace and the final states stay in VRAM
//! (only the final states come back), and each layer asks for the sums over its skip grid
//! (product sums and mixed points from one GF(2) bit-matrix product over the layer's linear image,
//! `keccak_gkr_linear` + `keccak_gkr_scale` + `keccak_gkr_grid` + `keccak_gkr_reduce`), forms its
//! table in VRAM (`keccak_gkr_lut` + `keccak_gkr_table`) and runs the remaining pack rounds there,
//! each folding at the previous round's challenge first (`keccak_gkr_fold` + `keccak_gkr_tail`, one
//! job a round; one element per invocation, products by LDS window tables:
//! `include/binext_ctab.glsl` for the fold challenge, `include/binext_tab.glsl` for the rows'
//! products), so only one 1600-element row per layer comes back. The top claim
//! and the bottom reduction contract the output and input layers the same way (table and folds).
//! The definitions are in [`dsig_keccak_gkr::accel`]; every value is a sum of the same field
//! products the CPU forms, so a proof made inside [`dsig_keccak_gkr::with_keccak_gkr_accelerator`]
//! has the CPU proof's bytes. The trace is of either challenge field: the kernels that hold elements
//! have a module for each ([`Wide`]).
//!
//! Attach [`GpuKeccakGkrAccelerator`] by scope; inside it a device error panics with its cause
//! (no quiet return to the CPU). The `*_checked` methods return typed errors instead.

use std::cell::Cell;
use std::rc::Rc;

use dsig_binfield::{BinExt, BinExt192, ChallengeField};
use dsig_field::keccak::State;
use dsig_field::keccak::bitsliced::{Block, maps};
use dsig_keccak_gkr::accel::{GRID_POINTS, MIN_INSTANCES};
use dsig_keccak_gkr::rmfe::{PACK, PRODUCT_BITS, clmul32, embed};
use dsig_keccak_gkr::{DeviceTrace, DeviceTraces, KeccakGkrAccelerator, Variant};

use crate::cpu::{STATE_BITS, trace_rounds};
use crate::keccak::GpuTrace;
use crate::{Buffer, Device, Error, Kernel, Step, Wide, copy_bytes_to_exts, exts_as_bytes, u32s_as_bytes};

/// Words of the constants buffer (`shaders/include/keccak_gkr.glsl`).
const CONST_WORDS: usize = 1536 + STATE_BITS;
/// `u32` words of the grid sums at `E`: 81 points, 47 coefficients.
const fn grid_words<E: ChallengeField>() -> usize {
    GRID_POINTS * PRODUCT_BITS * 2 * E::WORDS
}
/// Largest number of group ranges the grid kernel splits a layer into (one workgroup each): one
/// per compute unit of the RX 6750 XT. Measured at 2^17 (AMDVLK, wave32): 40 ranges 8.65 ms a
/// layer, 80 9.26, 120 9.86, 160 10.42.
const MAX_RANGES: usize = 40;
/// Fold challenges one job can take (the variables of a contraction past its first eight).
const MAX_FOLDS: usize = 32;

/// [`copy_bytes_to_exts`], the copy spread over the worker threads (a layer's table is 32 MiB at 2^17
/// permutations over `GF(2^320)`).
fn exts_par<E: ChallengeField>(bytes: &[u8]) -> Vec<E> {
    let mut out = vec![E::ZERO; bytes.len() / E::BYTES];
    dsig_field::par::for_each_chunk_mut(&mut out, 1 << 14, |off, chunk| {
        chunk.copy_from_slice(&copy_bytes_to_exts::<E>(&bytes[E::BYTES * off..][..E::BYTES * chunk.len()]));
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
    /// The per-group weights, the bit-matrix product and its reduction (`keccak_gkr_scale`,
    /// `keccak_gkr_grid`, `keccak_gkr_reduce`).
    pub grid_kernel_ms: f64,
    pub table_kernel_ms: f64,
    pub tail_calls: usize,
    /// The pack rounds and folds on the table.
    pub tail_kernel_ms: f64,
    /// The top and bottom layers' contractions ([`GpuKeccakTrace::fold_instances_checked`]).
    pub boundary_kernel_ms: f64,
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
        // Sized for the wider field.
        let bufs = LayerBuffers {
            u: dev.buffer((inputs.len() / 64 * STATE_BITS * 8) as u64)?,
            weights: dev.buffer((STATE_BITS * 40) as u64)?,
            eq_hi: dev.buffer((groups * 40) as u64)?,
            scaled: dev.buffer((groups * STATE_BITS * 40) as u64)?,
            partial: dev.buffer((ranges * grid_words::<BinExt>() * 4) as u64)?,
            sums: dev.buffer((grid_words::<BinExt>() * 4) as u64)?,
            coef: dev.buffer((MIN_INSTANCES * 40) as u64)?,
            lut: dev.buffer(32 * 256 * 40)?,
            table: dev.buffer((groups.max(PACK) * STATE_BITS * 40) as u64)?,
            table_b: dev.buffer(((groups / 2).max(1) * STATE_BITS * 40) as u64)?,
            lin: dev.buffer((STATE_BITS * 40) as u64)?,
            x: dev.buffer((MAX_FOLDS * 40) as u64)?,
            tail: dev.buffer(((groups / 2).max(1) * 5 * 3 * 40) as u64)?,
        };
        let state = Cell::new(TableState { rows: 0, in_b: false });
        Ok(GpuKeccakTrace { accel: self.clone(), trace, layers: rounds + 1, bufs, state, u_layer: Cell::new(None) })
    }
}

/// A Keccak trace in VRAM with the GKR layer kernels.
pub struct GpuKeccakTrace {
    accel: GpuKeccakGkrAccelerator,
    trace: GpuTrace,
    layers: usize,
    bufs: LayerBuffers,
    state: Cell<TableState>,
    /// The trace layer whose linear image is in `bufs.u`.
    u_layer: Cell<Option<usize>>,
}

/// The layer kernels' buffers, made once per trace (every layer has the same shapes).
struct LayerBuffers {
    /// A trace layer's linear image `pi(rho(theta(A)))`, `[block][1600]` words.
    u: Buffer,
    weights: Buffer,
    eq_hi: Buffer,
    /// `eq_hi[g] w[j]`, `groups * 1600` elements.
    scaled: Buffer,
    partial: Buffer,
    sums: Buffer,
    coef: Buffer,
    lut: Buffer,
    /// The table (`groups` rows of 1600) and the other half of the folds' ping-pong
    /// (`groups / 2` rows).
    table: Buffer,
    table_b: Buffer,
    lin: Buffer,
    /// The fold challenges (the pack rounds' one, or a contraction's).
    x: Buffer,
    /// Five partial `[z, o, i]` triples per pair of rows.
    tail: Buffer,
}

/// Where the current table is: its rows, and whether it is in `table_b`.
#[derive(Clone, Copy)]
struct TableState {
    rows: usize,
    in_b: bool,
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

    /// The step forming trace layer `layer`'s linear image in `bufs.u`, unless it is there; the
    /// caller records it in `u_layer` once the job has run.
    fn linear_step<'a>(&'a self, layer: usize, steps: &mut Vec<Step<'a>>) -> Result<(), Error> {
        if self.u_layer.get() != Some(layer) {
            steps.push(Step::Dispatch(
                Kernel::KeccakGkrLinear,
                vec![&self.trace.buffer, &self.accel.consts, &self.bufs.u],
                [self.layers as u32, layer as u32, 0, 0],
                crate::to_u32(self.trace.blocks, "blocks")?,
            ));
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
    pub fn grid_sums_checked<E: ChallengeField>(&self, layer: usize, weights: &[E], eq_hi: &[E]) -> Result<Vec<[E; PRODUCT_BITS]>, Error> {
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
        let push = [crate::to_u32(groups, "groups")?, gpw as u32, 0, 0];
        let mut steps = vec![
            Step::Upload(&b.weights, exts_as_bytes(weights)),
            Step::Upload(&b.eq_hi, exts_as_bytes(eq_hi)),
            Step::TimerStart,
        ];
        self.linear_step(layer, &mut steps)?;
        steps.extend([
            Step::Dispatch(
                Wide::KeccakGkrScale.at::<E>(),
                vec![&b.weights, &b.eq_hi, &b.scaled],
                [0; 4],
                crate::to_u32(groups, "groups")?,
            ),
            Step::Dispatch(Wide::KeccakGkrGrid.at::<E>(), vec![&b.u, &b.scaled, &self.accel.consts, &b.partial], push, ranges as u32),
            Step::Dispatch(Kernel::KeccakGkrReduce, vec![&b.partial, &b.sums], [grid_words::<E>() as u32, ranges as u32, 0, 0], crate::groups64(grid_words::<E>())?),
            Step::TimerStop,
            Step::Download(&b.sums, 0, (grid_words::<E>() * 4) as u64),
        ]);
        let flat = dev.run_with(&steps, |s| copy_bytes_to_exts(s[0]))?;
        self.u_layer.set(Some(layer));
        self.accel.record(|s, ms| {
            s.grid_calls += 1;
            s.grid_kernel_ms += ms;
        });
        Ok(flat.chunks_exact(PRODUCT_BITS).map(|c| c.try_into().expect("47 coefficients")).collect())
    }

    /// Form `T[g 1600 + j]` of [`dsig_keccak_gkr::accel`] for trace layer `layer` and `coef`
    /// (256) in VRAM, as the current table, with the layer's pack-round `weights` and `lin`.
    pub fn table_checked<E: ChallengeField>(&self, layer: usize, coef: &[E], weights: &[E], lin: &[E]) -> Result<(), Error> {
        self.check_layer(layer)?;
        if coef.len() != MIN_INSTANCES || weights.len() != STATE_BITS || lin.len() != STATE_BITS {
            return Err(Error::Shape(format!(
                "{} table coefficients (want {MIN_INSTANCES}), {} weights, {} linear terms (want {STATE_BITS})",
                coef.len(),
                weights.len(),
                lin.len()
            )));
        }
        let groups = self.groups();
        let b = &self.bufs;
        let mut steps = vec![
            Step::Upload(&b.coef, exts_as_bytes(coef)),
            Step::Upload(&b.weights, exts_as_bytes(weights)),
            Step::Upload(&b.lin, exts_as_bytes(lin)),
            Step::TimerStart,
        ];
        self.linear_step(layer, &mut steps)?;
        steps.extend([
            Step::Dispatch(Wide::KeccakGkrLut.at::<E>(), vec![&b.coef, &b.lut], [0; 4], crate::groups64(32 * 256 * 2 * E::WORDS)?),
            Step::Dispatch(
                Wide::KeccakGkrTable.at::<E>(),
                vec![&b.u, &b.lut, &b.table],
                [STATE_BITS as u32, 0, 0, crate::to_u32(self.trace.blocks, "blocks")?],
                crate::to_u32(5 * groups, "workgroups")?,
            ),
            Step::TimerStop,
        ]);
        self.accel.dev.run_with(&steps, |_| ())?;
        self.u_layer.set(Some(layer));
        self.accel.record(|s, ms| {
            s.table_calls += 1;
            s.table_kernel_ms += ms;
        });
        self.state.set(TableState { rows: groups, in_b: false });
        Ok(())
    }

    fn current(&self) -> (&Buffer, &Buffer, TableState) {
        let st = self.state.get();
        if st.in_b { (&self.bufs.table_b, &self.bufs.table, st) } else { (&self.bufs.table, &self.bufs.table_b, st) }
    }

    /// The step folding the current table's rows in pairs at the challenge in `bufs.x`, and the
    /// table state after it.
    fn fold_step<'a, E: ChallengeField>(&'a self, steps: &mut Vec<Step<'a>>) -> Result<TableState, Error> {
        let (src, dst, st) = self.current();
        if st.rows < 2 {
            return Err(Error::Shape(format!("fold of a table with {} rows", st.rows)));
        }
        let n = st.rows / 2 * STATE_BITS;
        steps.push(Step::Dispatch(
            Wide::KeccakGkrFold.at::<E>(),
            vec![src, &self.bufs.x, dst],
            [crate::to_u32(n, "elements")?, STATE_BITS as u32, 0, 0],
            crate::groups64(n)?,
        ));
        Ok(TableState { rows: st.rows / 2, in_b: !st.in_b })
    }

    /// The pack round on the current table, after folding it at `fold` when given: per pair of
    /// rows, `[z, o, i]` before the `eq` weights (`dsig_keccak_gkr::DeviceTrace::pack_round`).
    pub fn pack_round_checked<E: ChallengeField>(&self, fold: Option<E>, need_one: bool) -> Result<Vec<[E; 3]>, Error> {
        let b = &self.bufs;
        let x = fold.unwrap_or(E::ZERO);
        let mut steps = Vec::with_capacity(6);
        if fold.is_some() {
            steps.push(Step::Upload(&b.x, exts_as_bytes(core::slice::from_ref(&x))));
        }
        steps.push(Step::TimerStart);
        let st = if fold.is_some() { self.fold_step::<E>(&mut steps)? } else { self.state.get() };
        if st.rows < 2 {
            return Err(Error::Shape(format!("a pack round on a table with {} rows", st.rows)));
        }
        let cur = if st.in_b { &b.table_b } else { &b.table };
        let pairs = st.rows / 2;
        steps.push(Step::Dispatch(
            Wide::KeccakGkrTail.at::<E>(),
            vec![cur, &b.weights, &b.lin, &b.tail],
            [need_one as u32, 0, 0, 0],
            crate::to_u32(5 * pairs, "workgroups")?,
        ));
        steps.push(Step::TimerStop);
        steps.push(Step::Download(&b.tail, 0, (pairs * 5 * 3 * E::BYTES) as u64));
        let parts = self.accel.dev.run_with(&steps, |s| copy_bytes_to_exts(s[0]))?;
        self.state.set(st);
        self.accel.record(|s, ms| {
            s.tail_calls += 1;
            s.tail_kernel_ms += ms;
        });
        Ok(parts
            .chunks_exact(15)
            .map(|p| core::array::from_fn(|k| (0..5).fold(E::ZERO, |acc, s| acc ^ p[3 * s + k])))
            .collect())
    }

    /// The current table's rows, after folding them at `fold` when given.
    pub fn rows_checked<E: ChallengeField>(&self, fold: Option<E>) -> Result<Vec<E>, Error> {
        let x = fold.unwrap_or(E::ZERO);
        let mut steps = Vec::with_capacity(5);
        if fold.is_some() {
            steps.push(Step::Upload(&self.bufs.x, exts_as_bytes(core::slice::from_ref(&x))));
        }
        steps.push(Step::TimerStart);
        let st = if fold.is_some() { self.fold_step::<E>(&mut steps)? } else { self.state.get() };
        steps.push(Step::TimerStop);
        let cur = if st.in_b { &self.bufs.table_b } else { &self.bufs.table };
        steps.push(Step::Download(cur, 0, (st.rows * STATE_BITS * E::BYTES) as u64));
        let rows = self.accel.dev.run_with(&steps, |s| exts_par(s[0]))?;
        self.state.set(st);
        self.accel.record(|s, ms| s.tail_kernel_ms += ms);
        Ok(rows)
    }

    /// `out[i 1600 + j] = sum_y eq(point, y) bit_j(instance pack y + i)` of trace layer `layer`,
    /// for `pack` 1 or 16 and `point` of `log2(count / pack)` variables
    /// ([`dsig_keccak_gkr::DeviceTrace::fold_instances`]): the instances' bits against the `eq`
    /// table of the point's first eight variables (`keccak_gkr_lut`, `keccak_gkr_table`), then
    /// folds at the rest, in the table buffers.
    pub fn fold_instances_checked<E: ChallengeField>(&self, layer: usize, pack: usize, point: &[E]) -> Result<Vec<E>, Error> {
        self.check_layer(layer)?;
        let count = self.trace.count;
        if !(pack == 1 || pack == PACK) || 1usize << point.len() != count / pack {
            return Err(Error::Shape(format!("a contraction in packs of {pack} at {} variables of {count} instances", point.len())));
        }
        let lo = point.len().min(8);
        let mut coef = dsig_binfield::poly::eq_table(&point[..lo]);
        coef.resize(MIN_INSTANCES, E::ZERO);
        let xs = &point[lo..];
        let row = pack * STATE_BITS;
        let rows = (count / pack / MIN_INSTANCES).max(1);
        debug_assert_eq!(rows, 1 << xs.len());
        let b = &self.bufs;
        let mut steps = vec![Step::Upload(&b.coef, exts_as_bytes(&coef))];
        if !xs.is_empty() {
            steps.push(Step::Upload(&b.x, exts_as_bytes(xs)));
        }
        steps.extend([
            Step::TimerStart,
            Step::Dispatch(Wide::KeccakGkrLut.at::<E>(), vec![&b.coef, &b.lut], [0; 4], crate::groups64(32 * 256 * 2 * E::WORDS)?),
            Step::Dispatch(
                Wide::KeccakGkrTable.at::<E>(),
                vec![&self.trace.buffer, &b.lut, &b.table],
                [
                    crate::to_u32(self.layers * STATE_BITS, "stride")?,
                    crate::to_u32(layer * STATE_BITS, "offset")?,
                    pack.trailing_zeros(),
                    crate::to_u32(self.trace.blocks, "blocks")?,
                ],
                crate::to_u32(5 * rows * pack, "workgroups")?,
            ),
        ]);
        let (mut src, mut dst) = (&b.table, &b.table_b);
        for (k, _) in xs.iter().enumerate() {
            let n = (rows >> (k + 1)) * row;
            steps.push(Step::Dispatch(
                Wide::KeccakGkrFold.at::<E>(),
                vec![src, &b.x, dst],
                [crate::to_u32(n, "elements")?, row as u32, k as u32, 0],
                crate::groups64(n)?,
            ));
            core::mem::swap(&mut src, &mut dst);
        }
        steps.push(Step::TimerStop);
        steps.push(Step::Download(src, 0, (row * E::BYTES) as u64));
        let out = self.accel.dev.run_with(&steps, |s| copy_bytes_to_exts(s[0]))?;
        self.accel.record(|s, ms| s.boundary_kernel_ms += ms);
        Ok(out)
    }

    /// The instances' final states.
    pub fn outputs_checked(&self) -> Result<Vec<State>, Error> {
        let bytes = (self.trace.count * 25 * 8) as u64;
        self.accel.dev.run_with(&[Step::Download(&self.trace.outputs, 0, bytes)], |s| crate::copy_bytes_to_states(s[0]))
    }
}

macro_rules! device_trace {
    ($field:ty) => {
        impl DeviceTrace<$field> for GpuKeccakTrace {
            fn outputs(&self) -> Vec<State> {
                self.outputs_checked().unwrap_or_else(|e| panic!("Vulkan Keccak trace outputs download failed inside the GPU accelerator scope: {e}"))
            }

            fn fold_instances(&self, layer: usize, pack: usize, point: &[$field]) -> Vec<$field> {
                self.fold_instances_checked(layer, pack, point)
                    .unwrap_or_else(|e| panic!("Vulkan Keccak GKR boundary contraction failed inside the GPU accelerator scope: {e}"))
            }

            fn grid_sums(&self, layer: usize, weights: &[$field], eq_hi: &[$field]) -> Vec<[$field; PRODUCT_BITS]> {
                self.grid_sums_checked(layer, weights, eq_hi)
                    .unwrap_or_else(|e| panic!("Vulkan Keccak GKR grid sums failed inside the GPU accelerator scope: {e}"))
            }

            fn table(&self, layer: usize, coef: &[$field], weights: &[$field], lin: &[$field]) {
                self.table_checked(layer, coef, weights, lin)
                    .unwrap_or_else(|e| panic!("Vulkan Keccak GKR table failed inside the GPU accelerator scope: {e}"))
            }

            fn pack_round(&self, fold: Option<$field>, need_one: bool) -> Vec<[$field; 3]> {
                self.pack_round_checked(fold, need_one)
                    .unwrap_or_else(|e| panic!("Vulkan Keccak GKR pack round failed inside the GPU accelerator scope: {e}"))
            }

            fn rows(&self, fold: Option<$field>) -> Vec<$field> {
                self.rows_checked(fold).unwrap_or_else(|e| panic!("Vulkan Keccak GKR table download failed inside the GPU accelerator scope: {e}"))
            }
        }
    };
}

device_trace!(BinExt);
device_trace!(BinExt192);

impl KeccakGkrAccelerator for GpuKeccakGkrAccelerator {
    fn trace(&self, variant: Variant, inputs: &[State]) -> Box<dyn DeviceTraces> {
        match self.trace_checked(variant, inputs) {
            Ok(t) => Box::new(t),
            Err(e) => panic!("Vulkan Keccak trace failed inside the GPU accelerator scope: {e}"),
        }
    }
}
