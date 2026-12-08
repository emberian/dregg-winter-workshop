//! Optional Vulkan compute acceleration for `dsig-slab` (`--features vulkan`).
//!
//! Wires two bit-exact `dsig-vulkan` GPU kernel verticals into `dsig-slab` without changing CPU-only
//! builds or platforms without Vulkan:
//!
//! * **32-invocation subgroup-bitsliced `GF(2^64)`/`GF(2^320)` `SumCATS` + `Chimera` sumcheck**
//!   ([`dense_sumcheck_gpu`], [`bit_sumcheck_gpu`], and scoped dispatch inside
//!   `WordStreamOracle` / `BatchOracle` via [`with_vulkan_device`]);
//! * **`VK_KHR_cooperative_matrix` (`16x16x16` `INT8 -> INT32`) LSB-parity `ZK-Ligero(GF2^64)`
//!   encoding & Frigo–shelat bit contraction** ([`commit_zk_trace_gpu`] and scoped dispatch inside
//!   `ZkSlabProver::commit_with_mode` when `has_coopmat_int8` is advertised).
//!
//! There is no silent CPU fallback: attaching a [`dsig_vulkan::Device`] via [`with_vulkan_device`]
//! explicitly selects GPU execution for eligible operations and reports Vulkan errors directly.

use std::cell::RefCell;
use std::rc::Rc;

use dsig_binfield::BinExt;
use dsig_binfield::zk_ligero::{
    self, ZkLigeroError, ZkTraceCommitment, ZkTraceParams, ZkTraceState,
};
use dsig_field::rng::XofRng;
use dsig_vulkan::Device;
use dsig_vulkan::sumcheck::{
    CHIMERA_CPU_TAIL_ELEMS, GpuBitSumcheck, GpuDenseSumcheck, SumcheckStats,
};

/// Error returned by explicit Vulkan `dsig-slab` helpers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GpuSlabError {
    Vulkan(dsig_vulkan::Error),
    Ligero(ZkLigeroError),
}

impl From<dsig_vulkan::Error> for GpuSlabError {
    fn from(e: dsig_vulkan::Error) -> Self {
        Self::Vulkan(e)
    }
}

impl From<ZkLigeroError> for GpuSlabError {
    fn from(e: ZkLigeroError) -> Self {
        Self::Ligero(e)
    }
}

/// Cumulative telemetry recorded inside a [`with_vulkan_device`] scope.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct GpuScopeStats {
    pub dense_sessions_started: usize,
    pub dense_gpu_rounds: usize,
    pub dense_gpu_kernel_ms: f64,
    pub ligero_wmma_commits: usize,
    pub ligero_wmma_kernel_ms: f64,
}

struct ScopeEntry {
    dev: Rc<Device>,
    tail_threshold: usize,
    stats: GpuScopeStats,
}

thread_local! {
    static ACTIVE_GPU: RefCell<Option<ScopeEntry>> = const { RefCell::new(None) };
}

/// Execute `f` with `dev` attached as the thread-local Vulkan backend for `dsig-slab`'s dense
/// sumcheck oracles (`WordStreamOracle`, `BatchOracle`) and `ZK-Ligero(GF2^64)` commitments.
/// Returns `(result, stats)` describing all GPU work executed inside the scope.
pub fn with_vulkan_device<R>(dev: Rc<Device>, f: impl FnOnce() -> R) -> (R, GpuScopeStats) {
    with_vulkan_device_threshold(dev, CHIMERA_CPU_TAIL_ELEMS, f)
}

/// Variant of [`with_vulkan_device`] with an explicit Chimera GPU-to-CPU handoff threshold
/// (default [`CHIMERA_CPU_TAIL_ELEMS`] = `1,024`).
pub fn with_vulkan_device_threshold<R>(
    dev: Rc<Device>,
    tail_threshold: usize,
    f: impl FnOnce() -> R,
) -> (R, GpuScopeStats) {
    struct Guard {
        prev: Option<ScopeEntry>,
    }
    impl Drop for Guard {
        fn drop(&mut self) {
            let prev = self.prev.take();
            ACTIVE_GPU.with(|slot| {
                *slot.borrow_mut() = prev;
            });
        }
    }
    let prev = ACTIVE_GPU.with(|slot| {
        slot.borrow_mut().replace(ScopeEntry {
            dev,
            tail_threshold: tail_threshold.max(2),
            stats: GpuScopeStats::default(),
        })
    });
    let _guard = Guard { prev };
    let out = f();
    let stats = ACTIVE_GPU.with(|slot| slot.borrow().as_ref().map_or_default(|s| s.stats));
    (out, stats)
}

pub(crate) fn maybe_start_dense_gpu(
    w: &[BinExt],
    m: &[BinExt],
) -> Option<GpuDenseSumcheck<Rc<Device>>> {
    let active = ACTIVE_GPU.with(|slot| {
        slot.borrow()
            .as_ref()
            .map(|s| (s.dev.clone(), s.tail_threshold))
    })?;
    let (dev, threshold) = active;
    if w.len() <= threshold {
        return None;
    }
    let session = GpuDenseSumcheck::start_with_threshold(dev, w, m, threshold)
        .expect("Vulkan Chimera dense sumcheck start failed inside with_vulkan_device scope");
    ACTIVE_GPU.with(|slot| {
        if let Some(s) = slot.borrow_mut().as_mut() {
            s.stats.dense_sessions_started += 1;
        }
    });
    Some(session)
}

pub(crate) fn record_dense_session_stats(session_stats: SumcheckStats) {
    ACTIVE_GPU.with(|slot| {
        if let Some(s) = slot.borrow_mut().as_mut() {
            s.stats.dense_gpu_rounds += session_stats.gpu_rounds;
            s.stats.dense_gpu_kernel_ms += session_stats.gpu_kernel_ms;
        }
    });
}

pub(crate) fn maybe_commit_trace_gpu(
    params: &ZkTraceParams,
    data_words: &[u64],
    blind_words: &[u64],
    mask_bank: &[BinExt],
    rng: &mut XofRng,
) -> Option<Result<(ZkTraceCommitment, ZkTraceState), ZkLigeroError>> {
    let dev = ACTIVE_GPU.with(|slot| {
        slot.borrow()
            .as_ref()
            .filter(|s| s.dev.info().has_coopmat_int8)
            .map(|s| s.dev.clone())
    })?;
    let res = commit_zk_trace_gpu(&dev, params, data_words, blind_words, mask_bank, rng);
    match res {
        Ok(pair) => {
            let ms = dev.last_kernel_ms().unwrap_or(0.0);
            ACTIVE_GPU.with(|slot| {
                if let Some(s) = slot.borrow_mut().as_mut() {
                    s.stats.ligero_wmma_commits += 1;
                    s.stats.ligero_wmma_kernel_ms += ms;
                }
            });
            Some(Ok(pair))
        }
        Err(GpuSlabError::Ligero(e)) => Some(Err(e)),
        Err(GpuSlabError::Vulkan(e)) => {
            panic!("Vulkan WMMA ZK-Ligero commit failed inside with_vulkan_device scope: {e}")
        }
    }
}

/// Start a GPU-resident `Chimera` dense product sumcheck session directly on `dev`.
pub fn dense_sumcheck_gpu<'a>(
    dev: &'a Device,
    w: &[BinExt],
    m: &[BinExt],
) -> Result<GpuDenseSumcheck<&'a Device>, dsig_vulkan::Error> {
    dev.start_dense_sumcheck(w, m)
}

/// Start a GPU-resident `SumCATS` + `Chimera` bit-table product sumcheck session directly on `dev`.
pub fn bit_sumcheck_gpu<'a>(
    dev: &'a Device,
    w: &[BinExt],
    m_bits: &[u64],
) -> Result<GpuBitSumcheck<&'a Device>, dsig_vulkan::Error> {
    dev.start_bit_sumcheck(w, m_bits)
}

/// Commit a `ZkTraceBitPcs` (`ZK-Ligero(GF2^64)`) using `VK_KHR_cooperative_matrix` WMMA row
/// encoding on `dev`, producing a commitment bit-identical to `zk_ligero::commit_trace`.
pub fn commit_zk_trace_gpu(
    dev: &Device,
    params: &ZkTraceParams,
    data_words: &[u64],
    blind_words: &[u64],
    mask_bank: &[BinExt],
    rng: &mut XofRng,
) -> Result<(ZkTraceCommitment, ZkTraceState), GpuSlabError> {
    zk_ligero::commit_trace_with_encoder(params, data_words, blind_words, mask_bank, rng, |rows, d| {
        dev.ligero_encode_rows_wmma(rows, d).map_err(GpuSlabError::Vulkan)
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::layout::Layout;
    use crate::zk::{Blinding, ZkBits, ZkClaim, ZkCoProver, ZkProved, ZkSlabProver};
    use dsig_binfield::BinTranscript;
    use dsig_binfield::poly::mle_eval_bits;
    use dsig_binfield::zk_sumcheck::Char2Mask;

    struct DummyCo;
    impl ZkCoProver for DummyCo {
        type Proof = ();
        type Error = core::convert::Infallible;
        fn mask_degrees(&self, _layout: &Layout) -> Vec<Vec<usize>> {
            Vec::new()
        }
        fn prove_zk(
            &self,
            table: &ZkBits<'_>,
            _masks: &[Char2Mask],
            _rng: &mut XofRng,
            t: &mut BinTranscript,
        ) -> Result<ZkProved<Self::Proof>, Self::Error> {
            let z = t.challenge_exts(table.table_vars());
            let half = table.layout.words();
            let mut words = vec![0u64; 2 * half];
            words[..table.data_words.len()].copy_from_slice(table.data_words);
            words[half..half + table.blind_prefix.len()].copy_from_slice(table.blind_prefix);
            let val = mle_eval_bits(&words, &z);
            Ok(((), vec![ZkClaim { point: z, value: val, blind: Blinding::Table }], Vec::new()))
        }
    }

    #[test]
    fn gpu_scoped_zk_slab_opening_is_byte_identical_to_cpu() {
        let Ok(dev) = Device::open() else {
            eprintln!("skipped: no Vulkan device");
            return;
        };
        if !dev.info().has_subgroup_size_control_32 {
            eprintln!("skipped: GPU lacks subgroup size 32 control");
            return;
        }
        let dev = Rc::new(dev);
        // 2^12 words = 2^18 bits -> BatchOracle dense phase has 2^13 = 8,192 BinExt elements!
        let layout = Layout::new(&[("main", 18)]).unwrap();
        let mut rng_data = XofRng::from_seed([0xA7; 32]);
        let data: Vec<u64> = (0..layout.words()).map(|_| rng_data.next_u64()).collect();
        let shapes = vec![vec![]];

        // CPU reference proof.
        let mut t_cpu = BinTranscript::new(b"dsig-slab/gpu-parity");
        let mut rng_cpu = XofRng::from_seed([0x33; 32]);
        let mut prover_cpu = ZkSlabProver::commit(layout.clone(), &data, &shapes, b"stmt", &mut rng_cpu, &mut t_cpu).unwrap();
        prover_cpu.run(&DummyCo, &mut rng_cpu, &mut t_cpu).unwrap();
        let opening_cpu = prover_cpu.open(&mut t_cpu).unwrap();
        let bytes_cpu = opening_cpu.to_bytes();

        // GPU proof inside with_vulkan_device scope.
        let ((opening_gpu, root_gpu), scope_stats) = with_vulkan_device(dev.clone(), || {
            let mut t_gpu = BinTranscript::new(b"dsig-slab/gpu-parity");
            let mut rng_gpu = XofRng::from_seed([0x33; 32]);
            let mut prover_gpu = ZkSlabProver::commit(layout.clone(), &data, &shapes, b"stmt", &mut rng_gpu, &mut t_gpu).unwrap();
            let root = prover_gpu.commitment_root();
            prover_gpu.run(&DummyCo, &mut rng_gpu, &mut t_gpu).unwrap();
            (prover_gpu.open(&mut t_gpu).unwrap(), root)
        });
        assert_eq!(root_gpu, opening_cpu.commitment_root(), "GPU commitment root != CPU");
        assert_eq!(opening_gpu.to_bytes(), bytes_cpu, "GPU ZkOpening bytes != CPU");
        assert!(scope_stats.dense_sessions_started >= 1, "expected Chimera GPU dense session to run");
        assert!(scope_stats.dense_gpu_rounds >= 3, "expected >= 3 GPU Chimera sumcheck rounds, got {:?}", scope_stats);
        if dev.info().has_coopmat_int8 {
            assert_eq!(scope_stats.ligero_wmma_commits, 1, "expected WMMA ZK-Ligero commit to run");
        }
    }
}
