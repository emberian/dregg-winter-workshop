//! Optional Vulkan compute acceleration for `dsig-slab` (`--features vulkan`).
//!
//! Wires the bit-exact `dsig-vulkan` 32-invocation subgroup-bitsliced `GF(2^64)`/`GF(2^320)`
//! `SumCATS` + `Chimera` sumcheck vertical ([`dense_sumcheck_gpu`], [`bit_sumcheck_gpu`]) AND the
//! Phase-F 48-byte `BinPcs` / `PrefixBinPcs` / `UniformPlan` (`ZKU1`) VRAM-resident GPU prover
//! ([`GpuBinPcsAccelerator`], [`with_vulkan_device`], [`try_with_vulkan_device`]) into `dsig-slab`
//! without changing CPU-only builds or platforms without Vulkan.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU8, Ordering};

use dsig_binfield::BinExt;
pub use dsig_vulkan;
pub use dsig_vulkan::binpcs::{BinPcsGpuStats, GpuBinPcsAccelerator};
pub use dsig_vulkan::pointer_link::{
    GpuPointerLinkRowSumcheck, MAX_POINTER_LINK_CHUNKS, POINTER_LINK_ROW_CPU_TAIL,
    PointerLinkRowStats,
};
pub use dsig_vulkan::{Device, VulkanError};
use dsig_vulkan::sumcheck::{
    CHIMERA_CPU_TAIL_ELEMS, GpuBitSumcheck, GpuDenseSumcheck, SumcheckStats,
};

/// Error returned by explicit Vulkan `dsig-slab` helpers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GpuSlabError {
    Vulkan(dsig_vulkan::Error),
}

impl From<dsig_vulkan::Error> for GpuSlabError {
    fn from(e: dsig_vulkan::Error) -> Self {
        Self::Vulkan(e)
    }
}

/// Cumulative telemetry recorded inside a [`with_vulkan_device`] scope.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct GpuScopeStats {
    pub dense_sessions_started: usize,
    pub dense_gpu_rounds: usize,
    pub dense_gpu_kernel_ms: f64,
    pub binpcs_commits: usize,
    pub binpcs_opens: usize,
    pub prefix_commits: usize,
    pub prefix_opens: usize,
    pub binpcs_gpu_kernel_ms: f64,
    pub pow_grinds: usize,
    pub pow_gpu_kernel_ms: f64,
    pub gf64_rank_calls: usize,
    pub gf64_rank_gpu_kernel_ms: f64,
    pub pointer_link_batch_sessions: usize,
    pub pointer_link_row_sessions: usize,
    pub pointer_link_row_gpu_rounds: usize,
    pub pointer_link_row_gpu_kernel_ms: f64,
    /// Automatically dispatched operations that hit a Vulkan error and finished on the CPU.
    pub cpu_fallbacks: usize,
}

/// Minimum element count for dispatching `PointerLinkCo` claim-batch / index sumchecks onto GPU.
pub const POINTER_LINK_BATCH_MIN_ELEMS: usize = 1 << 15;

/// Minimum row count for dispatching `PointerLinkCo` Gruen row sumchecks onto GPU.
pub const POINTER_LINK_ROW_MIN_ROWS: usize = 1 << 12;

/// Table size, in 64-bit words, from which automatic dispatch prefers the GPU.
pub const AUTO_GPU_MIN_ROWS: usize = 1 << 14;

/// Whether provers with no [`with_vulkan_device`] scope attached may use a Vulkan device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GpuPolicy {
    /// Use the thread's cached device for tables of at least [`AUTO_GPU_MIN_ROWS`] words.
    Auto,
    /// Never open or use a device outside an explicit scope.
    Off,
}

const POLICY_UNSET: u8 = 0;
const POLICY_AUTO: u8 = 1;
const POLICY_OFF: u8 = 2;

static POLICY: AtomicU8 = AtomicU8::new(POLICY_UNSET);

/// Set the process-wide automatic dispatch policy, overriding `DSIG_SLAB_GPU`.
pub fn set_gpu_policy(policy: GpuPolicy) {
    let v = match policy {
        GpuPolicy::Auto => POLICY_AUTO,
        GpuPolicy::Off => POLICY_OFF,
    };
    POLICY.store(v, Ordering::Relaxed);
}

/// The automatic dispatch policy in effect.
pub fn gpu_policy() -> GpuPolicy {
    match POLICY.load(Ordering::Relaxed) {
        POLICY_AUTO => GpuPolicy::Auto,
        POLICY_OFF => GpuPolicy::Off,
        _ => env_policy(),
    }
}

fn env_policy() -> GpuPolicy {
    static ENV: OnceLock<GpuPolicy> = OnceLock::new();
    *ENV.get_or_init(|| match std::env::var("DSIG_SLAB_GPU") {
        Ok(v) if matches!(v.trim().to_ascii_lowercase().as_str(), "off" | "0" | "false" | "cpu") => GpuPolicy::Off,
        _ => GpuPolicy::Auto,
    })
}

#[derive(Default)]
struct AutoState {
    probed: bool,
    dev: Option<Rc<Device>>,
    stats: GpuScopeStats,
}

thread_local! {
    static AUTO_GPU: RefCell<AutoState> = RefCell::new(AutoState::default());
}

fn auto_device() -> Option<Rc<Device>> {
    if gpu_policy() == GpuPolicy::Off {
        return None;
    }
    AUTO_GPU.with(|slot| {
        let mut st = slot.borrow_mut();
        if !st.probed {
            st.probed = true;
            st.dev = Device::open().ok().filter(|d| d.info().has_subgroup_size_control_32).map(Rc::new);
        }
        st.dev.clone()
    })
}

/// Whether automatic dispatch has a usable device on the calling thread (opens it on first call).
pub fn auto_gpu_available() -> bool {
    auto_device().is_some()
}

/// Cumulative telemetry of automatically dispatched GPU work on the calling thread.
pub fn auto_gpu_stats() -> GpuScopeStats {
    AUTO_GPU.with(|slot| slot.borrow().stats)
}

fn record(f: impl FnOnce(&mut GpuScopeStats)) {
    let f = ACTIVE_GPU.with(|slot| match slot.borrow_mut().as_mut() {
        Some(s) => {
            f(&mut s.stats);
            None
        }
        None => Some(f),
    });
    if let Some(f) = f {
        AUTO_GPU.with(|slot| f(&mut slot.borrow_mut().stats));
    }
}

struct Backend {
    dev: Rc<Device>,
    tail_threshold: usize,
    auto: bool,
}

fn backend_for(rows: usize) -> Option<Backend> {
    let scoped = ACTIVE_GPU.with(|slot| {
        slot.borrow().as_ref().map(|s| Backend { dev: s.dev.clone(), tail_threshold: s.tail_threshold, auto: false })
    });
    if scoped.is_some() {
        return scoped;
    }
    if rows < AUTO_GPU_MIN_ROWS {
        return None;
    }
    auto_device().map(|dev| Backend { dev, tail_threshold: CHIMERA_CPU_TAIL_ELEMS, auto: true })
}

pub(crate) fn record_cpu_fallback() {
    record(|s| s.cpu_fallbacks += 1);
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
/// sumcheck oracles AND `dsig-binfield`'s `BinPcs` / `PrefixBinPcs` / `UniformPlan` (`ZKU1`)
/// commitments and openings. Returns `(result, stats)` describing all GPU work executed inside
/// the scope (zero silent CPU fallback).
pub fn with_vulkan_device<R>(dev: Rc<Device>, f: impl FnOnce() -> R) -> (R, GpuScopeStats) {
    with_vulkan_device_threshold(dev, CHIMERA_CPU_TAIL_ELEMS, f)
}

/// Fallible variant of [`with_vulkan_device`]: returns a typed [`GpuSlabError`] if `dev` lacks
/// required subgroup-32 compute support instead of panicking (zero silent CPU fallback).
pub fn try_with_vulkan_device<R>(
    dev: Rc<Device>,
    f: impl FnOnce() -> R,
) -> Result<(R, GpuScopeStats), GpuSlabError> {
    try_with_vulkan_device_threshold(dev, CHIMERA_CPU_TAIL_ELEMS, f)
}

/// Variant of [`with_vulkan_device`] with an explicit Chimera GPU-to-CPU handoff threshold
/// (default [`CHIMERA_CPU_TAIL_ELEMS`] = `1,024`).
pub fn with_vulkan_device_threshold<R>(
    dev: Rc<Device>,
    tail_threshold: usize,
    f: impl FnOnce() -> R,
) -> (R, GpuScopeStats) {
    try_with_vulkan_device_threshold(dev, tail_threshold, f)
        .expect("Vulkan device inside with_vulkan_device must support subgroup size 32")
}

/// Fallible variant of [`with_vulkan_device_threshold`].
pub fn try_with_vulkan_device_threshold<R>(
    dev: Rc<Device>,
    tail_threshold: usize,
    f: impl FnOnce() -> R,
) -> Result<(R, GpuScopeStats), GpuSlabError> {
    let accel = Rc::new(GpuBinPcsAccelerator::new(dev.clone())?);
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
    let out = dsig_field::duplex::with_pow_accelerator(accel.clone(), || {
        dsig_binfield::pcs::with_binpcs_accelerator(accel.clone(), || {
            dsig_binfield::pcs::prefix::with_prefix_accelerator(accel.clone(), f)
        })
    });
    let mut stats = ACTIVE_GPU.with(|slot| slot.borrow().as_ref().map_or_default(|s| s.stats));
    let pcs_stats = accel.stats();
    stats.binpcs_commits = pcs_stats.commits;
    stats.binpcs_opens = pcs_stats.opens;
    stats.prefix_commits = pcs_stats.prefix_commits;
    stats.prefix_opens = pcs_stats.prefix_opens;
    stats.binpcs_gpu_kernel_ms = pcs_stats.gpu_kernel_ms;
    stats.pow_grinds = pcs_stats.pow_grinds;
    stats.pow_gpu_kernel_ms = pcs_stats.pow_gpu_kernel_ms;
    stats.gf64_rank_calls = pcs_stats.gf64_rank_calls;
    stats.gf64_rank_gpu_kernel_ms = pcs_stats.gf64_rank_gpu_kernel_ms;
    Ok((out, stats))
}

/// Start a GPU dense sumcheck session for `(w, m)` if a backend applies.
pub(crate) fn maybe_start_dense_gpu(
    w: &[BinExt],
    m: &[BinExt],
) -> Option<(GpuDenseSumcheck<Rc<Device>>, bool)> {
    let Backend { dev, tail_threshold, auto } = backend_for(w.len())?;
    if w.len() <= tail_threshold {
        return None;
    }
    let session = match GpuDenseSumcheck::start_c02_with_threshold(dev, w, m, tail_threshold) {
        Ok(session) => session,
        Err(_) if auto => {
            record_cpu_fallback();
            return None;
        }
        Err(e) => panic!("Vulkan Chimera dense sumcheck start failed inside with_vulkan_device scope: {e}"),
    };
    record(|s| s.dense_sessions_started += 1);
    Some((session, auto))
}

pub(crate) fn record_dense_session_stats(session_stats: SumcheckStats) {
    record(|s| {
        s.dense_gpu_rounds += session_stats.gpu_rounds;
        s.dense_gpu_kernel_ms += session_stats.gpu_kernel_ms;
    });
}

/// Start a fused round-0 GPU dense sumcheck session for `PointerLinkCo` claim batches / index sumcheck.
pub(crate) fn maybe_start_pointer_link_batch_gpu(
    w: &[BinExt],
    m: &[BinExt],
) -> Option<(GpuDenseSumcheck<Rc<Device>>, bool)> {
    if w.len() < POINTER_LINK_BATCH_MIN_ELEMS {
        return None;
    }
    let Backend { dev, tail_threshold, auto } = backend_for(w.len())?;
    let eff_tail = tail_threshold.max(2048);
    if w.len() <= eff_tail {
        return None;
    }
    let session = match GpuDenseSumcheck::start_fused_round0_with_threshold(dev, w, m, eff_tail) {
        Ok(session) => session,
        Err(_) if auto => {
            record_cpu_fallback();
            return None;
        }
        Err(e) => panic!(
            "Vulkan PointerLinkCo batch sumcheck start failed inside with_vulkan_device scope: {e}"
        ),
    };
    record(|s| {
        s.dense_sessions_started += 1;
        s.pointer_link_batch_sessions += 1;
    });
    Some((session, auto))
}

/// Start a GPU `PointerLinkCo` Gruen row-sumcheck session (fusing upload + round 0 eval).
pub(crate) fn maybe_start_pointer_link_row_gpu(
    v_scaled: &[BinExt],
    chunks: &[Vec<BinExt>],
    mirrors: &[Vec<BinExt>],
    en: Option<&[BinExt]>,
    tau_rest_round0: &[BinExt],
) -> Option<(GpuPointerLinkRowSumcheck<Rc<Device>>, bool)> {
    let rows = v_scaled.len();
    if rows < POINTER_LINK_ROW_MIN_ROWS || chunks.is_empty() || chunks.len() > MAX_POINTER_LINK_CHUNKS {
        return None;
    }
    let Backend { dev, tail_threshold, auto } = backend_for(rows)?;
    let eff_tail = tail_threshold.max(POINTER_LINK_ROW_CPU_TAIL);
    if rows <= eff_tail {
        return None;
    }
    let session = match GpuPointerLinkRowSumcheck::start_with_threshold(
        dev,
        v_scaled,
        chunks,
        mirrors,
        en,
        tau_rest_round0,
        eff_tail,
    ) {
        Ok(session) => session,
        Err(_) if auto => {
            record_cpu_fallback();
            return None;
        }
        Err(e) => panic!(
            "Vulkan PointerLinkCo row sumcheck start failed inside with_vulkan_device scope: {e}"
        ),
    };
    record(|s| s.pointer_link_row_sessions += 1);
    Some((session, auto))
}

pub(crate) fn record_pointer_link_row_stats(session_stats: PointerLinkRowStats) {
    record(|s| {
        s.pointer_link_row_gpu_rounds += session_stats.gpu_rounds;
        s.pointer_link_row_gpu_kernel_ms += session_stats.gpu_kernel_ms;
    });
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
