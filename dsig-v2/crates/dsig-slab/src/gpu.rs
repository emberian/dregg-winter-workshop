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
//! Two ways to select the GPU:
//!
//! * **Automatic (default on `vulkan` builds).** With no scope attached, every prover built on
//!   `ZkSlabProver` (`prove_slab_circuit`, `prove_slab_circuit_batch`, and their callers) sends a
//!   dense sumcheck or `ZK-Ligero` commitment of at least [`AUTO_GPU_MIN_ROWS`] table words to a
//!   Vulkan device opened once per thread and cached. When the loader, a device, or the required
//!   device feature is missing, or the policy is [`GpuPolicy::Off`], the CPU path runs. A Vulkan
//!   error during an automatically dispatched operation also falls back to the CPU: a dense
//!   sumcheck replays its bound challenges on the retained host tables, and a `ZK-Ligero`
//!   commitment encodes the affected rows with `zk_ligero::encode_ligero_rows_cpu`. Both backends
//!   compute the same field elements, so proof bytes do not depend on which one ran.
//! * **Explicit scope.** [`with_vulkan_device`] attaches a caller-owned device, applies to every
//!   table above the Chimera tail threshold, and has no CPU fallback: Vulkan errors inside the
//!   scope panic.
//!
//! The automatic policy is set with [`set_gpu_policy`], or by the environment variable
//! `DSIG_SLAB_GPU` (`off`, `0`, `false`, `cpu` disable it) when no policy has been set.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU8, Ordering};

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
    /// Automatically dispatched operations that hit a Vulkan error and finished on the CPU.
    pub cpu_fallbacks: usize,
}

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

/// The calling thread's cached device, opened on first use. `None` when the policy is
/// [`GpuPolicy::Off`], no Vulkan device can be opened, or the device lacks 32-wide subgroups.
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

/// Record into the attached scope if there is one, else into the thread's automatic telemetry.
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

/// The backend for an operation on `rows` table words.
struct Backend {
    dev: Rc<Device>,
    tail_threshold: usize,
    /// Selected automatically, so Vulkan errors fall back to the CPU instead of panicking.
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

/// Start a GPU dense sumcheck session for `(w, m)` if a backend applies. The flag is `true` when
/// the backend was selected automatically, in which case the caller keeps `(w, m)` to finish on the
/// CPU after a Vulkan error.
pub(crate) fn maybe_start_dense_gpu(
    w: &[BinExt],
    m: &[BinExt],
) -> Option<(GpuDenseSumcheck<Rc<Device>>, bool)> {
    let Backend { dev, tail_threshold, auto } = backend_for(w.len())?;
    if w.len() <= tail_threshold {
        return None;
    }
    let session = match GpuDenseSumcheck::start_with_threshold(dev, w, m, tail_threshold) {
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

pub(crate) fn maybe_commit_trace_gpu(
    params: &ZkTraceParams,
    data_words: &[u64],
    blind_words: &[u64],
    mask_bank: &[BinExt],
    rng: &mut XofRng,
) -> Option<Result<(ZkTraceCommitment, ZkTraceState), ZkLigeroError>> {
    let Backend { dev, auto, .. } = backend_for(data_words.len()).filter(|b| b.dev.info().has_coopmat_int8)?;
    let mut kernel_ms = 0.0;
    let mut fell_back = false;
    let res = zk_ligero::commit_trace_with_encoder(params, data_words, blind_words, mask_bank, rng, |rows, d| {
        match dev.ligero_encode_rows_wmma(rows, d) {
            Ok(encoded) => {
                kernel_ms += dev.last_kernel_ms().unwrap_or(0.0);
                Ok(encoded)
            }
            Err(_) if auto => {
                fell_back = true;
                Ok(zk_ligero::encode_ligero_rows_cpu(rows, d))
            }
            Err(e) => Err(GpuSlabError::Vulkan(e)),
        }
    });
    match res {
        Ok(pair) => {
            record(|s| {
                s.ligero_wmma_commits += 1;
                s.ligero_wmma_kernel_ms += kernel_ms;
                s.cpu_fallbacks += usize::from(fell_back);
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

    /// With no scope attached, a table of [`AUTO_GPU_MIN_ROWS`] words is proved on the thread's
    /// cached device, and the opening is the one the CPU produces under [`GpuPolicy::Off`].
    #[test]
    fn auto_dispatched_zk_slab_opening_is_byte_identical_to_cpu() {
        let layout = Layout::new(&[("main", 20)]).unwrap();
        assert_eq!(layout.words(), AUTO_GPU_MIN_ROWS);
        let mut rng_data = XofRng::from_seed([0xB4; 32]);
        let data: Vec<u64> = (0..layout.words()).map(|_| rng_data.next_u64()).collect();
        let shapes = vec![vec![]];
        let prove = || {
            let mut t = BinTranscript::new(b"dsig-slab/gpu-auto-parity");
            let mut rng = XofRng::from_seed([0x44; 32]);
            let mut prover = ZkSlabProver::commit(layout.clone(), &data, &shapes, b"stmt", &mut rng, &mut t).unwrap();
            prover.run(&DummyCo, &mut rng, &mut t).unwrap();
            prover.open(&mut t).unwrap().to_bytes()
        };

        set_gpu_policy(GpuPolicy::Off);
        let before_off = auto_gpu_stats();
        let bytes_cpu = prove();
        assert_eq!(auto_gpu_stats(), before_off, "GpuPolicy::Off must not touch a device");

        set_gpu_policy(GpuPolicy::Auto);
        let before = auto_gpu_stats();
        let bytes_auto = prove();
        assert_eq!(bytes_auto, bytes_cpu, "auto-dispatched ZkOpening bytes != CPU");
        let after = auto_gpu_stats();
        if auto_gpu_available() {
            assert!(after.dense_sessions_started > before.dense_sessions_started, "expected a GPU dense session, got {after:?}");
        } else {
            eprintln!("no Vulkan device: the automatic path ran on the CPU");
            assert_eq!(after, before);
        }
    }
}
