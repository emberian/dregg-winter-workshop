//! Optional Vulkan compute acceleration for `dsig-slab` (`--features vulkan`).
//!
//! Wires the bit-exact `dsig-vulkan` 32-invocation subgroup-bitsliced `GF(2^64)`/`GF(2^320)`
//! `SumCATS` + `Chimera` dense sum-checks and the VRAM-resident `BinPcs` / `PrefixBinPcs` /
//! `UniformPlan` (`ZKU1`) prover into `dsig-slab` without changing CPU-only builds or platforms
//! without Vulkan.
//!
//! The device belongs to a [`GpuService`] thread; any number of prover threads share it through
//! [`GpuClient`] handles. [`try_with_gpu`] attaches a client to the calling thread for one
//! scope: every `BinPcs` / `PrefixBinPcs` commitment and opening, every grind and the slab's
//! dense sum-checks then run as jobs on the service's device, with no CPU fallback inside.
//! Outside a scope, [`GpuPolicy::Auto`] sends dense sum-checks over [`AUTO_GPU_MIN_ROWS`] words to
//! one process-wide service, started on first use, and finishes on the CPU when it errs.

use std::cell::RefCell;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU8, Ordering};

use dsig_binfield::BinExt;
pub use dsig_vulkan;
pub use dsig_vulkan::binpcs::{BinPcsGpuStats, GpuBinPcsAccelerator};
pub use dsig_vulkan::pointer_link::{MAX_POINTER_LINK_CHUNKS, POINTER_LINK_ROW_CPU_TAIL, PointerLinkRowStats};
pub use dsig_vulkan::service::{
    GpuClient, GpuService, Pending, ServiceDenseSumcheck, ServicePointerLinkRowSumcheck, ServiceSkip, ServiceWiringBlocks, ServiceZerocheck, ServiceZerocheckWords,
};
pub use dsig_vulkan::skip::SkipTables;
pub use dsig_vulkan::{Device, TransferStats, VulkanError};
use dsig_vulkan::sumcheck::{CHIMERA_CPU_TAIL_ELEMS, SumcheckStats};
pub use dsig_vulkan::wiring::{BlockPlan, CopyLists, EntryCounts, Overflow, PlacedBlock, RAW_OTHER};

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

/// Cumulative telemetry recorded inside a [`try_with_gpu`] scope.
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
    /// Outer-zerocheck regions whose dense rounds ran on the GPU, and their kernel time.
    pub zerocheck_regions: usize,
    pub zerocheck_gpu_kernel_ms: f64,
    /// Skip-zerocheck regions (ArxCo) whose products on the coset ran on the GPU, and their kernel time.
    pub skip_regions: usize,
    pub skip_gpu_kernel_ms: f64,
    /// Automatically dispatched operations that hit a Vulkan error and finished on the CPU.
    pub cpu_fallbacks: usize,
}

/// Minimum element count for dispatching `PointerLinkCo` claim-batch / index sumchecks onto GPU.
pub const POINTER_LINK_BATCH_MIN_ELEMS: usize = 1 << 15;

/// Minimum row count for dispatching `PointerLinkCo` Gruen row sumchecks onto GPU.
pub const POINTER_LINK_ROW_MIN_ROWS: usize = 1 << 12;

/// Table size, in 64-bit words, from which automatic dispatch prefers the GPU.
pub const AUTO_GPU_MIN_ROWS: usize = 1 << 14;

/// Whether provers with no [`try_with_gpu`] scope attached may use a Vulkan device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GpuPolicy {
    /// Use the process-wide service for tables of at least [`AUTO_GPU_MIN_ROWS`] words.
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

thread_local! {
    static AUTO_STATS: RefCell<GpuScopeStats> = RefCell::new(GpuScopeStats::default());
}

fn auto_client() -> Option<GpuClient> {
    if gpu_policy() == GpuPolicy::Off {
        return None;
    }
    static AUTO: OnceLock<Option<GpuClient>> = OnceLock::new();
    AUTO.get_or_init(|| GpuService::start().ok().map(GpuService::detach)).clone()
}

/// Whether automatic dispatch has a usable device (starts the process-wide service on first call).
pub fn auto_gpu_available() -> bool {
    auto_client().is_some()
}

/// Cumulative telemetry of automatically dispatched GPU work on the calling thread.
pub fn auto_gpu_stats() -> GpuScopeStats {
    AUTO_STATS.with(|slot| *slot.borrow())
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
        AUTO_STATS.with(|slot| f(&mut slot.borrow_mut()));
    }
}

struct Backend {
    client: GpuClient,
    tail_threshold: usize,
    auto: bool,
}

fn backend_for(rows: usize) -> Option<Backend> {
    let scoped = ACTIVE_GPU.with(|slot| {
        slot.borrow().as_ref().map(|s| Backend { client: s.client.clone(), tail_threshold: s.tail_threshold, auto: false })
    });
    if scoped.is_some() {
        return scoped;
    }
    if rows < AUTO_GPU_MIN_ROWS {
        return None;
    }
    auto_client().map(|client| Backend { client, tail_threshold: CHIMERA_CPU_TAIL_ELEMS, auto: true })
}

pub(crate) fn record_cpu_fallback() {
    record(|s| s.cpu_fallbacks += 1);
}

struct ScopeEntry {
    client: GpuClient,
    tail_threshold: usize,
    stats: GpuScopeStats,
}

thread_local! {
    static ACTIVE_GPU: RefCell<Option<ScopeEntry>> = const { RefCell::new(None) };
}

/// Execute `f` with `client`'s GPU attached to the calling thread for `dsig-slab`'s dense
/// sum-checks and `dsig-binfield`'s `BinPcs` / `PrefixBinPcs` / `UniformPlan` (`ZKU1`)
/// commitments, openings and grinds. Returns `(result, stats)` describing the GPU work of this
/// scope alone (other threads may share the service meanwhile), or the service's error when it
/// cannot open a scope.
pub fn try_with_gpu<R>(client: &GpuClient, f: impl FnOnce() -> R) -> Result<(R, GpuScopeStats), GpuSlabError> {
    try_with_gpu_threshold(client, CHIMERA_CPU_TAIL_ELEMS, f)
}

/// [`try_with_gpu`] with an explicit Chimera GPU-to-CPU handoff threshold (default
/// [`CHIMERA_CPU_TAIL_ELEMS`] = `1,024`).
pub fn try_with_gpu_threshold<R>(
    client: &GpuClient,
    tail_threshold: usize,
    f: impl FnOnce() -> R,
) -> Result<(R, GpuScopeStats), GpuSlabError> {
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
            client: client.clone(),
            tail_threshold: tail_threshold.max(2),
            stats: GpuScopeStats::default(),
        })
    });
    let guard = Guard { prev };
    let (out, pcs_stats) = dsig_vulkan::service::with_service(client, f)?;
    let mut stats = ACTIVE_GPU.with(|slot| slot.borrow().as_ref().map_or_default(|s| s.stats));
    drop(guard);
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
) -> Option<(ServiceDenseSumcheck, bool)> {
    let Backend { client, tail_threshold, auto } = backend_for(w.len())?;
    if w.len() <= tail_threshold {
        return None;
    }
    let session = match ServiceDenseSumcheck::start_c02_with_threshold(&client, w, m, tail_threshold) {
        Ok(session) => session,
        Err(_) if auto => {
            record_cpu_fallback();
            return None;
        }
        Err(e) => panic!("Vulkan Chimera dense sumcheck start failed inside try_with_gpu scope: {e}"),
    };
    record(|s| s.dense_sessions_started += 1);
    Some((session, auto))
}

/// The packed blocks of one wiring proof on the device ([`dsig_vulkan::wiring::WiringBlocks`]).
pub(crate) struct WiringGpu {
    blocks: ServiceWiringBlocks,
    tail_threshold: usize,
    auto: bool,
    /// Whether the device builds the copy lists' entries (an explicit scope's, never an
    /// automatic session's: the host keeps every entry where it may finish on the CPU).
    pub(crate) lists: bool,
}

/// Upload the copy lists and mark the table blocks (`cover`, first and last bit) their runs
/// meet on the device, when a backend applies to a table of `words` words (`lists` gives them,
/// inside an explicit scope only: an automatic session keeps every entry on the host); `None`
/// sends the caller to the CPU, and no block marked means the host marks them all.
pub(crate) fn maybe_wiring_touch(
    words: usize,
    lists: impl FnOnce() -> (Vec<u32>, Vec<u32>, [(u32, u32, u32); 2]),
    cover: &[(u32, u32)],
) -> Option<(WiringGpu, Vec<bool>)> {
    let Backend { client, tail_threshold, auto } = backend_for(words)?;
    let lists = (!auto).then(lists);
    let copy = lists.as_ref().map(|(w, sw, factors)| CopyLists { words: w, subwords: sw, factors: *factors });
    match ServiceWiringBlocks::touch(&client, copy, cover) {
        Ok((blocks, touched)) => Some((WiringGpu { blocks, tail_threshold, auto, lists: lists.is_some() }, touched)),
        Err(_) if auto => {
            record_cpu_fallback();
            None
        }
        Err(e) => panic!("Vulkan wiring copy lists failed inside try_with_gpu scope: {e}"),
    }
}

/// Count the copy lists' runs into the `n_slots` packed blocks (`slots`, each cover block's);
/// the runs left to the host, or `None` when the host walks the lists itself.
pub(crate) fn wiring_count(gpu: &mut WiringGpu, slots: &[Option<u32>], n_slots: usize) -> Option<Vec<Overflow>> {
    match gpu.blocks.count(slots, n_slots) {
        Ok(counts) => {
            gpu.lists &= counts.overflow.is_some();
            counts.overflow.filter(|_| gpu.lists)
        }
        Err(e) => panic!("Vulkan wiring entries failed inside try_with_gpu scope: {e}"),
    }
}

/// A WordAndCo segment's step weights on the device of a scope as one block of entries by shift
/// ([`dsig_vulkan::wiring::WiringBlocks`], no copy lists): `host` gives the entries by shift and
/// their factor table; returns the block, kept for its word rounds, and each shift's 64 cross
/// sums against the segment's `words`. `None` outside a scope and below
/// [`ZEROCHECK_GPU_MIN_ROWS`] words (`host` is not called).
pub(crate) fn maybe_word_inner_block(words: &[u64], host: impl FnOnce() -> (Vec<(u32, Vec<u32>)>, Vec<BinExt>)) -> Option<(WiringGpu, PlacedBlock)> {
    if words.len() < ZEROCHECK_GPU_MIN_ROWS || words.len() > 1 << 26 {
        return None;
    }
    let Backend { client, tail_threshold, auto: false } = backend_for(words.len())? else { return None };
    let (host, tables) = host();
    let fail = |e: dsig_vulkan::Error| -> ! { panic!("Vulkan word inner block failed inside try_with_gpu scope: {e}") };
    let (blocks, _) = ServiceWiringBlocks::touch(&client, None, &[(0, (words.len() * 64 - 1) as u32)]).unwrap_or_else(|e| fail(e));
    blocks.count(&[Some(0)], 1).unwrap_or_else(|e| fail(e));
    let placed = blocks.place(vec![BlockPlan { words, host }], &tables).unwrap_or_else(|e| fail(e)).pop().expect("one block");
    Some((WiringGpu { blocks, tail_threshold, auto: false, lists: false }, placed))
}

/// Place the packed blocks on the device and return their raw groups and cross sums; `None`
/// after an automatic session's error.
pub(crate) fn wiring_place(gpu: &WiringGpu, plans: Vec<BlockPlan<'_>>, tables: &[BinExt]) -> Option<Vec<PlacedBlock>> {
    match gpu.blocks.place(plans, tables) {
        Ok(placed) => Some(placed),
        Err(_) if gpu.auto => {
            record_cpu_fallback();
            None
        }
        Err(e) => panic!("Vulkan wiring blocks failed inside try_with_gpu scope: {e}"),
    }
}

/// Start packed block `slot`'s sum-check on the device at its group `scales` and the bit point
/// `eq6`; `None` after an automatic session's error.
pub(crate) fn maybe_start_wiring_sumcheck(gpu: &WiringGpu, slot: usize, scales: &[BinExt], eq6: &[BinExt; 64]) -> Option<(ServiceDenseSumcheck, bool)> {
    let session = match gpu.blocks.sumcheck(slot, scales, eq6, gpu.tail_threshold) {
        Ok(session) => session,
        Err(_) if gpu.auto => {
            record_cpu_fallback();
            return None;
        }
        Err(e) => panic!("Vulkan wiring block sum-check failed inside try_with_gpu scope: {e}"),
    };
    record(|s| s.dense_sessions_started += 1);
    Some((session, gpu.auto))
}

/// [`maybe_start_dense_gpu`] with `m` the 64-bit `words` at a bound point `eq6` of their bit
/// variables, expanded on the device.
pub(crate) fn maybe_start_dense_gpu_on_words(
    w: &[BinExt],
    words: &[u64],
    eq6: &[BinExt; 64],
) -> Option<(ServiceDenseSumcheck, bool)> {
    let Backend { client, tail_threshold, auto } = backend_for(w.len())?;
    if w.len() <= tail_threshold {
        return None;
    }
    let session = match ServiceDenseSumcheck::start_c02_on_words_with_threshold(&client, w, words, eq6, tail_threshold) {
        Ok(session) => session,
        Err(_) if auto => {
            record_cpu_fallback();
            return None;
        }
        Err(e) => panic!("Vulkan dense sumcheck start failed inside try_with_gpu scope: {e}"),
    };
    record(|s| s.dense_sessions_started += 1);
    Some((session, auto))
}

/// Regions of the outer zerocheck from this many rows keep their tables on the GPU.
pub const ZEROCHECK_GPU_MIN_ROWS: usize = 1 << 14;

/// Rows at which a GPU zerocheck region hands its tables to the CPU.
pub const ZEROCHECK_CPU_TAIL_ROWS: usize = 1 << 10;

/// The client of the calling thread's [`try_with_gpu`] scope, for work that runs on the GPU only
/// inside one.
fn scoped_client() -> Option<GpuClient> {
    ACTIVE_GPU.with(|slot| slot.borrow().as_ref().map(|s| s.client.clone()))
}

/// Upload a packed zerocheck region's words (one a row a side) inside a scope, from
/// [`ZEROCHECK_GPU_MIN_ROWS`] rows: for its bit sums and then its session, from the same words.
pub(crate) fn maybe_upload_zerocheck_words(a: &[u64], b: &[u64], c: &[u64]) -> Option<ServiceZerocheckWords> {
    if a.len() < ZEROCHECK_GPU_MIN_ROWS {
        return None;
    }
    let client = scoped_client()?;
    Some(ServiceZerocheckWords::upload(&client, a, b, c).unwrap_or_else(|e| panic!("Vulkan zerocheck words failed inside try_with_gpu scope: {e}")))
}

/// A packed region's 729 bit sums on the device that holds its words
/// ([`dsig_vulkan::zerocheck::ZerocheckWords::bit_sums`]).
pub(crate) fn zerocheck_bit_sums(words: &ServiceZerocheckWords, lo: &[BinExt], hi: &[BinExt], live: Option<(&[u64], u32)>) -> Vec<BinExt> {
    let (sums, ms) = words.bit_sums(lo, hi, live).unwrap_or_else(|e| panic!("Vulkan zerocheck bit sums failed inside try_with_gpu scope: {e}"));
    record_zerocheck_kernel_ms(ms);
    sums
}

/// Start a GPU zerocheck region from packed words (one a row) at the bit point `eq6`, inside a
/// scope and from [`ZEROCHECK_GPU_MIN_ROWS`] rows; from `words` when the device holds them.
pub(crate) fn maybe_start_zerocheck_words(
    words: Option<ServiceZerocheckWords>,
    a: &[u64],
    b: &[u64],
    c: &[u64],
    eq6: &[BinExt; 64],
) -> Option<ServiceZerocheck> {
    if a.len() < ZEROCHECK_GPU_MIN_ROWS {
        return None;
    }
    let client = scoped_client()?;
    let session = match words {
        Some(words) => words.start(eq6),
        None => ServiceZerocheck::start_words(&client, a, b, c, eq6),
    }
    .unwrap_or_else(|e| panic!("Vulkan zerocheck start failed inside try_with_gpu scope: {e}"));
    record(|s| s.zerocheck_regions += 1);
    Some(session)
}

/// [`maybe_start_zerocheck_words`] for a region weighed by `eq(tau, row)` on its live rows
/// (`dsig_vulkan::zerocheck::GpuZerocheck::start_words_live`): `factors` gives `eq`'s low and high
/// factor tables, `live` the mask of period `2^period_log`. The device builds the weight, folds it
/// with the tables and returns each round's message.
#[allow(clippy::too_many_arguments)]
pub(crate) fn maybe_start_zerocheck_words_live(
    words: Option<ServiceZerocheckWords>,
    a: &[u64],
    b: &[u64],
    c: &[u64],
    eq6: &[BinExt; 64],
    factors: impl FnOnce() -> (Vec<BinExt>, Vec<BinExt>),
    live: &[u64],
    period_log: u32,
) -> Option<ServiceZerocheck> {
    if a.len() < ZEROCHECK_GPU_MIN_ROWS {
        return None;
    }
    let client = scoped_client()?;
    let session = match words {
        Some(words) => words.start_live(eq6, factors(), live, period_log),
        None => ServiceZerocheck::start_words_live(&client, a, b, c, eq6, factors(), live, period_log),
    }
    .unwrap_or_else(|e| panic!("Vulkan zerocheck start failed inside try_with_gpu scope: {e}"));
    record(|s| s.zerocheck_regions += 1);
    Some(session)
}

/// Rows from which a skip-zerocheck region (`crate::skip`) runs on the GPU of a scope: its
/// products on the coset, then its row rounds until [`ZEROCHECK_CPU_TAIL_ROWS`]. Below it the
/// CPU's whole region is faster: the bank step's small ArxCo region (216 slots, hbox RADV, load 2)
/// took 0.2 + 3.3 + 1.4 ms on the CPU (operand words, products, row rounds) against 2.8 + 1.1 +
/// 3.1 ms on the GPU, whose operand kernel is one dependent chain of the program's ops (about 2 ms
/// for SHA-512) and whose row rounds pay a device round trip each.
pub const SKIP_GPU_MIN_ROWS: usize = 1 << 17;

/// Upload a skip-zerocheck region's rows (two words a row) inside a scope, from
/// [`SKIP_GPU_MIN_ROWS`] rows.
pub(crate) fn maybe_start_skip(a: &[u64], b: &[u64], tables: &SkipTables) -> Option<ServiceSkip> {
    if a.len() / 2 < SKIP_GPU_MIN_ROWS {
        return None;
    }
    let client = scoped_client()?;
    let session =
        ServiceSkip::start(&client, a, b, tables).unwrap_or_else(|e| panic!("Vulkan skip zerocheck start failed inside try_with_gpu scope: {e}"));
    record(|s| s.skip_regions += 1);
    Some(session)
}

/// Evaluate an ARX program's operand rows (`kp` words a group, `groups` groups, two words a row)
/// on the device of a scope from its sub-slot segments, from [`SKIP_GPU_MIN_ROWS`] rows; `program`
/// gives the program's device words (`crate::arx`), `None` for a program whose live registers do
/// not fit the kernel's slots.
pub(crate) fn maybe_start_skip_program(
    program: impl FnOnce() -> Option<Vec<u32>>,
    seg_a: &[u64],
    seg_b: &[u64],
    groups: usize,
    kp: usize,
) -> Option<ServiceSkip> {
    if kp * groups / 2 < SKIP_GPU_MIN_ROWS {
        return None;
    }
    let client = scoped_client()?;
    let program = program()?;
    let session = ServiceSkip::from_program(&client, &program, seg_a, seg_b, groups, kp, &crate::skip::domain().gpu_tables())
        .unwrap_or_else(|e| panic!("Vulkan ARX operand rows failed inside try_with_gpu scope: {e}"));
    record(|s| s.skip_regions += 1);
    Some(session)
}

pub(crate) fn record_skip_kernel_ms(ms: f64) {
    record(|s| s.skip_gpu_kernel_ms += ms);
}

pub(crate) fn record_zerocheck_kernel_ms(ms: f64) {
    record(|s| s.zerocheck_gpu_kernel_ms += ms);
}

/// [`maybe_start_dense_gpu`] with `w` built on the device from `streams` and `m` the words at
/// `eq6` (the claim batch).
/// `streams` is built only when a backend applies, and returned for an automatic session's CPU
/// finish.
pub(crate) fn maybe_start_dense_gpu_streams(
    n: usize,
    streams: impl FnOnce() -> dsig_vulkan::sumcheck::WeightStreams,
    words: &[u64],
    eq6: &[BinExt; 64],
) -> Option<(ServiceDenseSumcheck, bool, dsig_vulkan::sumcheck::WeightStreams)> {
    let Backend { client, tail_threshold, auto } = backend_for(n)?;
    if n <= tail_threshold {
        return None;
    }
    let streams = streams();
    let session = match ServiceDenseSumcheck::start_c02_streams_with_threshold(&client, &streams, words, eq6, tail_threshold) {
        Ok(session) => session,
        Err(_) if auto => {
            record_cpu_fallback();
            return None;
        }
        Err(e) => panic!("Vulkan dense sumcheck start failed inside try_with_gpu scope: {e}"),
    };
    record(|s| s.dense_sessions_started += 1);
    Some((session, auto, streams))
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
) -> Option<(ServiceDenseSumcheck, bool)> {
    if w.len() < POINTER_LINK_BATCH_MIN_ELEMS {
        return None;
    }
    let Backend { client, tail_threshold, auto } = backend_for(w.len())?;
    let eff_tail = tail_threshold.max(2048);
    if w.len() <= eff_tail {
        return None;
    }
    let session = match ServiceDenseSumcheck::start_fused_round0_with_threshold(&client, w, m, eff_tail) {
        Ok(session) => session,
        Err(_) if auto => {
            record_cpu_fallback();
            return None;
        }
        Err(e) => panic!(
            "Vulkan PointerLinkCo batch sumcheck start failed inside try_with_gpu scope: {e}"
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
) -> Option<(ServicePointerLinkRowSumcheck, bool)> {
    let rows = v_scaled.len();
    if rows < POINTER_LINK_ROW_MIN_ROWS || chunks.is_empty() || chunks.len() > MAX_POINTER_LINK_CHUNKS {
        return None;
    }
    let Backend { client, tail_threshold, auto } = backend_for(rows)?;
    let eff_tail = tail_threshold.max(POINTER_LINK_ROW_CPU_TAIL);
    if rows <= eff_tail {
        return None;
    }
    let session = match ServicePointerLinkRowSumcheck::start_with_threshold(
        &client,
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
            "Vulkan PointerLinkCo row sumcheck start failed inside try_with_gpu scope: {e}"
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
