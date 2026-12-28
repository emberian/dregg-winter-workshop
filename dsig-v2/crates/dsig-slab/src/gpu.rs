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
//! device paths (its dense sum-checks, wiring blocks, zerocheck and skip regions, resident table,
//! ARX slots) then run as jobs on the service's device, with no CPU fallback inside.
//!
//! Outside a scope a prover runs on the CPU, unless automatic dispatch is asked for
//! ([`set_gpu_policy`]`(`[`GpuPolicy::Auto`]`)`, or `DSIG_SLAB_GPU=auto`): then the dense
//! sum-checks and wiring blocks of at least [`AUTO_GPU_MIN_ROWS`] words go to one process-wide
//! service, started on first use, and finish on the CPU when it errs ([`auto_gpu_stats`] counts
//! them). Without either, the policy is [`GpuPolicy::Off`].

use std::cell::RefCell;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU8, Ordering};

use dsig_binfield::ChallengeField;
pub use dsig_vulkan;
pub use dsig_vulkan::binpcs::{BinPcsGpuStats, GpuBinPcsAccelerator};
pub use dsig_vulkan::pointer_link::{MAX_POINTER_LINK_CHUNKS, POINTER_LINK_ROW_CPU_TAIL, PointerLinkRowStats};
pub use dsig_vulkan::service::{
    GpuClient, GpuService, Pending, ServiceBlockPlan as BlockPlan, ServiceDenseSumcheck, ServicePointerLinkRowSumcheck, ServiceSkip, ServiceTable,
    ServiceWiringBlocks, ServiceWords, ServiceZerocheck, ServiceZerocheckWords, TableOrder,
};
pub use dsig_vulkan::skip::SkipTables;
pub use dsig_vulkan::{Device, TransferStats, VulkanError};
use dsig_vulkan::sumcheck::{CHIMERA_CPU_TAIL_ELEMS, SumcheckStats};
pub use dsig_vulkan::wiring::{BlockExpand, CopyLists, EntryCounts, Overflow, PlacedBlock, RAW_OTHER, RowTerms};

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
    /// Sum-checks and zerocheck regions with a table longer than any buffer of the device ([`device_holds`]), and
    /// lookup rows that pass that or the room left on it ([`check_pointer_link_row_limits`]): the host ran them.
    pub tables_too_long: usize,
    /// Proofs whose commitment needs more memory than the device has: the host made them from beginning to end ([`reserve_commit`]).
    pub proofs_on_the_host: usize,
    /// Regions whose rows the device evaluated from the resident table, and segments whose lanes it folded.
    pub lane_row_regions: usize,
    pub lane_folds: usize,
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
    /// Never open or use a device outside an explicit scope (the default).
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

/// `DSIG_SLAB_GPU=auto` (or `on`, `1`, `gpu`) asks for [`GpuPolicy::Auto`]; anything else, or
/// nothing, is [`GpuPolicy::Off`].
fn env_policy() -> GpuPolicy {
    static ENV: OnceLock<GpuPolicy> = OnceLock::new();
    *ENV.get_or_init(|| match std::env::var("DSIG_SLAB_GPU") {
        Ok(v) if matches!(v.trim().to_ascii_lowercase().as_str(), "auto" | "on" | "1" | "gpu") => GpuPolicy::Auto,
        _ => GpuPolicy::Off,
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

/// Whether one buffer of the device holds `elems` elements of the wider field. It is asked before any work on them
/// starts; what does not fit is the host's from beginning to end, and nothing returns there after an error.
fn device_holds(client: &GpuClient, elems: usize) -> bool {
    elems as u64 * dsig_binfield::BIN_EXT_BYTES as u64 <= client.info().max_storage_buffer_range as u64
}

/// The device a sum-check over `rows` rows runs on here: a scope's, or automatic dispatch's.
fn backend_for(rows: usize) -> Option<Backend> {
    let backend = attached(rows)?;
    let holds = device_holds(&backend.client, rows);
    if !holds {
        record(|s| s.tables_too_long += 1);
    }
    holds.then_some(backend)
}

fn attached(rows: usize) -> Option<Backend> {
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
pub(crate) fn maybe_start_dense_gpu<E: ChallengeField>(w: &[E], m: &[E]) -> Option<(ServiceDenseSumcheck<E>, bool)> {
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

thread_local! {
    /// The resident tables of the slab provers on this thread, each with the host table it copies
    /// (its first word's address and its length), innermost last.
    static RESIDENT: RefCell<Vec<(usize, usize, std::rc::Rc<ServiceTable>)>> = const { RefCell::new(Vec::new()) };
}

/// A slab prover's resident table on the device of its scope: the logical table `words`,
/// uploaded once ([`ServiceTable`]); while the guard lives, [`resident_table`] finds it from the
/// prover's `Bits` (whose `words` are this same table), so coprocessors read their ranges on the
/// device instead of uploading them. Only inside an explicit scope, and only from
/// [`ZEROCHECK_GPU_MIN_ROWS`] words.
/// `zero` names ranges (`(first word, words)`, sorted) the host left zero and a device job
/// writes, which the device zeroes instead of receiving them ([`ServiceTable::upload`]).
pub(crate) fn maybe_resident_table(words: &[u64], zero: &[(usize, usize)]) -> Option<ResidentGuard> {
    if !table_goes_to_device(words.len()) {
        return None;
    }
    let client = scoped_client()?;
    let table = ServiceTable::upload(&client, words, zero).unwrap_or_else(|e| panic!("Vulkan resident table upload failed inside try_with_gpu scope: {e}"));
    let key = (words.as_ptr() as usize, words.len());
    RESIDENT.with(|r| r.borrow_mut().push((key.0, key.1, std::rc::Rc::new(table))));
    Some(ResidentGuard { key, thread: std::thread::current().id() })
}

/// Whether [`maybe_resident_table`] takes a table of `words` words here.
pub(crate) fn table_goes_to_device(words: usize) -> bool {
    words >= ZEROCHECK_GPU_MIN_ROWS && scoped_client().is_some_and(|client| resident_table_fits(client.info(), words))
}

// ServiceTable binds the entire slab. Larger slabs must fill every slot on the host
// so the attached accelerator can commit the words in several coefficient buffers.
fn resident_table_fits(info: &dsig_vulkan::DeviceInfo, words: usize) -> bool {
    words <= info.max_storage_buffer_range as usize / size_of::<u64>()
}

/// Words a device job reads ([`table_range`]): a range of a resident table, or the host's.
pub(crate) struct TableRange<'a> {
    table: Option<(std::rc::Rc<ServiceTable>, usize)>,
    words: &'a [u64],
}

impl TableRange<'_> {
    pub(crate) fn words(&self) -> ServiceWords<'_> {
        match &self.table {
            Some((t, at)) => t.slice(*at, self.words.len()),
            None => ServiceWords::Host(self.words),
        }
    }
}

/// `words` as a device job reads them: the range of a resident table on this thread whose host
/// copy holds them (a slab prover's table outlives its guard and is never written after its
/// commitment, so a slice inside it is that range of the table), else lent by the host.
pub(crate) fn table_range(words: &[u64]) -> TableRange<'_> {
    let (start, end) = (words.as_ptr() as usize, words.as_ptr() as usize + 8 * words.len());
    let table = RESIDENT.with(|r| {
        r.borrow().iter().rev().find(|e| e.0 <= start && end <= e.0 + 8 * e.1).map(|e| (e.2.clone(), (start - e.0) / 8))
    });
    TableRange { table, words }
}

/// [`table_range`] when a resident table of this thread holds `words`.
fn resident_range(words: &[u64]) -> Option<TableRange<'_>> {
    Some(table_range(words)).filter(|r| r.table.is_some())
}

/// Commit a resident table on the device of its scope ([`ServiceTable::commit`]).
pub(crate) fn commit_resident(
    guard: &ResidentGuard,
    params: &dsig_binfield::pcs::BinPcsParams,
    order: TableOrder,
) -> (dsig_binfield::pcs::BinCommitment, dsig_binfield::pcs::BinProverState) {
    let table = guarded_table(guard);
    let (commitment, state) = table.commit(params, order).unwrap_or_else(|e| panic!("Vulkan resident table commit failed inside try_with_gpu scope: {e}"));
    (commitment.clone(), dsig_binfield::pcs::BinProverState::from_accelerated(params.clone(), commitment, state))
}

/// The resident table of `guard`.
fn guarded_table(guard: &ResidentGuard) -> std::rc::Rc<ServiceTable> {
    RESIDENT.with(|r| r.borrow().iter().rev().find(|e| (e.0, e.1) == guard.key).map(|e| e.2.clone())).expect("the guard's resident table")
}

pub use dsig_vulkan::skip::ArxRunPart;

/// One ARX program's instances for [`arx_runs`]: the words of its device run program, each
/// instance's input and output codes, its parts, its instances and the live ones among them.
pub(crate) struct ArxRun {
    pub program: Vec<u32>,
    pub codes_in: Vec<u32>,
    pub codes_out: Vec<u32>,
    pub parts: Vec<ArxRunPart>,
    pub instances: usize,
    pub live: usize,
}

/// ARX programs' slots written into the resident table of `guard` on its device
/// (`dsig_vulkan`'s `arx_run.comp`), each instance's inputs read from the witness words the table
/// holds (the runs' codes index the table); per run the bits of the instances whose outputs
/// differ from their port words.
pub(crate) fn arx_runs(guard: &ResidentGuard, runs: &[ArxRun]) -> Vec<Vec<u32>> {
    let client = scoped_client().expect("a resident table lives inside a scope");
    let table = guarded_table(guard);
    let fail = |e: dsig_vulkan::Error| -> ! { panic!("Vulkan ARX slots failed inside try_with_gpu scope: {e}") };
    runs.iter()
        .map(|r| {
            let (bits, ms) = dsig_vulkan::service::arx_run(&client, &r.program, &table, &r.codes_in, &r.codes_out, &table, &r.parts, r.instances, r.live)
                .unwrap_or_else(|e| fail(e));
            record_skip_kernel_ms(ms);
            bits
        })
        .collect()
}

/// Words `at .. at + out.len()` of the resident table of `guard`, into `out`.
pub(crate) fn download_resident(guard: &ResidentGuard, at: usize, out: &mut [u64]) {
    guarded_table(guard).download_into(at, out).unwrap_or_else(|e| panic!("Vulkan resident table download failed inside try_with_gpu scope: {e}"));
}

/// A slab prover's registration of its resident table ([`maybe_resident_table`]); dropping it
/// frees the device copy. `Send + Sync` like the prover that holds it: it is only the key.
pub(crate) struct ResidentGuard {
    key: (usize, usize),
    thread: std::thread::ThreadId,
}

impl Drop for ResidentGuard {
    fn drop(&mut self) {
        assert_eq!(std::thread::current().id(), self.thread, "a slab prover with a resident table ends on its scope's thread");
        RESIDENT.with(|r| {
            let mut r = r.borrow_mut();
            if let Some(i) = r.iter().rposition(|e| (e.0, e.1) == self.key) {
                r.remove(i);
            }
        });
    }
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
/// ([`dsig_vulkan::wiring::WiringBlocks`], no copy lists): `expand` gives the entries by shift,
/// which the device writes from their compact description ([`BlockExpand`]), and their factor
/// table; returns the block, kept for its word rounds, and each shift's 64 cross sums against the
/// segment's `words`. `None` outside a scope and below [`ZEROCHECK_GPU_MIN_ROWS`] words
/// (`expand` is not called).
pub(crate) fn maybe_word_inner_block<'s, E: ChallengeField>(words: &[u64], expand: impl FnOnce() -> (BlockExpand<'s>, Vec<E>)) -> Option<(WiringGpu, PlacedBlock<E>)> {
    if words.len() < ZEROCHECK_GPU_MIN_ROWS || words.len() > 1 << 26 {
        return None;
    }
    let Backend { client, tail_threshold, auto: false } = backend_for(words.len())? else { return None };
    let (expand, tables) = expand();
    let fail = |e: dsig_vulkan::Error| -> ! { panic!("Vulkan word inner block failed inside try_with_gpu scope: {e}") };
    let (blocks, _) = ServiceWiringBlocks::touch(&client, None, &[(0, (words.len() * 64 - 1) as u32)]).unwrap_or_else(|e| fail(e));
    blocks.count(&[Some(0)], 1).unwrap_or_else(|e| fail(e));
    let range = table_range(words);
    let placed = blocks.place(vec![BlockPlan { words: range.words(), host: Vec::new(), expand: Some(expand) }], &tables).unwrap_or_else(|e| fail(e)).pop().expect("one block");
    Some((WiringGpu { blocks, tail_threshold, auto: false, lists: false }, placed))
}

/// Place the packed blocks on the device and return their raw groups and cross sums; `None`
/// after an automatic session's error.
pub(crate) fn wiring_place<E: ChallengeField>(gpu: &WiringGpu, plans: Vec<BlockPlan<'_>>, tables: &[E]) -> Option<Vec<PlacedBlock<E>>> {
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
pub(crate) fn maybe_start_wiring_sumcheck<E: ChallengeField>(gpu: &WiringGpu, slot: usize, scales: &[E], eq6: &[E; 64]) -> Option<(ServiceDenseSumcheck<E>, bool)> {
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

/// Packed block `slot`'s weights at its group `scales`, built on the device that holds the block
/// and brought back ([`ServiceWiringBlocks::weights`]); `None` after an automatic session's error.
pub(crate) fn wiring_weights<E: ChallengeField>(gpu: &WiringGpu, slot: usize, scales: &[E]) -> Option<Vec<E>> {
    match gpu.blocks.weights(slot, scales) {
        Ok(w) => Some(w),
        Err(_) if gpu.auto => {
            record_cpu_fallback();
            None
        }
        Err(e) => panic!("Vulkan wiring block weights failed inside try_with_gpu scope: {e}"),
    }
}

/// [`maybe_start_dense_gpu`] with `m` the 64-bit `words` at a bound point `eq6` of their bit
/// variables, expanded on the device.
pub(crate) fn maybe_start_dense_gpu_on_words<E: ChallengeField>(
    w: &[E],
    words: &[u64],
    eq6: &[E; 64],
) -> Option<(ServiceDenseSumcheck<E>, bool)> {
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
/// Whether this thread runs inside a scope ([`try_with_gpu`]).
pub(crate) fn in_scope() -> bool {
    scoped_client().is_some()
}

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

/// The three sides of a word system's rows in every lane of `seg` (`rows` gives the program,
/// `None` for one the device does not run), evaluated on the device that holds `seg` in a resident
/// table of this thread, for a zerocheck region. `None` where no resident table holds it.
pub(crate) fn maybe_lane_rows(
    seg: &[u64],
    lane_stride: usize,
    lanes: usize,
    row_vars: usize,
    rows: impl FnOnce() -> Option<dsig_vulkan::zerocheck::LaneRows>,
) -> Option<ServiceZerocheckWords> {
    let client = scoped_client()?;
    if !device_holds(&client, 3 * (lanes << row_vars)) {
        return None;
    }
    let range = resident_range(seg)?;
    let (words, ms) = ServiceZerocheckWords::from_lanes(&client, range.words(), rows()?, lane_stride, lanes, row_vars)
        .unwrap_or_else(|e| panic!("Vulkan lane rows failed inside try_with_gpu scope: {e}"));
    record_zerocheck_kernel_ms(ms);
    record(|s| s.lane_row_regions += 1);
    Some(words)
}

/// Bits of a segment from which its lanes are folded on the device that holds it
/// ([`maybe_lane_fold`]): a job is a round trip of a few tenths of a millisecond, the host folds
/// a megabyte in about that.
const LANE_FOLD_MIN_BITS: usize = 1 << 23;

/// A segment's lanes (`slot_words` words each) folded at the weights `eq`, one a lane, on the
/// device that holds the segment in a resident table of this thread: entry `64 w + b` is the sum
/// of the weights of the lanes whose bit `b` of word `w` is set. `None` elsewhere.
pub(crate) fn maybe_lane_fold<E: dsig_binfield::ChallengeField>(seg: &[u64], slot_words: usize, eq: impl FnOnce() -> Vec<E>) -> Option<Vec<E>> {
    if seg.len() * 64 < LANE_FOLD_MIN_BITS || resident_range(seg).is_none() {
        return None;
    }
    let eq = eq();
    assert_eq!(eq.len() * slot_words, seg.len(), "one weight a lane");
    let folded = maybe_fold_slots(seg, slot_words, &eq)?;
    record(|s| s.lane_folds += 1);
    Some(folded)
}

/// A packed region's 729 bit sums on the device that holds its words
/// ([`dsig_vulkan::zerocheck::ZerocheckWords::bit_sums`]).
pub(crate) fn zerocheck_bit_sums<E: ChallengeField>(words: &ServiceZerocheckWords, lo: &[E], hi: &[E]) -> Vec<E> {
    let (sums, ms) = words.bit_sums(lo, hi, None).unwrap_or_else(|e| panic!("Vulkan zerocheck bit sums failed inside try_with_gpu scope: {e}"));
    record_zerocheck_kernel_ms(ms);
    sums
}

/// Start a GPU zerocheck region from packed words (one a row) at the bit point `eq6`, inside a
/// scope and from [`ZEROCHECK_GPU_MIN_ROWS`] rows; from `words` when the device holds them.
pub(crate) fn maybe_start_zerocheck_words<E: ChallengeField>(
    words: Option<ServiceZerocheckWords>,
    a: &[u64],
    b: &[u64],
    c: &[u64],
    eq6: &[E; 64],
) -> Option<ServiceZerocheck<E>> {
    if words.is_none() && a.len() < ZEROCHECK_GPU_MIN_ROWS {
        return None;
    }
    let client = scoped_client()?;
    // The three sides are one buffer.
    if !device_holds(&client, 3 * words.as_ref().map_or(a.len(), ServiceZerocheckWords::rows)) {
        assert!(!a.is_empty(), "rows evaluated on the device have tables that fit it");
        record(|s| s.tables_too_long += 1);
        return None;
    }
    let session = match words {
        Some(words) => words.start(eq6),
        None => ServiceZerocheck::start_words(&client, a, b, c, eq6),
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
/// Whether ArxCo's operand rows of a part of `rows` rows are evaluated on the device
/// ([`maybe_start_skip_program`], given a device program): inside a scope, from
/// [`SKIP_GPU_MIN_ROWS`] rows.
pub(crate) fn skip_rows_on_device(rows: usize) -> bool {
    rows / 2 >= SKIP_GPU_MIN_ROWS && scoped_client().is_some()
}

/// Whether a segment of `bits` bits has its blocks folded on the device ([`maybe_fold_slots`]).
pub(crate) fn fold_slots_on_device(bits: usize) -> bool {
    bits >= FOLD_GPU_MIN_BITS && scoped_client().is_some()
}

pub(crate) fn maybe_start_skip_program(
    program: impl FnOnce() -> Option<Vec<u32>>,
    seg_a: &[u64],
    seg_b: &[u64],
    groups: usize,
    kp: usize,
) -> Option<ServiceSkip> {
    if !skip_rows_on_device(kp * groups) {
        return None;
    }
    let client = scoped_client()?;
    let program = program()?;
    let (ra, rb) = (table_range(seg_a), table_range(seg_b));
    let session = ServiceSkip::from_program(&client, &program, ra.words(), rb.words(), groups, kp, &crate::skip::domain().gpu_tables())
        .unwrap_or_else(|e| panic!("Vulkan ARX operand rows failed inside try_with_gpu scope: {e}"));
    record(|s| s.skip_regions += 1);
    Some(session)
}

/// Bits a segment holds from which its blocks are folded on the device of a scope
/// ([`maybe_fold_slots`]).
pub const FOLD_GPU_MIN_BITS: usize = 1 << 20;

/// ArxCo's sub-slots folded at the row point on the device of a scope (`dsig_vulkan`'s
/// `slab_fold_slots.comp`, bit-identical to `crate::arx`'s host fold): the blocks of
/// `slot_words` words of `seg` at the weights `eq`, read from the prover's resident table when it
/// holds them. `None` outside a scope and below [`FOLD_GPU_MIN_BITS`].
pub(crate) fn maybe_fold_slots<E: ChallengeField>(seg: &[u64], slot_words: usize, eq: &[E]) -> Option<Vec<E>> {
    if !fold_slots_on_device(eq.len() * slot_words * 64) {
        return None;
    }
    let client = scoped_client()?;
    let range = table_range(&seg[..eq.len() * slot_words]);
    let (out, ms) = dsig_vulkan::service::fold_slots(&client, range.words(), slot_words, eq)
        .unwrap_or_else(|e| panic!("Vulkan sub-slot fold failed inside try_with_gpu scope: {e}"));
    record_skip_kernel_ms(ms);
    Some(out)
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
pub(crate) fn maybe_start_dense_gpu_streams<E: ChallengeField>(
    n: usize,
    streams: impl FnOnce() -> dsig_vulkan::sumcheck::WeightStreams<E>,
    words: &[u64],
    eq6: &[E; 64],
) -> Option<(ServiceDenseSumcheck<E>, bool, dsig_vulkan::sumcheck::WeightStreams<E>)> {
    let Backend { client, tail_threshold, auto } = backend_for(n)?;
    if n <= tail_threshold {
        return None;
    }
    let streams = streams();
    let range = table_range(words);
    let session = match ServiceDenseSumcheck::start_c02_streams_with_threshold(&client, &streams, range.words(), eq6, tail_threshold) {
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
pub(crate) fn maybe_start_pointer_link_batch_gpu<E: ChallengeField>(w: &[E], m: &[E]) -> Option<(ServiceDenseSumcheck<E>, bool)> {
    if w.len() < POINTER_LINK_BATCH_MIN_ELEMS {
        return None;
    }
    let Backend { client, tail_threshold, auto } = backend_for(w.len())?;
    let eff_tail = tail_threshold.max(2048);
    if w.len() <= eff_tail {
        return None;
    }
    // Multiple segments of a shared batch can be resident at once. Charge the two
    // tables, their half-size successors and the four-element scratch buffer.
    let bucket = |n: usize| dsig_vulkan::buffer_bytes(client.info(), n as u64 * E::BYTES as u64);
    let need = 2 * (bucket(w.len()) + bucket(w.len() / 2)) + bucket(4);
    if need > client.available_bytes() {
        record(|s| s.tables_too_long += 1);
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

/// The device's session of a `PointerLinkCo` row sum-check.
pub(crate) type RowSession<E> = ServicePointerLinkRowSumcheck<E>;

/// Why the GPU declined a `PointerLinkCo` row sum-check before dense host tables were allocated.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RowGpuRefusal {
    TooFewVars { vars: usize },
    TooFewRows { rows: usize, min_rows: usize },
    WithinCpuTail { rows: usize, eff_tail: usize },
    UnsupportedChunks { chunks: usize, max_chunks: usize },
    MissingSubgroup32,
    RowsExceedU32 { rows: usize },
    BufferExceedsDeviceLimit { cur_bytes: u64, limit: u64 },
    InsufficientVram { need_bytes: u64, available_bytes: u64 },
}

impl core::fmt::Display for RowGpuRefusal {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::TooFewVars { vars } => write!(f, "row_vars={vars} < 2"),
            Self::TooFewRows { rows, min_rows } => write!(f, "rows={rows} < min {min_rows}"),
            Self::WithinCpuTail { rows, eff_tail } => write!(f, "rows={rows} <= cpu tail {eff_tail}"),
            Self::UnsupportedChunks { chunks, max_chunks } => write!(f, "chunks={chunks} outside 1..={max_chunks}"),
            Self::MissingSubgroup32 => write!(f, "device lacks VK_EXT_subgroup_size_control (subgroup size 32)"),
            Self::RowsExceedU32 { rows } => write!(f, "rows={rows} exceeds u32"),
            Self::BufferExceedsDeviceLimit { cur_bytes, limit } => {
                write!(f, "packed row buffer {cur_bytes} B exceeds max_storage_buffer_range {limit} B")
            }
            Self::InsufficientVram { need_bytes, available_bytes } => {
                write!(f, "session needs {need_bytes} B VRAM, only {available_bytes} B available")
            }
        }
    }
}

/// Pure pre-flight eligibility check matching `GpuPointerLinkRowSumcheck::start_with_threshold`
/// exactly: returns the effective CPU handoff tail on acceptance, or the exact refusal reason.
pub(crate) fn check_pointer_link_row_limits<E: ChallengeField>(
    info: &dsig_vulkan::DeviceInfo,
    available_bytes: u64,
    tail_threshold: usize,
    vars: usize,
    chunks: usize,
    en_all_one: bool,
) -> Result<usize, RowGpuRefusal> {
    if vars < 2 {
        return Err(RowGpuRefusal::TooFewVars { vars });
    }
    if chunks == 0 || chunks > MAX_POINTER_LINK_CHUNKS {
        return Err(RowGpuRefusal::UnsupportedChunks { chunks, max_chunks: MAX_POINTER_LINK_CHUNKS });
    }
    if !info.has_subgroup_size_control_32 {
        return Err(RowGpuRefusal::MissingSubgroup32);
    }
    let Some(rows) = 1usize.checked_shl(vars as u32) else {
        return Err(RowGpuRefusal::RowsExceedU32 { rows: usize::MAX });
    };
    if rows < POINTER_LINK_ROW_MIN_ROWS {
        return Err(RowGpuRefusal::TooFewRows { rows, min_rows: POINTER_LINK_ROW_MIN_ROWS });
    }
    let eff_tail = tail_threshold.max(POINTER_LINK_ROW_CPU_TAIL).max(64);
    if rows <= eff_tail {
        return Err(RowGpuRefusal::WithinCpuTail { rows, eff_tail });
    }
    if u32::try_from(rows).is_err() {
        return Err(RowGpuRefusal::RowsExceedU32 { rows });
    }
    let num_tables = (if en_all_one { 1usize } else { 2 }) + 2 * chunks;
    let limit = info.max_storage_buffer_range as u64;
    let cur_bytes = (num_tables as u64)
        .checked_mul(rows as u64)
        .and_then(|n| n.checked_mul(E::BYTES as u64))
        .unwrap_or(u64::MAX);
    let Some((_, total_bytes)) = dsig_vulkan::pointer_link::row_session_bytes::<E>(info, rows, chunks, en_all_one) else {
        return Err(RowGpuRefusal::BufferExceedsDeviceLimit { cur_bytes, limit });
    };
    if total_bytes > available_bytes {
        return Err(RowGpuRefusal::InsufficientVram { need_bytes: total_bytes, available_bytes });
    }
    Ok(eff_tail)
}

/// Pre-flight approved GPU backend for a `PointerLinkCo` row sum-check.
pub(crate) struct RowGpuPlan {
    client: GpuClient,
    eff_tail: usize,
    auto: bool,
}

/// Exact pre-flight check for a `PointerLinkCo` row sum-check (`2^vars` rows, `chunks` chunks,
/// `en_all_one`) called **before** `RowProver::new` materializes dense row tables on the host.
/// Logs explicit refusal reasons under `DSIG_SLAB_TRACE=1`.
pub(crate) fn preflight_pointer_link_row_gpu<E: ChallengeField>(
    vars: usize,
    chunks: usize,
    en_all_one: bool,
) -> Option<RowGpuPlan> {
    let rows = 1usize.checked_shl(vars as u32)?;
    let Backend { client, tail_threshold, auto } = attached(rows)?;
    let avail = client.available_bytes();
    match check_pointer_link_row_limits::<E>(client.info(), avail, tail_threshold, vars, chunks, en_all_one) {
        Ok(eff_tail) => Some(RowGpuPlan { client, eff_tail, auto }),
        Err(why) => {
            if matches!(
                why,
                RowGpuRefusal::BufferExceedsDeviceLimit { .. }
                    | RowGpuRefusal::InsufficientVram { .. }
                    | RowGpuRefusal::RowsExceedU32 { .. }
            ) {
                record(|s| s.tables_too_long += 1);
            }
            if crate::slab::trace_enabled() {
                eprintln!(
                    "[slab] pointer_link row GPU refused (vars={vars}, rows={rows}, chunks={chunks}, en_all_one={en_all_one}, field_bytes={}, auto={auto}): {why}",
                    E::BYTES
                );
            }
            None
        }
    }
}

/// Start a pre-flighted GPU `PointerLinkCo` Gruen row-sumcheck session (fusing upload + round 0 eval).
pub(crate) fn start_pointer_link_row_gpu<E: ChallengeField>(
    plan: RowGpuPlan,
    v_scaled: &[E],
    chunks: &[Vec<E>],
    mirrors: &[Vec<E>],
    en: Option<&[E]>,
    tau_rest_round0: &[E],
) -> Option<(ServicePointerLinkRowSumcheck<E>, bool)> {
    let session = match ServicePointerLinkRowSumcheck::start_with_threshold(
        &plan.client,
        v_scaled,
        chunks,
        mirrors,
        en,
        tau_rest_round0,
        plan.eff_tail,
    ) {
        Ok(session) => session,
        Err(e) if plan.auto => {
            if crate::slab::trace_enabled() {
                eprintln!(
                    "[slab] pointer_link row GPU start fallback (rows={}, chunks={}): {e}",
                    v_scaled.len(),
                    chunks.len()
                );
            }
            record_cpu_fallback();
            return None;
        }
        Err(e) => panic!(
            "Vulkan PointerLinkCo row sumcheck start failed inside try_with_gpu scope: {e}"
        ),
    };
    record(|s| s.pointer_link_row_sessions += 1);
    Some((session, plan.auto))
}

pub(crate) fn record_pointer_link_row_stats(session_stats: PointerLinkRowStats) {
    record(|s| {
        s.pointer_link_row_gpu_rounds += session_stats.gpu_rounds;
        s.pointer_link_row_gpu_kernel_ms += session_stats.gpu_kernel_ms;
    });
}

thread_local! {
    static PROOF_RESERVED: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

/// Re-entrant-safe whole-card reservation guard for one slab proof on the active GPU scope.
pub(crate) struct ProofReservation {
    /// None when the proof is the host's ([`reserve_commit`]).
    _inner: Option<dsig_vulkan::service::Reservation>,
    thread: std::thread::ThreadId,
}

/// What a scope has attached to its thread, while the host makes a proof that the device has no room for.
struct Aside {
    scope: Option<ScopeEntry>,
    pcs: Option<std::rc::Rc<dyn dsig_binfield::pcs::BinPcsAccelerator>>,
    keccak: Option<std::rc::Rc<dyn dsig_keccak_gkr::KeccakGkrAccelerator>>,
}

thread_local! {
    static ASIDE: RefCell<Option<Aside>> = const { RefCell::new(None) };
}

impl Drop for ProofReservation {
    fn drop(&mut self) {
        PROOF_RESERVED.with(|r| r.set(false));
        if self._inner.is_none() {
            assert_eq!(std::thread::current().id(), self.thread, "a proof that the host makes ends on its scope's thread");
            if let Some(a) = ASIDE.with(|s| s.borrow_mut().take()) {
                ACTIVE_GPU.with(|s| *s.borrow_mut() = a.scope);
                dsig_binfield::pcs::replace_binpcs_accelerator(a.pcs);
                dsig_keccak_gkr::replace_keccak_gkr_accelerator(a.keccak);
            }
        }
    }
}

/// [`reserve_proof`] for a proof whose table is committed with `params`. Once the card is this proof's alone, its room is known: when the commitment needs
/// more, the whole proof is the host's, and nothing of the scope is attached to this thread until the guard drops.
pub(crate) fn reserve_commit(phase: &'static str, params: &dsig_binfield::pcs::BinPcsParams) -> Option<ProofReservation> {
    let reserved = reserve_proof(phase)?;
    let client = scoped_client()?;
    let (need, room) = (dsig_vulkan::binpcs::commit_state_bytes(client.info(), params), client.available_bytes());
    let fits = need.as_ref().is_ok_and(|(most, _)| *most <= room);
    if fits {
        return Some(reserved);
    }
    if crate::slab::trace_enabled() {
        eprintln!("[slab] a commitment of 2^{} bits needs {need:?} device bytes of {room}: the host makes this proof", params.bit_vars);
    }
    record(|s| s.proofs_on_the_host += 1);
    drop(reserved);
    let aside = Aside {
        scope: ACTIVE_GPU.with(|s| s.borrow_mut().take()),
        pcs: dsig_binfield::pcs::replace_binpcs_accelerator(None),
        keccak: dsig_keccak_gkr::replace_keccak_gkr_accelerator(None),
    };
    ASIDE.with(|s| *s.borrow_mut() = Some(aside));
    PROOF_RESERVED.with(|r| r.set(true));
    Some(ProofReservation { _inner: None, thread: std::thread::current().id() })
}

/// Reserve the device memory of one slab proof on this thread's [`try_with_gpu`] scope before its
/// device work starts (`None` outside a scope, or when an enclosing caller on this thread already
/// holds a proof reservation). A slab proof's coprocessors size their device sessions from block
/// plans and entry counts they build during the proof, so no formula bounds its peak before it
/// starts: it reserves the whole card ([`PhaseBytes::CARD`]), waiting until no other phase holds
/// memory. Sidecar phases run beside each other and beside the slab prover's host work.
pub(crate) fn reserve_proof(phase: &'static str) -> Option<ProofReservation> {
    use dsig_vulkan::service::PhaseBytes;
    let client = scoped_client()?;
    if PROOF_RESERVED.with(|r| r.get()) {
        return None;
    }
    let inner = client
        .reserve(PhaseBytes { phase, own: PhaseBytes::CARD, shared: Vec::new() })
        .unwrap_or_else(|e| panic!("Vulkan reservation failed inside try_with_gpu scope: {e}"));
    PROOF_RESERVED.with(|r| r.set(true));
    Some(ProofReservation { _inner: Some(inner), thread: std::thread::current().id() })
}

/// Cargo can unify the Vulkan feature into ordinary CPU test runs. Only a missing
/// loader is optional there. A required GPU gate must actually exercise its device.
#[cfg(test)]
pub(crate) fn test_service() -> Option<GpuService> {
    match GpuService::start() {
        Ok(service) => Some(service),
        Err(e @ dsig_vulkan::Error::Vulkan(VulkanError::LoaderUnavailable { .. }))
            if std::env::var("DSIG_REQUIRE_VULKAN").as_deref() != Ok("1")
                && std::env::var("DSIG_VULKAN_REQUIRE_GPU").as_deref() != Ok("1") =>
        {
            eprintln!("skipping GPU test: {e}");
            None
        }
        Err(e) => panic!("GPU test could not start Vulkan: {e}"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::word_ops::{MaskCode, ShiftOp, WordLin, WordSystem};
    use dsig_binfield::BinExt;
    use dsig_field::rng::SplitMix64;

    /// What a lookup's row sum-check asks of a device, on one described here: the packed tables fit one buffer or the
    /// host proves, and the session fits the room that is left.
    #[test]
    fn a_row_session_is_refused_by_the_limit_it_passes() {
        let info = dsig_vulkan::DeviceInfo {
            name: String::new(),
            api_version: (1, 3, 0),
            driver_version: 0,
            vendor_id: 0,
            device_id: 0,
            pipeline_cache_uuid: [0; 16],
            device_type: "described",
            timestamp_period_ns: None,
            max_compute_shared_memory: 1 << 15,
            max_storage_buffer_range: u32::MAX,
            max_work_group_count_x: 1 << 16,
            max_work_group_count_y: 65_535,
            max_work_group_count_z: 65_535,
            subgroup_size: 32,
            min_subgroup_size: 32,
            max_subgroup_size: 64,
            max_compute_workgroup_subgroups: 32,
            device_local_bytes: 32 << 30,
            has_subgroup_size_control_32: true,
            has_coopmat_int8: false,
            loader: String::new(),
        };
        // A single binding must cover even the last byte of a resident table.
        let small = dsig_vulkan::DeviceInfo { max_storage_buffer_range: 256 << 20, ..info.clone() };
        assert!(resident_table_fits(&small, 1 << 25));
        assert!(!resident_table_fits(&small, (1 << 25) + 1));
        assert!(!resident_table_fits(&info, 1 << 29));
        let check = |info: &dsig_vulkan::DeviceInfo, room, vars, chunks, en_all_one| check_pointer_link_row_limits::<BinExt>(info, room, 1024, vars, chunks, en_all_one);
        // Three chunks at 2^23 rows: seven tables of 40-byte elements are 2.3 GB, at 2^24 4.7 GB.
        assert_eq!(check(&info, u64::MAX, 23, 3, true), Ok(1024));
        assert_eq!(check(&info, u64::MAX, 24, 3, true), Err(RowGpuRefusal::BufferExceedsDeviceLimit { cur_bytes: 7 * 40 << 24, limit: u32::MAX as u64 }));
        // The `en` column counts: 2 + 2 * 6 tables pass a limit that 1 + 2 * 6 keep.
        let tight = dsig_vulkan::DeviceInfo { max_storage_buffer_range: 13 * 40 << 20, ..info.clone() };
        assert_eq!(check(&tight, u64::MAX, 20, 6, true), Ok(1024));
        assert!(matches!(check(&tight, u64::MAX, 20, 6, false), Err(RowGpuRefusal::BufferExceedsDeviceLimit { .. })));
        // The room is asked to the byte.
        let (_, need) = dsig_vulkan::pointer_link::row_session_bytes::<BinExt>(&info, 1 << 20, 3, false).unwrap();
        assert_eq!(check(&info, need, 20, 3, false), Ok(1024));
        assert_eq!(check(&info, need - 1, 20, 3, false), Err(RowGpuRefusal::InsufficientVram { need_bytes: need, available_bytes: need - 1 }));
        assert_eq!(check(&info, u64::MAX, 11, 3, true), Err(RowGpuRefusal::TooFewRows { rows: 1 << 11, min_rows: POINTER_LINK_ROW_MIN_ROWS }));
        assert!(matches!(check(&info, u64::MAX, 20, MAX_POINTER_LINK_CHUNKS + 1, true), Err(RowGpuRefusal::UnsupportedChunks { .. })));
    }

    /// The device's lane rows are the host's, on random programs over every kind of operation and
    /// its edge amounts, from a table's range and at lane counts on both sides of a workgroup.
    #[test]
    fn lane_rows_on_the_device_are_the_hosts() {
        let Some(service) = crate::gpu::test_service() else { return };
        let mut rng = SplitMix64::new(0x1a9e_0001);
        for (m, word_count, lane_vars, row_vars) in [(1usize, 3usize, 1usize, 4usize), (37, 50, 6, 6), (200, 129, 9, 8), (1000, 700, 8, 10)] {
            let mut sys = WordSystem::new(word_count);
            for _ in 0..m {
                let mut side = || -> (Vec<(u32, ShiftOp)>, u64) {
                    let n = rng.next_u64() % 6;
                    let terms = (0..n)
                        .map(|_| {
                            let x = rng.next_u64();
                            let s = [0u8, 1, 31, 32, 33, 63, 64, (x >> 40) as u8][(x >> 32) as usize % 8];
                            let op = match (x >> 16) % 9 {
                                0 => ShiftOp::Id,
                                1 => ShiftOp::Sll(s),
                                2 => ShiftOp::Srl(s),
                                3 => ShiftOp::Sar(s),
                                4 => ShiftOp::Rotr32(s),
                                5 => ShiftOp::Rotr64(s),
                                6 => ShiftOp::Sll32(s),
                                7 => ShiftOp::Srl32(s),
                                _ if x >> 63 == 0 => ShiftOp::LaneRot32 { src_hi: x >> 62 & 1 == 1, dst_hi: x >> 61 & 1 == 1, rotr: s, sll1: x >> 60 & 1 == 1 },
                                _ => ShiftOp::Rsm {
                                    rot: s & 63,
                                    ash: (x >> 48) as u8 & 63,
                                    mask: MaskCode { k: (x >> 54) as u8 % 7, start: (x >> 56) as u8 & 63, lenm1: (x >> 57) as u8 & 63 },
                                },
                            };
                            ((x % word_count as u64) as u32, op)
                        })
                        .collect();
                    (terms, if rng.next_u64() & 1 == 1 { rng.next_u64() } else { 0 })
                };
                let [(a, ca), (b, cb), (c, cc)] = [side(), side(), side()];
                let lin = |terms: Vec<(u32, ShiftOp)>, constant: u64| WordLin { terms: terms.into_iter().map(|(w, op)| (w as usize, op)).collect(), constant };
                sys.push_lin(&lin(a, ca), &lin(b, cb), &lin(c, cc));
            }
            let stride = word_count.next_power_of_two();
            let lanes = 1usize << lane_vars;
            // The segment inside a larger table.
            let table: Vec<u64> = (0..64 + lanes * stride + 7).map(|_| rng.next_u64()).collect();
            let seg = &table[64..64 + lanes * stride];
            let device = ServiceTable::upload(&service.client(), &table, &[]).unwrap();
            let rows = sys.device_rows().expect("flat rows");
            let host = sys.eval_lane_rows(seg, stride, lanes, row_vars).concat();
            for words in [device.slice(64, seg.len()), ServiceWords::Host(seg)] {
                let (sides, _) = ServiceZerocheckWords::from_lanes(&service.client(), words, rows.clone(), stride, lanes, row_vars).unwrap();
                assert!(sides.download().unwrap() == host, "{m} rows, {word_count} words, {lanes} lanes");
            }
        }
    }
}
