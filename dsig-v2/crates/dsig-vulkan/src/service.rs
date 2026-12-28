//! One GPU thread serving several provers.
//!
//! A [`Device`] is single-threaded (it holds `Rc`s), so a prover thread used to open a device of
//! its own: two GPU provers meant two Vulkan devices, two pipeline sets and two VRAM pools on one
//! card. [`GpuService::start`] opens ONE device on a thread of its own. Prover threads hold a
//! [`GpuClient`] (`Send + Sync + Clone`) and attach it with [`with_service`], which installs
//! thread-local proxies for [`BinPcsAccelerator`], [`PrefixBinPcsAccelerator`],
//! [`PowGrindAccelerator`] and [`KeccakGkrAccelerator`]: each request is a job sent to the service
//! thread, and the prover blocks for its reply. Device-resident prover states
//! ([`GpuBinProverState`], the prefix states, the dense and row sum-check sessions, the Keccak GKR
//! traces) live on the service thread, keyed by id; the prover keeps a handle that releases them
//! on drop.
//!
//! An opening runs on the service thread with the prover's transcript moved there and back
//! (and its [`DuplexTap`](dsig_field::duplex::DuplexTap) recorder with it). When the opening
//! reaches its proof of work, the service hands the transcript back to the prover, which runs
//! its own `apply_pow` closure (a grind goes back to the service as a short job), and the
//! service keeps serving other provers' jobs until the answer returns.
//!
//! Scheduling: short jobs (sum-check rounds, grinds, canopies, releases) run before long ones
//! (commitments, openings, session uploads), and long ones run in arrival order. While one
//! prover's commitment runs on the device, the other provers continue on the CPU, and a prover
//! waiting on a short job is not queued behind a long one.
//!
//! Large inputs are lent, not copied: the prover blocks until its job has run, so the job reads
//! the prover's slice in place ([`Lent`]).
//!
//! A job that panics on the service thread (a Vulkan error inside an explicit accelerator)
//! re-raises the panic on the prover thread that sent it; the service keeps running.
//!
//! Device memory: each GPU phase of a prover (a bank step's proof, a signature batch's, a
//! certificate's) reserves its peak device bytes before it starts ([`GpuClient::reserve`]); the
//! service grants reservations in arrival order as the card has room, and the phase's buffers
//! are charged to it, none past its estimate. What is kept between proofs (idle buffers, the
//! sidecar's twiddle domains) lives in the part no reservation holds and is given back when an
//! allocation needs the room. So any number of provers share one card without running it out of
//! memory: a phase waits for room instead.

use std::any::Any;
use std::cell::Cell;
use std::collections::{BTreeMap, HashMap, VecDeque};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::mpsc::{self, Receiver, Sender};
use std::thread::JoinHandle;

use dsig_binfield::pcs::prefix::{AcceleratedPrefixProverState, PrefixBinPcs, PrefixBinPcsAccelerator, PrefixBinPcsProof, PrefixOpeningCoins};
use dsig_binfield::pcs::first_stage::StageCoeffs;
use dsig_binfield::pcs::{
    AcceleratedBinProverState, AcceleratedOpening, BinCommitment, BinPcsAccelerator, BinPcsError, BinPcsParams, BinPcsProof, OpeningCoins,
    TreeOpening, WordClaim,
};
use dsig_binfield::poly::StreamingEq;
use dsig_binfield::merkle::BinDigest;
use dsig_binfield::{BinExt, BinTranscript, ChallengeField, GF2_64};
use dsig_binfield::transcript::{ChainEvent, swap_chain_tap};
use dsig_field::duplex::{DuplexTap, PowGrindAccelerator, swap_duplex_tap};
use dsig_field::keccak::State;
use dsig_keccak_gkr::rmfe::PRODUCT_BITS;
use dsig_keccak_gkr::{DeviceTrace, DeviceTraces, KeccakGkrAccelerator, Variant};
use dsig_sidecar::accel::{
    CommitBytes, CommitJob, CommitShape, DeviceCodeword, DeviceField, DeviceGkr, DeviceOpening, DevicePair, DomainSource, DomainWords, EcfftWords, FormTerm, GkrJob, GkrWiring, PairWeights,
    SidecarAccelerator,
};

use crate::binpcs::{BinPcsGpuStats, GpuBinPcsAccelerator};
use crate::keccak_gkr::{GpuKeccakGkrAccelerator, GpuKeccakTrace, KeccakGkrGpuStats};
use crate::pointer_link::{GpuPointerLinkRowSumcheck, PointerLinkRowStats, RowRoundEval, RowTailTables};
use crate::sumcheck::{DeviceRounds, GpuDenseSumcheck, RoundChallenges, SumcheckStats, WeightStreams};
use crate::wiring::{BlockPlan, CopyLists, EntryCounts, PlacedBlock, WiringBlocks};
use crate::skip::{GpuSkip, SKIP_POINTS, SkipTables};
use crate::sidecar::{BaseFoldGpuStats, GkrGpuStats, GpuBaseFold, GpuCodeword, GpuGkr};
use crate::zerocheck::{GpuZerocheck, LaneRows, ZerocheckWords};
use crate::{Device, DeviceInfo, Error, SharedKey, TransferStats, VulkanError};

mod table;
use crate::Buffer;
use table::{LentExpand, LentWords, ScopeMark};
pub use crate::binpcs::TableOrder;
pub use table::{ServiceBlockPlan, ServiceTable, ServiceWords, arx_run, fold_slots};

type Job = Box<dyn FnOnce(&mut Server) + Send>;

enum Msg {
    Job { short: bool, run: Job },
    Stop,
}

/// A borrowed slice sent to the service thread. Only [`GpuClient::call`] carries one: the
/// prover thread blocks until the job holding it has run or been dropped, so the slice outlives
/// every read.
struct Lent<T> {
    ptr: *const T,
    len: usize,
}

// SAFETY: a `Lent<T>` is a shared borrow of `[T]` (`T: Sync`) that its lender keeps alive until
// the job reading it has finished (see `GpuClient::call`).
unsafe impl<T: Sync> Send for Lent<T> {}

impl<T> Lent<T> {
    fn new(s: &[T]) -> Self {
        Self { ptr: s.as_ptr(), len: s.len() }
    }

    /// SAFETY: call only inside the job the lender is blocked on.
    unsafe fn get(&self) -> &[T] {
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
}

/// The service thread's state: the device, the accelerators of open scopes and every
/// device-resident prover state, each under its id.
pub struct Server {
    dev: Rc<Device>,
    rx: Receiver<Msg>,
    short: VecDeque<Job>,
    long: VecDeque<Job>,
    stopping: bool,
    next_id: u64,
    scopes: HashMap<u64, GpuBinPcsAccelerator>,
    bin: HashMap<u64, (u64, Box<dyn AcceleratedBinProverState>)>,
    // A committed prefix may outlive the with_service scope that made it.
    prefix: HashMap<u64, (GpuBinPcsAccelerator, Box<dyn AcceleratedPrefixProverState>)>,
    /// Dense sessions, each a `GpuDenseSumcheck<Rc<Device>, E>` at its field `E`.
    dense: HashMap<u64, Box<dyn Any>>,
    wiring: HashMap<u64, WiringBlocks<Rc<Device>>>,
    /// Zerocheck sessions, each a `GpuZerocheck<Rc<Device>, E>` at its field `E`.
    zero: HashMap<u64, Box<dyn Any>>,
    zero_words: HashMap<u64, ZerocheckWords<Rc<Device>>>,
    skip: HashMap<u64, GpuSkip<Rc<Device>>>,
    /// The slab provers' resident tables ([`ServiceTable`]).
    tables: HashMap<u64, Rc<Buffer>>,
    /// Lookup row sessions, each a `GpuPointerLinkRowSumcheck<Rc<Device>, E>` at its field `E`.
    rows: HashMap<u64, Box<dyn Any>>,
    /// The Keccak GKR kernels' accelerator, made on first use, and the traces it holds.
    keccak_gkr: Option<GpuKeccakGkrAccelerator>,
    keccak_traces: HashMap<u64, GpuKeccakTrace>,
    /// The sidecar's BaseFold kernels, made on first use, and the codewords they hold.
    sidecar: Option<Rc<GpuBaseFold>>,
    sidecar_codewords: HashMap<u64, GpuCodeword>,
    sidecar_gkrs: HashMap<u64, GpuGkr>,
    /// Counters of the GKR sessions that have ended.
    sidecar_gkr_done: GkrGpuStats,
    /// When the thread started serving, and how long it has waited for a job since.
    started: std::time::Instant,
    idle_ns: u64,
    /// Reservations not yet granted, in arrival order; the shared objects each granted one
    /// holds; what the closed ones reserved and used, by phase.
    waiting: VecDeque<Waiting>,
    held: HashMap<u64, (Vec<SharedKey>, std::time::Instant)>,
    phases: BTreeMap<&'static str, PhaseStat>,
}

impl Server {
    fn id(&mut self) -> u64 {
        self.next_id += 1;
        self.next_id
    }

    fn scope(&self, scope: u64) -> GpuBinPcsAccelerator {
        self.scopes.get(&scope).expect("GPU service scope open").clone()
    }

    fn enqueue(&mut self, m: Msg) {
        match m {
            Msg::Job { short: true, run } => self.short.push_back(run),
            Msg::Job { short: false, run } => self.long.push_back(run),
            Msg::Stop => self.stopping = true,
        }
    }

    fn next_job(&mut self) -> Option<Job> {
        loop {
            while let Ok(m) = self.rx.try_recv() {
                self.enqueue(m);
            }
            if let Some(job) = self.short.pop_front().or_else(|| self.long.pop_front()) {
                return Some(job);
            }
            if self.stopping {
                return None;
            }
            let waiting = std::time::Instant::now();
            let m = self.rx.recv();
            self.idle_ns += waiting.elapsed().as_nanos() as u64;
            match m {
                Ok(m) => self.enqueue(m),
                Err(_) => return None,
            }
        }
    }

    /// Serve other jobs until `reply` holds a value (a prover's answer to a request this
    /// thread made mid-job).
    fn serve_until<T>(&mut self, reply: &Receiver<T>) -> T {
        loop {
            if let Ok(v) = reply.try_recv() {
                return v;
            }
            let job = self.next_job().expect("the GPU service lost its queue while a job waited on a prover");
            job(self);
        }
    }

    /// Queue a reservation and grant what fits.
    fn request(&mut self, w: Waiting) {
        self.waiting.push_back(w);
        self.admit();
    }

    /// Bytes reservation `need` takes now: its own, and each shared object not yet resident; for
    /// the whole card ([`PhaseBytes::CARD`]) the room there is, once nothing else is open.
    fn bytes_of(&self, need: &PhaseBytes) -> u64 {
        if need.own == PhaseBytes::CARD {
            return if self.held.is_empty() { self.dev.headroom() } else { u64::MAX };
        }
        let resident = |k: &SharedKey| self.sidecar.as_ref().is_some_and(|b| b.is_resident(*k));
        need.own + need.shared.iter().filter(|(k, _)| !resident(k)).map(|(_, b)| b).sum::<u64>()
    }

    /// Grant waiting reservations in arrival order while the device has room for the first.
    /// One that cannot fit with no reservation open is refused: nothing would make room for it.
    fn admit(&mut self) {
        while let Some(w) = self.waiting.front() {
            let bytes = self.bytes_of(&w.need);
            let room = self.dev.headroom();
            if bytes > room && !self.held.is_empty() {
                return;
            }
            let w = self.waiting.pop_front().expect("a waiting reservation");
            let waited = w.since.elapsed();
            let stat = self.phases.entry(w.need.phase).or_default();
            stat.waited_ns += waited.as_nanos() as u64;
            if bytes > room {
                let _ = w.reply.send(Err(Error::Vulkan(VulkanError::NoRoom {
                    phase: w.need.phase,
                    need: bytes,
                    capacity: self.dev.capacity(),
                    room,
                })));
                continue;
            }
            let id = self.dev.open_account(w.need.phase, bytes);
            let keys: Vec<SharedKey> = w.need.shared.iter().map(|(k, _)| *k).collect();
            for &k in &keys {
                self.dev.pin(k, true);
            }
            self.held.insert(id, (keys, std::time::Instant::now()));
            if w.reply.send(Ok(id)).is_err() {
                self.release(id);
            }
        }
    }

    /// Close reservation `id`, record what it used, and grant what now fits.
    fn release(&mut self, id: u64) {
        let Some((keys, since)) = self.held.remove(&id) else { return };
        for k in keys {
            self.dev.pin(k, false);
        }
        if let Some(a) = self.dev.close_account(id) {
            let stat = self.phases.entry(a.phase).or_default();
            stat.count += 1;
            stat.estimate = stat.estimate.max(a.estimate);
            stat.peak = stat.peak.max(a.peak);
            stat.held_ns += since.elapsed().as_nanos() as u64;
        }
        self.admit();
    }

    /// Attach the original accelerator on the service thread for a prefix opening.
    fn with_accelerator<R>(accel: &GpuBinPcsAccelerator, f: impl FnOnce() -> R) -> R {
        let a = Rc::new(accel.clone());
        dsig_field::duplex::with_pow_accelerator(a.clone(), || {
            dsig_binfield::pcs::with_binpcs_accelerator(a.clone(), || dsig_binfield::pcs::prefix::with_prefix_accelerator(a, f))
        })
    }
}

/// The owner of the GPU service thread. Dropping it lets the queued jobs finish and stops the
/// thread; [`GpuService::detach`] keeps it for the rest of the process instead.
pub struct GpuService {
    client: GpuClient,
    thread: Option<JoinHandle<()>>,
}

impl GpuService {
    /// Open the device on a new thread. Fails with the device's error, or `Unsupported` without
    /// compute subgroup size 32 (every prover kernel needs it).
    pub fn start() -> Result<Self, Error> {
        let (tx, rx) = mpsc::channel::<Msg>();
        let (ready_tx, ready_rx) = mpsc::channel::<Result<DeviceInfo, Error>>();
        let thread = std::thread::Builder::new()
            .name("dsig-gpu-service".into())
            .spawn(move || {
                let dev = match Device::open() {
                    Ok(d) if d.info().has_subgroup_size_control_32 => Rc::new(d),
                    Ok(_) => {
                        let _ = ready_tx.send(Err(Error::Unsupported(
                            "VK_EXT_subgroup_size_control (compute subgroup size 32) not supported on this GPU",
                        )));
                        return;
                    }
                    Err(e) => {
                        let _ = ready_tx.send(Err(e.into()));
                        return;
                    }
                };
                let _ = ready_tx.send(Ok(dev.info().clone()));
                let mut server = Server {
                    dev,
                    rx,
                    short: VecDeque::new(),
                    long: VecDeque::new(),
                    stopping: false,
                    next_id: 0,
                    scopes: HashMap::new(),
                    bin: HashMap::new(),
                    prefix: HashMap::new(),
                    dense: HashMap::new(),
                    wiring: HashMap::new(),
                    zero: HashMap::new(),
                    zero_words: HashMap::new(),
                    skip: HashMap::new(),
                    tables: HashMap::new(),
                    rows: HashMap::new(),
                    keccak_gkr: None,
                    keccak_traces: HashMap::new(),
                    sidecar: None,
                    sidecar_codewords: HashMap::new(),
                    sidecar_gkrs: HashMap::new(),
                    sidecar_gkr_done: GkrGpuStats::default(),
                    started: std::time::Instant::now(),
                    idle_ns: 0,
                    waiting: VecDeque::new(),
                    held: HashMap::new(),
                    phases: BTreeMap::new(),
                };
                while let Some(job) = server.next_job() {
                    job(&mut server);
                }
            })
            .map_err(|_| Error::Unsupported("could not spawn the GPU service thread"))?;
        let info = ready_rx.recv().map_err(|_| Error::Unsupported("the GPU service thread stopped while opening"))??;
        Ok(Self { client: GpuClient { tx, info: Arc::new(info), account: 0 }, thread: Some(thread) })
    }

    /// A handle for a prover thread.
    pub fn client(&self) -> GpuClient {
        self.client.clone()
    }

    pub fn info(&self) -> &DeviceInfo {
        self.client.info()
    }

    /// Keep the service running for the rest of the process and return a handle to it.
    pub fn detach(mut self) -> GpuClient {
        self.thread.take();
        self.client.clone()
    }
}

impl Drop for GpuService {
    fn drop(&mut self) {
        if let Some(thread) = self.thread.take() {
            let _ = self.client.tx.send(Msg::Stop);
            let _ = thread.join();
        }
    }
}

/// A prover thread's handle to a [`GpuService`].
pub struct GpuClient {
    tx: Sender<Msg>,
    info: Arc<DeviceInfo>,
    /// The reservation this handle's jobs are charged to, 0 for the sending thread's
    /// ([`GpuClient::reserve`]).
    account: u64,
}

/// A clone made inside a reservation is bound to it: the device handles a phase makes (a BinPcs
/// state, a GKR session) keep charging that phase whichever thread uses them (the prover's pool
/// runs parts of an opening on its workers).
impl Clone for GpuClient {
    fn clone(&self) -> Self {
        let account = if self.account != 0 { self.account } else { ACCOUNT.with(Cell::get) };
        Self { tx: self.tx.clone(), info: self.info.clone(), account }
    }
}

fn stopped() -> ! {
    panic!("the GPU service thread has stopped")
}

impl GpuClient {
    pub fn info(&self) -> &DeviceInfo {
        &self.info
    }

    /// Queue `f` on the service thread, its buffers charged to the reservation this handle is
    /// bound to while that is open, else to the sending thread's.
    fn send(&self, short: bool, f: impl FnOnce(&mut Server) + Send + 'static) -> Result<(), ()> {
        let (bound, thread) = (self.account, ACCOUNT.with(Cell::get));
        let run: Job = Box::new(move |s| {
            let account = if bound != 0 && s.dev.account(bound).is_some() { bound } else { thread };
            let prev = s.dev.set_account(account);
            f(s);
            s.dev.set_account(prev);
        });
        self.tx.send(Msg::Job { short, run }).map_err(|_| ())
    }

    /// Run `f` on the service thread and wait for its value (or its panic).
    #[track_caller]
    fn call<T: Send + 'static>(&self, short: bool, f: impl FnOnce(&mut Server) -> T + Send + 'static) -> T {
        let at = core::panic::Location::caller();
        let counted = crate::jobs_table_on().then(|| (at, std::time::Instant::now()));
        let (tx, rx) = mpsc::channel::<Result<T, Box<dyn Any + Send>>>();
        self.send(short, move |s| {
            let _ = tx.send(catch_unwind(AssertUnwindSafe(|| f(s))));
        })
        .unwrap_or_else(|_| stopped());
        let got = rx.recv();
        if let Some((at, t0)) = counted {
            crate::count_call(at, t0);
        }
        match got {
            Ok(Ok(v)) => v,
            Ok(Err(p)) => resume_unwind(p),
            Err(_) => stopped(),
        }
    }

    /// Queue `f` on the service thread without waiting.
    fn post(&self, short: bool, f: impl FnOnce(&mut Server) + Send + 'static) {
        let _ = self.send(short, f);
    }

    /// Reserve the device memory of one prover phase before it starts: block until the card has
    /// room for it (reservations are granted in arrival order), then charge every buffer this
    /// thread's GPU jobs acquire to it until the returned [`Reservation`] drops. An allocation
    /// past the estimate is [`VulkanError::OverEstimate`]. Inside another reservation this one
    /// is part of it (its bytes are counted against the outer estimate). Fails at once when the
    /// phase can never fit ([`VulkanError::NoRoom`]).
    pub fn reserve(&self, need: PhaseBytes) -> Result<Reservation, Error> {
        if ACCOUNT.with(Cell::get) != 0 {
            return Ok(Reservation { client: self.clone(), id: 0 });
        }
        let (reply, rx) = mpsc::channel();
        let w = Waiting { need, reply, since: std::time::Instant::now() };
        self.tx.send(Msg::Job { short: true, run: Box::new(move |s| s.request(w)) }).unwrap_or_else(|_| stopped());
        let id = rx.recv().unwrap_or_else(|_| stopped())?;
        ACCOUNT.with(|a| a.set(id));
        Ok(Reservation { client: self.clone(), id })
    }

    /// Under `DSIG_VK_VRAM_TRACE`, close an interval of this thread's reservation
    /// ([`Device::trace_mark`]): its bytes now and at most since the last mark, by site.
    pub fn trace_mark(&self, label: &'static str) {
        self.post(true, move |s| s.dev.trace_mark(label));
    }

    /// What the closed reservations reserved and used, by phase.
    pub fn phase_stats(&self) -> Vec<PhaseStat> {
        self.call(true, |s| s.phases.iter().map(|(&phase, st)| PhaseStat { phase, ..*st }).collect())
    }

    /// Queue `f` on the service thread and return at once; [`Pending::wait`] collects its result.
    fn spawn<T: Send + 'static>(&self, short: bool, f: impl FnOnce(&mut Server) -> T + Send + 'static) -> Pending<T> {
        let (tx, rx) = mpsc::channel::<Result<T, Box<dyn Any + Send>>>();
        self.post(short, move |s| {
            let _ = tx.send(catch_unwind(AssertUnwindSafe(|| f(s))));
        });
        Pending(std::sync::Mutex::new(rx))
    }

    /// Host<->device traffic of the service's device so far (every client's).
    pub fn transfer_stats(&self) -> TransferStats {
        self.call(true, |s| s.dev.transfer_stats())
    }

    /// Device time of the last job that recorded one (any client's).
    pub fn last_kernel_ms(&self) -> Option<f64> {
        self.call(true, |s| s.dev.last_kernel_ms())
    }

    /// Device bytes immediately available for new allocations by this client: the remaining room
    /// of the active reservation this handle/thread is charged to, or the device's unreserved
    /// headroom outside any reservation.
    pub fn available_bytes(&self) -> u64 {
        let (bound, thread) = (self.account, ACCOUNT.with(Cell::get));
        self.call(true, move |s| {
            let id = if bound != 0 && s.dev.account(bound).is_some() { bound } else { thread };
            match s.dev.account(id) {
                Some(a) => a.estimate.saturating_sub(a.used),
                None => s.dev.headroom(),
            }
        })
    }

    /// Where the service's time and device memory went so far ([`ServiceStats`]).
    pub fn service_stats(&self) -> ServiceStats {
        self.call(true, |s| {
            let wall_ns = s.started.elapsed().as_nanos() as u64;
            ServiceStats {
                wall_ns,
                busy_ns: wall_ns.saturating_sub(s.idle_ns),
                engine: s.dev.meter(),
                capacity: s.dev.capacity(),
                domain_bytes: s.sidecar.as_ref().map_or(0, |b| b.resident_domains().1),
                reservations: s.phases.values().map(|p| p.count).sum(),
                waited_ns: s.phases.values().map(|p| p.waited_ns).sum(),
            }
        })
    }

    /// Start the device's peak of device-local bytes over from the bytes allocated now.
    pub fn reset_vram_peak(&self) {
        self.call(true, |s| s.dev.reset_vram_peak())
    }
}

/// The service thread's time: since it started (`wall_ns`), the part it spent in jobs
/// (`busy_ns`, the rest it waited for one), and its device's [`EngineMeter`]: jobs, their wall
/// time in Vulkan, the time the queue held them, device-local bytes and caches evicted; the bytes
/// its buffers may take, the bytes of the sidecar's resident domains now, and the phases that
/// reserved device memory and the time they waited for it.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct ServiceStats {
    pub wall_ns: u64,
    pub busy_ns: u64,
    pub engine: crate::EngineMeter,
    pub capacity: u64,
    pub domain_bytes: u64,
    pub reservations: u64,
    pub waited_ns: u64,
}

impl ServiceStats {
    /// The counters between `earlier` and `self` (the byte counts are `self`'s).
    pub fn since(&self, earlier: &Self) -> Self {
        let (a, b) = (&self.engine, &earlier.engine);
        Self {
            wall_ns: self.wall_ns - earlier.wall_ns,
            busy_ns: self.busy_ns - earlier.busy_ns,
            engine: crate::EngineMeter {
                jobs: a.jobs - b.jobs,
                run_ns: a.run_ns - b.run_ns,
                submitted_ns: a.submitted_ns - b.submitted_ns,
                vram_bytes: a.vram_bytes,
                vram_peak: a.vram_peak,
                evicted_bytes: a.evicted_bytes - b.evicted_bytes,
            },
            capacity: self.capacity,
            domain_bytes: self.domain_bytes,
            reservations: self.reservations - earlier.reservations,
            waited_ns: self.waited_ns - earlier.waited_ns,
        }
    }

    /// One line: the service thread's busy share, the shares of its wall time spent in Vulkan jobs
    /// and with work on the queue, jobs, device-local bytes now (the resident domains' part) and
    /// at the peak against the capacity, the caches evicted, and the phases' reservations and
    /// the time they waited for room.
    pub fn line(&self) -> String {
        let w = self.wall_ns.max(1) as f64;
        let e = &self.engine;
        format!(
            "GPU service over {:.1} s: thread busy {:.0}%, in Vulkan jobs {:.0}%, queue holding work {:.0}% ({} jobs); \
             VRAM {:.2} GB now ({:.2} GB resident domains), {:.2} GB peak of {:.2} GB, {:.2} GB of caches evicted; \
             {} phases reserved, {:.2} s waiting for room",
            w / 1e9,
            100.0 * self.busy_ns as f64 / w,
            100.0 * e.run_ns as f64 / w,
            100.0 * e.submitted_ns as f64 / w,
            e.jobs,
            e.vram_bytes as f64 / 1e9,
            self.domain_bytes as f64 / 1e9,
            e.vram_peak as f64 / 1e9,
            self.capacity as f64 / 1e9,
            e.evicted_bytes as f64 / 1e9,
            self.reservations,
            self.waited_ns as f64 / 1e9,
        )
    }
}

/// Device memory one prover phase needs ([`GpuClient::reserve`]): the peak of its own buffers,
/// and each shared resident object it uses (a sidecar twiddle domain) with the bytes of making it
/// resident, counted only while it is not, and held for the phase once it is. `own` of
/// [`PhaseBytes::CARD`] reserves the whole card: the phase waits until no other is open and
/// takes all the room there is (a phase whose peak no formula bounds yet).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhaseBytes {
    pub phase: &'static str,
    pub own: u64,
    pub shared: Vec<(SharedKey, u64)>,
}

impl PhaseBytes {
    /// The whole card ([`PhaseBytes::own`]).
    pub const CARD: u64 = u64::MAX;
}

/// What the reservations of one phase reserved and used: how many closed, the largest estimate
/// and peak, the time they waited for room and the time they were held.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PhaseStat {
    pub phase: &'static str,
    pub count: u64,
    pub estimate: u64,
    pub peak: u64,
    pub waited_ns: u64,
    pub held_ns: u64,
}

impl PhaseStat {
    pub fn line(&self) -> String {
        format!(
            "{}: {} reservations, estimate {:.2} GB, peak {:.2} GB, waited {:.2} s, held {:.2} s",
            self.phase,
            self.count,
            self.estimate as f64 / 1e9,
            self.peak as f64 / 1e9,
            self.waited_ns as f64 / 1e9,
            self.held_ns as f64 / 1e9
        )
    }
}

/// A reservation waiting for room.
struct Waiting {
    need: PhaseBytes,
    reply: Sender<Result<u64, Error>>,
    since: std::time::Instant,
}

thread_local! {
    /// The reservation this thread's GPU jobs are charged to ([`GpuClient::reserve`]); 0: none.
    static ACCOUNT: Cell<u64> = const { Cell::new(0) };
}

/// A phase's reservation of device memory ([`GpuClient::reserve`]): this thread's GPU jobs are
/// charged to it until it drops, which gives its room to the next phase waiting.
pub struct Reservation {
    client: GpuClient,
    /// 0 when part of an enclosing reservation.
    id: u64,
}

impl Drop for Reservation {
    fn drop(&mut self) {
        if self.id != 0 {
            ACCOUNT.with(|a| a.set(0));
            let id = self.id;
            self.client.post(true, move |s| s.release(id));
        }
    }
}

// ------------------------------------------------------------------------------------------------
// BinPcs, PrefixBinPcs and PoW accelerators
// ------------------------------------------------------------------------------------------------

/// The proxy accelerator of one scope on a prover thread: [`BinPcsAccelerator`],
/// [`PrefixBinPcsAccelerator`] and [`PowGrindAccelerator`], each request run on the service
/// thread by the scope's [`GpuBinPcsAccelerator`]. Its telemetry is the scope's alone.
pub struct ServiceAccelerator {
    client: GpuClient,
    scope: u64,
}

impl ServiceAccelerator {
    pub fn open(client: &GpuClient) -> Result<Self, Error> {
        let scope = client.call(true, |s| -> Result<u64, Error> {
            let a = GpuBinPcsAccelerator::new(s.dev.clone())?;
            let id = s.id();
            s.scopes.insert(id, a);
            Ok(id)
        })?;
        Ok(Self { client: client.clone(), scope })
    }

    /// What this scope ran on the device so far.
    pub fn stats(&self) -> BinPcsGpuStats {
        let scope = self.scope;
        self.client.call(true, move |s| s.scope(scope).stats())
    }
}

impl Drop for ServiceAccelerator {
    fn drop(&mut self) {
        let scope = self.scope;
        self.client.post(true, move |s| {
            s.scopes.remove(&scope);
        });
    }
}

/// Run `f` with `client`'s GPU attached for every `BinPcs` / `PrefixBinPcs` commitment and
/// opening and every proof-of-work grind on this thread (no CPU fallback inside), and return
/// what the scope ran on the device.
pub fn with_service<R>(client: &GpuClient, f: impl FnOnce() -> R) -> Result<(R, BinPcsGpuStats), Error> {
    let a = Rc::new(ServiceAccelerator::open(client)?);
    let _scope = ScopeMark::enter(a.scope);
    let k = Rc::new(ServiceKeccakGkr { client: client.clone() });
    let out = dsig_keccak_gkr::with_keccak_gkr_accelerator(k, || {
        dsig_field::duplex::with_pow_accelerator(a.clone(), || {
            dsig_binfield::pcs::with_binpcs_accelerator(a.clone(), || dsig_binfield::pcs::prefix::with_prefix_accelerator(a.clone(), f))
        })
    });
    Ok((out, a.stats()))
}

// ------------------------------------------------------------------------------------------------
// Keccak GKR
// ------------------------------------------------------------------------------------------------

impl Server {
    fn keccak_gkr(&mut self) -> Result<GpuKeccakGkrAccelerator, Error> {
        if self.keccak_gkr.is_none() {
            self.keccak_gkr = Some(GpuKeccakGkrAccelerator::new(self.dev.clone())?);
        }
        Ok(self.keccak_gkr.clone().expect("just made"))
    }

    fn keccak_trace(&self, id: u64) -> &GpuKeccakTrace {
        self.keccak_traces.get(&id).expect("Keccak trace live on the GPU service")
    }
}

impl GpuClient {
    /// What the Keccak GKR kernels ran on the service's device so far (every client's).
    pub fn keccak_gkr_stats(&self) -> KeccakGkrGpuStats {
        self.call(true, |s| s.keccak_gkr.as_ref().map(|a| a.stats()).unwrap_or_default())
    }
}

/// The [`KeccakGkrAccelerator`] proxy of a prover thread: the trace lives on the service thread
/// (in VRAM), and each layer's grid sums and table are jobs there. [`with_service`] attaches it.
pub struct ServiceKeccakGkr {
    client: GpuClient,
}

impl KeccakGkrAccelerator for ServiceKeccakGkr {
    fn trace(&self, variant: Variant, inputs: &[State]) -> Box<dyn DeviceTraces> {
        let inputs = Lent::new(inputs);
        let id = self.client.call(false, move |s| {
            let accel = s.keccak_gkr().unwrap_or_else(|e| panic!("Vulkan Keccak GKR kernels unavailable inside the GPU service scope: {e}"));
            // SAFETY: the lender blocks in `call` until this job has finished.
            let trace = accel
                .trace_checked(variant, unsafe { inputs.get() })
                .unwrap_or_else(|e| panic!("Vulkan Keccak trace failed inside the GPU service scope: {e}"));
            let id = s.id();
            s.keccak_traces.insert(id, trace);
            id
        });
        Box::new(ServiceKeccakTrace { client: self.client.clone(), id })
    }
}

struct ServiceKeccakTrace {
    client: GpuClient,
    id: u64,
}

impl Drop for ServiceKeccakTrace {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            s.keccak_traces.remove(&id);
        });
    }
}

impl<E: ChallengeField> DeviceTrace<E> for ServiceKeccakTrace
where
    GpuKeccakTrace: DeviceTrace<E>,
{
    fn outputs(&self) -> Vec<State> {
        let id = self.id;
        self.client.call(false, move |s| DeviceTrace::<E>::outputs(s.keccak_trace(id)))
    }

    fn fold_instances(&self, layer: usize, pack: usize, point: &[E]) -> Vec<E> {
        let (id, point) = (self.id, Lent::new(point));
        // SAFETY: the lender blocks in `call` until this job has finished.
        self.client.call(false, move |s| DeviceTrace::<E>::fold_instances(s.keccak_trace(id), layer, pack, unsafe { point.get() }))
    }

    fn grid_sums(&self, layer: usize, weights: &[E], eq_hi: &[E]) -> Vec<[E; PRODUCT_BITS]> {
        let (id, weights, eq_hi) = (self.id, Lent::new(weights), Lent::new(eq_hi));
        // SAFETY: the lender blocks in `call` until this job has finished.
        self.client.call(false, move |s| DeviceTrace::<E>::grid_sums(s.keccak_trace(id), layer, unsafe { weights.get() }, unsafe { eq_hi.get() }))
    }

    fn table(&self, layer: usize, coef: &[E], weights: &[E], lin: &[E]) {
        let (id, coef, weights, lin) = (self.id, Lent::new(coef), Lent::new(weights), Lent::new(lin));
        // SAFETY: the lender blocks in `call` until this job has finished.
        self.client.call(false, move |s| {
            DeviceTrace::<E>::table(s.keccak_trace(id), layer, unsafe { coef.get() }, unsafe { weights.get() }, unsafe { lin.get() })
        })
    }

    fn pack_round(&self, fold: Option<E>, need_one: bool) -> Vec<[E; 3]> {
        let id = self.id;
        self.client.call(false, move |s| DeviceTrace::<E>::pack_round(s.keccak_trace(id), fold, need_one))
    }

    fn rows(&self, fold: Option<E>) -> Vec<E> {
        let id = self.id;
        self.client.call(false, move |s| DeviceTrace::<E>::rows(s.keccak_trace(id), fold))
    }
}

impl PowGrindAccelerator for ServiceAccelerator {
    fn find_pow_nonce(&self, base: &dsig_field::keccak::State, nonce_word: usize, rounds: usize, bits: u32) -> u64 {
        let (scope, base) = (self.scope, *base);
        self.client.call(true, move |s| s.scope(scope).find_pow_nonce(&base, nonce_word, rounds, bits))
    }
}

impl BinPcsAccelerator for ServiceAccelerator {
    fn commit(&self, params: &BinPcsParams, bit_words: &[u64]) -> (BinCommitment, Box<dyn AcceleratedBinProverState>) {
        let (scope, params, words) = (self.scope, params.clone(), Lent::new(bit_words));
        let (commitment, id) = self.client.call(false, move |s| {
            // SAFETY: the lender blocks in `call` until this job has finished.
            let words = unsafe { words.get() };
            let (commitment, state) = s.scope(scope).commit(&params, words);
            let id = s.id();
            s.bin.insert(id, (scope, state));
            (commitment, id)
        });
        (commitment, Box::new(ServiceBinState { client: self.client.clone(), id }))
    }

    fn forward_rank_gf64(&self, data: &[GF2_64], rows: usize, cols: usize, n: usize) -> Option<usize> {
        let (scope, data) = (self.scope, Lent::new(data));
        self.client.call(false, move |s| {
            // SAFETY: the lender blocks in `call` until this job has finished.
            s.scope(scope).forward_rank_gf64(unsafe { data.get() }, rows, cols, n)
        })
    }
}

impl PrefixBinPcsAccelerator for ServiceAccelerator {
    fn commit_active_rows(
        &self,
        plan: &PrefixBinPcs,
        active_words: &[u64],
    ) -> Result<(BinCommitment, Box<dyn AcceleratedPrefixProverState>), BinPcsError> {
        let (scope, plan, words) = (self.scope, plan.clone(), Lent::new(active_words));
        let (commitment, id) = self.client.call(false, move |s| -> Result<(BinCommitment, u64), BinPcsError> {
            // SAFETY: the lender blocks in `call` until this job has finished.
            let words = unsafe { words.get() };
            let accel = s.scope(scope);
            let (commitment, state) = accel.commit_active_rows(&plan, words)?;
            let id = s.id();
            s.prefix.insert(id, (accel, state));
            Ok((commitment, id))
        })?;
        Ok((commitment, Box::new(ServicePrefixState { client: self.client.clone(), id })))
    }
}

/// A prover thread's handle to a `BinPcs` prover state on the service thread.
struct ServiceBinState {
    client: GpuClient,
    id: u64,
}

impl Drop for ServiceBinState {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            s.bin.remove(&id);
        });
    }
}

/// The transcript recorders of a thread, duplex and chain, which move with a transcript.
#[derive(Default)]
struct Taps {
    duplex: Option<DuplexTap>,
    chain: Option<Vec<ChainEvent>>,
}

/// Put `taps` in this thread's recorder slots and return what was there.
fn swap_taps(taps: Taps) -> Taps {
    Taps { duplex: swap_duplex_tap(taps.duplex), chain: swap_chain_tap(taps.chain) }
}

type OpenOut<E> = (BinPcsProof<E>, Vec<u8>, Vec<Vec<BinDigest>>, OpeningCoins<E>);

/// A message from an opening on the service thread to the prover waiting on it.
enum OpenEvent<O> {
    /// The opening reached its proof of work: run `apply_pow` on `t` and send back the transcript,
    /// the recorders and the result.
    Pow {
        t: BinTranscript,
        tap: Taps,
        bits: u32,
        reply: Sender<(BinTranscript, Taps, Result<(u64, Vec<u8>), BinPcsError>)>,
    },
    Done {
        out: O,
        t: BinTranscript,
        tap: Taps,
    },
    Panicked(Box<dyn Any + Send>),
}

/// Move the prover's transcript and recorder into an opening job, run `open` on the service
/// thread, answer its proof-of-work requests with `apply_pow` on this thread, and put the
/// transcript and recorder back.
fn run_opening<O: Send + 'static>(
    client: &GpuClient,
    t: &mut BinTranscript,
    apply_pow: &mut dyn FnMut(&mut BinTranscript, u32) -> Result<(u64, Vec<u8>), BinPcsError>,
    open: impl FnOnce(&mut Server, &mut BinTranscript, &Sender<OpenEvent<O>>) -> O + Send + 'static,
) -> O {
    let (ev_tx, ev_rx) = mpsc::channel::<OpenEvent<O>>();
    let carried = (t.clone(), swap_taps(Taps::default()));
    let run = move |s: &mut Server| {
        let (mut t, tap) = carried;
        let prev = swap_taps(tap);
        let out = catch_unwind(AssertUnwindSafe(|| open(s, &mut t, &ev_tx)));
        let tap = swap_taps(prev);
        let _ = ev_tx.send(match out {
            Ok(out) => OpenEvent::Done { out, t, tap },
            Err(p) => OpenEvent::Panicked(p),
        });
    };
    client.send(false, run).unwrap_or_else(|_| stopped());
    loop {
        match ev_rx.recv() {
            Ok(OpenEvent::Pow { t: mut tp, tap, bits, reply }) => {
                let prev = swap_taps(tap);
                let res = apply_pow(&mut tp, bits);
                let tap = swap_taps(prev);
                client.post(true, move |_| {
                    let _ = reply.send((tp, tap, res));
                });
            }
            Ok(OpenEvent::Done { out, t: back, tap }) => {
                *t = back;
                swap_taps(tap);
                return out;
            }
            Ok(OpenEvent::Panicked(p)) => resume_unwind(p),
            Err(_) => stopped(),
        }
    }
}

/// The `apply_pow` an opening on the service thread calls: hand the transcript to the prover
/// and serve other jobs until it answers.
fn pow_on_prover<O>(
    s: &mut Server,
    ev: &Sender<OpenEvent<O>>,
    t: &mut BinTranscript,
    bits: u32,
) -> Result<(u64, Vec<u8>), BinPcsError> {
    let (reply, answer) = mpsc::channel();
    let tap = swap_taps(Taps::default());
    if ev.send(OpenEvent::Pow { t: t.clone(), tap, bits, reply }).is_err() {
        stopped();
    }
    let (back, tap, res) = s.serve_until(&answer);
    swap_taps(tap);
    *t = back;
    res
}

/// The state on the service thread opened at `E`.
fn bin_at<E: ChallengeField>(s: &Server, id: u64) -> &dyn AcceleratedOpening<E> {
    E::accelerated(&*s.bin.get(&id).expect("BinPcs state live").1)
}

impl<E: ChallengeField> StageCoeffs<E> for ServiceBinState {
    fn words(&self) -> usize {
        let id = self.id;
        self.client.call(true, move |s| bin_at::<E>(s, id).words())
    }

    fn banks(&self, hi: &StreamingEq<E>, k: usize) -> Vec<[E; 64]> {
        let (id, hi) = (self.id, hi.clone());
        self.client.call(false, move |s| bin_at::<E>(s, id).banks(&hi, k))
    }

    fn block_dots(&self, row: &[E], from: usize, k: usize) -> Vec<E> {
        let (id, row) = (self.id, row.to_vec());
        self.client.call(false, move |s| bin_at::<E>(s, id).block_dots(&row, from, k))
    }

    fn gather_blocks(&self, mask_hi: usize, k: usize) -> Vec<GF2_64> {
        let id = self.id;
        self.client.call(true, move |s| bin_at::<E>(s, id).gather_blocks(mask_hi, k))
    }
}

impl AcceleratedBinProverState for ServiceBinState {
    fn stage0_canopy(&self, depth: usize) -> Vec<BinDigest> {
        let id = self.id;
        self.client.call(true, move |s| s.bin.get(&id).expect("BinPcs state live").1.stage0_canopy(depth))
    }

    fn open_stage0(&self, queries: &[usize]) -> TreeOpening {
        let (id, queries) = (self.id, queries.to_vec());
        self.client.call(true, move |s| s.bin.get(&id).expect("BinPcs state live").1.open_stage0(&queries))
    }
}

impl<E: ChallengeField> AcceleratedOpening<E> for ServiceBinState {
    fn open_after_bind(
        &self,
        params: &BinPcsParams,
        claims: &[(Vec<E>, E)],
        words: Option<&WordClaim<E>>,
        canopy_depth: Option<usize>,
        t: &mut BinTranscript,
        apply_pow: &mut dyn FnMut(&mut BinTranscript, u32) -> Result<(u64, Vec<u8>), BinPcsError>,
    ) -> Result<OpenOut<E>, BinPcsError> {
        let (id, params, claims, words) = (self.id, params.clone(), claims.to_vec(), words.cloned());
        run_opening(&self.client, t, apply_pow, move |s, t, ev| {
            let (scope, state) = s.bin.remove(&id).expect("BinPcs state live");
            let mut pow = |t: &mut BinTranscript, bits: u32| pow_on_prover(s, ev, t, bits);
            let out = E::accelerated(&*state).open_after_bind(&params, &claims, words.as_ref(), canopy_depth, t, &mut pow);
            s.bin.insert(id, (scope, state));
            out
        })
    }
}

/// A prover thread's handle to a `PrefixBinPcs` prover state on the service thread.
struct ServicePrefixState {
    client: GpuClient,
    id: u64,
}

impl Drop for ServicePrefixState {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            s.prefix.remove(&id);
        });
    }
}

impl AcceleratedPrefixProverState for ServicePrefixState {
    fn open_after_bind(
        &self,
        plan: &PrefixBinPcs,
        claims: &[(Vec<BinExt>, BinExt)],
        words: Option<&WordClaim>,
        t: &mut BinTranscript,
    ) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
        let (id, plan, claims, words) = (self.id, plan.clone(), claims.to_vec(), words.cloned());
        let mut no_pow = |_: &mut BinTranscript, _: u32| -> Result<(u64, Vec<u8>), BinPcsError> {
            unreachable!("a prefix opening grinds through the attached accelerator")
        };
        run_opening(&self.client, t, &mut no_pow, move |s, t, _| {
            let (accel, state) = s.prefix.get(&id).expect("PrefixBinPcs state live");
            Server::with_accelerator(accel, || state.open_after_bind(&plan, &claims, words.as_ref(), t))
        })
    }

    fn open_hiding_after_bind(
        &self,
        plan: &PrefixBinPcs,
        claims: &[(Vec<BinExt>, BinExt)],
        words: Option<&WordClaim>,
        t: &mut BinTranscript,
    ) -> Result<(PrefixBinPcsProof, PrefixOpeningCoins), BinPcsError> {
        let (id, plan, claims, words) = (self.id, plan.clone(), claims.to_vec(), words.cloned());
        let mut no_pow = |_: &mut BinTranscript, _: u32| -> Result<(u64, Vec<u8>), BinPcsError> {
            unreachable!("a prefix opening grinds through the attached accelerator")
        };
        run_opening(&self.client, t, &mut no_pow, move |s, t, _| {
            let (accel, state) = s.prefix.get(&id).expect("PrefixBinPcs state live");
            Server::with_accelerator(accel, || state.open_hiding_after_bind(&plan, &claims, words.as_ref(), t))
        })
    }
}

// ------------------------------------------------------------------------------------------------
// Dense and PointerLinkCo row sum-check sessions
// ------------------------------------------------------------------------------------------------

/// A [`GpuDenseSumcheck`] at the field `E` on the service thread, driven round by round from a
/// prover thread.
pub struct ServiceDenseSumcheck<E: ChallengeField = BinExt> {
    client: GpuClient,
    id: u64,
    field: core::marker::PhantomData<fn() -> E>,
}

impl<E: ChallengeField> ServiceDenseSumcheck<E> {
    fn insert(client: &GpuClient, start: impl FnOnce(&mut Server) -> Result<GpuDenseSumcheck<Rc<Device>, E>, Error> + Send + 'static) -> Result<Self, Error> {
        let id = client.call(false, move |s| -> Result<u64, Error> {
            let session = start(s)?;
            let id = s.id();
            s.dense.insert(id, Box::new(session));
            Ok(id)
        })?;
        Ok(Self { client: client.clone(), id, field: core::marker::PhantomData })
    }

    fn start(
        client: &GpuClient,
        w: &[E],
        m: &[E],
        tail_threshold: usize,
        start: fn(Rc<Device>, &[E], &[E], usize) -> Result<GpuDenseSumcheck<Rc<Device>, E>, Error>,
    ) -> Result<Self, Error> {
        let (w, m) = (Lent::new(w), Lent::new(m));
        // SAFETY: the lender blocks in `call` until this job has finished.
        Self::insert(client, move |s| start(s.dev.clone(), unsafe { w.get() }, unsafe { m.get() }, tail_threshold))
    }

    /// [`GpuDenseSumcheck::start_c02_with_threshold`] on the service's device.
    pub fn start_c02_with_threshold(client: &GpuClient, w: &[E], m: &[E], tail_threshold: usize) -> Result<Self, Error> {
        Self::start(client, w, m, tail_threshold, GpuDenseSumcheck::start_c02_with_threshold)
    }

    /// [`GpuDenseSumcheck::start_c02_on_words_with_threshold`] on the service's device.
    pub fn start_c02_on_words_with_threshold(
        client: &GpuClient,
        w: &[E],
        words: &[u64],
        eq6: &[E; 64],
        tail_threshold: usize,
    ) -> Result<Self, Error> {
        let (w, words, eq6) = (Lent::new(w), Lent::new(words), *eq6);
        Self::insert(client, move |s| {
            // SAFETY: the lender blocks in `call` until this job has finished.
            GpuDenseSumcheck::start_c02_on_words_with_threshold(s.dev.clone(), unsafe { w.get() }, unsafe { words.get() }, &eq6, tail_threshold)
        })
    }

    /// [`GpuDenseSumcheck::start_c02_streams_with_threshold`] on the service's device.
    pub fn start_c02_streams_with_threshold(
        client: &GpuClient,
        streams: &WeightStreams<E>,
        words: ServiceWords<'_>,
        eq6: &[E; 64],
        tail_threshold: usize,
    ) -> Result<Self, Error> {
        let (st, words, eq6) = (Lent::new(core::slice::from_ref(streams)), words.lend(), *eq6);
        Self::insert(client, move |s| {
            let table = words.table(s);
            // SAFETY: the lender blocks in `call` until this job has finished.
            GpuDenseSumcheck::start_c02_streams_with_threshold(
                s.dev.clone(),
                unsafe { &st.get()[0] },
                unsafe { words.get(table.as_deref()) },
                &eq6,
                tail_threshold,
            )
        })
    }

    /// [`GpuDenseSumcheck::start_fused_round0_with_threshold`] on the service's device.
    pub fn start_fused_round0_with_threshold(client: &GpuClient, w: &[E], m: &[E], tail_threshold: usize) -> Result<Self, Error> {
        Self::start(client, w, m, tail_threshold, GpuDenseSumcheck::start_fused_round0_with_threshold)
    }

    #[track_caller]
    fn with<T: Send + 'static>(&self, f: impl FnOnce(&mut GpuDenseSumcheck<Rc<Device>, E>) -> T + Send + 'static) -> T {
        let id = self.id;
        self.client.call(true, move |s| {
            let session = s.dense.get_mut(&id).expect("dense session live");
            f(session.downcast_mut().expect("a dense session at its field"))
        })
    }

    pub fn round_pair_products(&mut self) -> Result<[E; 3], Error> {
        self.with(|d| d.round_pair_products())
    }

    pub fn bind_checked(&mut self, r: E) -> Result<(), Error> {
        self.with(move |d| d.bind_checked(r))
    }

    /// [`GpuDenseSumcheck::run_rounds`] on the service's device: every device round in one
    /// submission, the challenges drawn there from `t`.
    pub fn run_rounds(&mut self, t: RoundChallenges<E>) -> Result<DeviceRounds<E>, Error> {
        self.with(move |d| d.run_rounds(&t))
    }

    pub fn stats(&self) -> SumcheckStats {
        self.with(|d| d.stats())
    }

    pub fn final_m(&self) -> Option<E> {
        self.with(|d| d.final_m())
    }

    pub fn final_wm(&self) -> Option<(E, E)> {
        self.with(|d| d.final_wm())
    }
}

impl<E: ChallengeField> Drop for ServiceDenseSumcheck<E> {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            s.dense.remove(&id);
        });
    }
}

/// A [`WiringBlocks`] on the service thread: counted, placed, then each block turned into its
/// dense sum-check session.
pub struct ServiceWiringBlocks {
    client: GpuClient,
    id: u64,
}

impl ServiceWiringBlocks {
    /// [`WiringBlocks::touch`] on the service's device.
    pub fn touch(client: &GpuClient, lists: Option<CopyLists<'_>>, cover: &[(u32, u32)]) -> Result<(Self, Vec<bool>), Error> {
        let lent = lists.map(|l| (Lent::new(l.words), Lent::new(l.subwords), l.factors));
        let cover = cover.to_vec();
        let (id, touched) = client.call(false, move |s| -> Result<(u64, Vec<bool>), Error> {
            // SAFETY: the lender blocks in `call` until this job has finished.
            let lists = lent.as_ref().map(|(w, sw, factors)| unsafe { CopyLists { words: w.get(), subwords: sw.get(), factors: *factors } });
            let (blocks, touched) = WiringBlocks::touch(s.dev.clone(), lists, &cover)?;
            let id = s.id();
            s.wiring.insert(id, blocks);
            Ok((id, touched))
        })?;
        Ok((Self { client: client.clone(), id }, touched))
    }

    /// [`WiringBlocks::count`] on the service's device.
    pub fn count(&self, slots: &[Option<u32>], n_slots: usize) -> Result<EntryCounts, Error> {
        let (id, slots) = (self.id, slots.to_vec());
        self.client.call(false, move |s| s.wiring.get_mut(&id).expect("wiring blocks live").count(&slots, n_slots))
    }

    /// [`WiringBlocks::place`] on the service's device.
    pub fn place<E: ChallengeField>(&self, blocks: Vec<ServiceBlockPlan<'_>>, tables: &[E]) -> Result<Vec<PlacedBlock<E>>, Error> {
        let plans: Vec<(LentWords, Vec<(u32, Vec<u32>)>, Option<LentExpand>)> =
            blocks.into_iter().map(|p| (p.words.lend(), p.host, p.expand.map(LentExpand::new))).collect();
        let (id, t) = (self.id, Lent::new(tables));
        self.client.call(false, move |s| {
            let (mut words, mut hosts, mut expands) = (Vec::new(), Vec::new(), Vec::new());
            for (w, h, e) in plans {
                words.push(w);
                hosts.push(h);
                expands.push(e);
            }
            let bufs: Vec<Option<Rc<Buffer>>> = words.iter().map(|w| w.table(s)).collect();
            // SAFETY: the lender blocks in `call` until this job has finished.
            let plans: Vec<BlockPlan<'_>> = words
                .iter()
                .zip(&bufs)
                .zip(hosts)
                .zip(&expands)
                .map(|(((w, b), host), e)| BlockPlan { words: unsafe { w.get(b.as_deref()) }, host, expand: e.as_ref().map(|e| unsafe { e.get() }) })
                .collect();
            s.wiring.get_mut(&id).expect("wiring blocks live").place(&plans, unsafe { t.get() })
        })
    }

    /// [`WiringBlocks::sumcheck`] on the service's device.
    pub fn sumcheck<E: ChallengeField>(&self, slot: usize, scales: &[E], eq6: &[E; 64], tail_threshold: usize) -> Result<ServiceDenseSumcheck<E>, Error> {
        let (blocks, scales, eq6) = (self.id, scales.to_vec(), *eq6);
        let id = self.client.call(false, move |s| -> Result<u64, Error> {
            let session = s.wiring.get_mut(&blocks).expect("wiring blocks live").sumcheck(slot, &scales, &eq6, tail_threshold)?;
            let id = s.id();
            s.dense.insert(id, Box::new(session));
            Ok(id)
        })?;
        Ok(ServiceDenseSumcheck { client: self.client.clone(), id, field: core::marker::PhantomData })
    }

    /// [`WiringBlocks::weights`] on the service's device.
    pub fn weights<E: ChallengeField>(&self, slot: usize, scales: &[E]) -> Result<Vec<E>, Error> {
        let (blocks, scales) = (self.id, scales.to_vec());
        self.client.call(false, move |s| s.wiring.get_mut(&blocks).expect("wiring blocks live").weights(slot, &scales))
    }
}

impl Drop for ServiceWiringBlocks {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            s.wiring.remove(&id);
        });
    }
}

/// The result of a job queued on the service thread, collected with [`Pending::wait`]; jobs of
/// one client run in the order they were queued (`Sync`, so a prover's shared state may hold one).
pub struct Pending<T>(std::sync::Mutex<mpsc::Receiver<Result<T, Box<dyn Any + Send>>>>);

impl<T> Pending<T> {
    /// Block until the job has run and return its result (its panic resumes here).
    pub fn wait(self) -> T {
        let rx = self.0.into_inner().unwrap_or_else(std::sync::PoisonError::into_inner);
        match rx.recv() {
            Ok(Ok(v)) => v,
            Ok(Err(p)) => resume_unwind(p),
            Err(_) => stopped(),
        }
    }
}

/// A [`ZerocheckWords`] on the service thread: a packed region's words, for its bit sums and then
/// its session.
pub struct ServiceZerocheckWords {
    client: GpuClient,
    id: u64,
    rows: usize,
}

impl ServiceZerocheckWords {
    /// [`ZerocheckWords::upload`] on the service's device.
    pub fn upload(client: &GpuClient, a: &[u64], b: &[u64], c: &[u64]) -> Result<Self, Error> {
        let (la, lb, lc) = (Lent::new(a), Lent::new(b), Lent::new(c));
        let id = client.call(false, move |s| -> Result<u64, Error> {
            // SAFETY: the lender blocks in `call` until this job has finished.
            let words = unsafe { ZerocheckWords::upload(s.dev.clone(), la.get(), lb.get(), lc.get()) }?;
            let id = s.id();
            s.zero_words.insert(id, words);
            Ok(id)
        })?;
        Ok(Self { client: client.clone(), id, rows: a.len() })
    }

    /// [`ZerocheckWords::from_lanes`] on the service's device, and its kernel milliseconds.
    pub fn from_lanes(client: &GpuClient, words: ServiceWords<'_>, program: LaneRows, lane_stride: usize, lanes: usize, row_vars: usize) -> Result<(Self, f64), Error> {
        let lent = words.lend();
        let (id, ms) = client.call(false, move |s| -> Result<(u64, f64), Error> {
            let table = lent.table(s);
            // SAFETY: the lender blocks in `call` until this job has finished.
            let words = unsafe { ZerocheckWords::from_lanes(s.dev.clone(), lent.get(table.as_deref()), &program, lane_stride, lanes, row_vars) }?;
            let ms = s.dev.last_kernel_ms().unwrap_or(0.0);
            let id = s.id();
            s.zero_words.insert(id, words);
            Ok((id, ms))
        })?;
        Ok((Self { client: client.clone(), id, rows: lanes << row_vars }, ms))
    }

    /// Rows of a side.
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// [`ZerocheckWords::download`] from the service's device.
    pub fn download(&self) -> Result<Vec<u64>, Error> {
        let id = self.id;
        self.client.call(false, move |s| s.zero_words.get(&id).expect("zerocheck words live").download())
    }

    /// [`ZerocheckWords::bit_sums`] on the service's device, and its kernel milliseconds.
    pub fn bit_sums<E: ChallengeField>(&self, lo: &[E], hi: &[E], live: Option<(&[u64], u32)>) -> Result<(Vec<E>, f64), Error> {
        let (id, lo, hi) = (self.id, Lent::new(lo), Lent::new(hi));
        let live = live.map(|(m, p)| (Lent::new(m), p));
        self.client.call(false, move |s| {
            let words = s.zero_words.get(&id).expect("zerocheck words live");
            // SAFETY: the lender blocks in `call` until this job has finished.
            let sums = unsafe { words.bit_sums(lo.get(), hi.get(), live.as_ref().map(|(m, p)| (m.get(), *p))) }?;
            Ok((sums, s.dev.last_kernel_ms().unwrap_or(0.0)))
        })
    }

    fn into_session<E: ChallengeField>(
        self,
        start: impl FnOnce(ZerocheckWords<Rc<Device>>) -> Result<GpuZerocheck<Rc<Device>, E>, Error> + Send + 'static,
    ) -> Result<ServiceZerocheck<E>, Error> {
        let (words, client, rows) = (self.id, self.client.clone(), self.rows);
        ServiceZerocheck::start(&client, rows, move |s| start(s.zero_words.remove(&words).expect("zerocheck words live")))
    }

    /// [`ZerocheckWords::start`] on the service's device.
    pub fn start<E: ChallengeField>(self, eq6: &[E; 64]) -> Result<ServiceZerocheck<E>, Error> {
        let eq6 = *eq6;
        self.into_session(move |w| w.start(&eq6))
    }

    /// [`ZerocheckWords::start_live`] on the service's device.
    pub fn start_live<E: ChallengeField>(self, eq6: &[E; 64], factors: (Vec<E>, Vec<E>), live: &[u64], period_log: u32) -> Result<ServiceZerocheck<E>, Error> {
        let (eq6, ll) = (*eq6, Lent::new(live));
        // SAFETY: the lender blocks in `call` until this job has finished.
        self.into_session(move |w| unsafe { w.start_live(&eq6, (&factors.0, &factors.1), ll.get(), period_log) })
    }
}

impl Drop for ServiceZerocheckWords {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            s.zero_words.remove(&id);
        });
    }
}

/// A [`GpuZerocheck`] on the service thread, driven round by round from a prover thread: each
/// round's work is queued without waiting, so the rounds of several regions follow each other on
/// the device while the prover thread goes on.
pub struct ServiceZerocheck<E: ChallengeField = BinExt> {
    client: GpuClient,
    id: u64,
    len: usize,
    field: core::marker::PhantomData<fn() -> E>,
}

impl<E: ChallengeField> ServiceZerocheck<E> {
    fn start(client: &GpuClient, len: usize, start: impl FnOnce(&mut Server) -> Result<GpuZerocheck<Rc<Device>, E>, Error> + Send + 'static) -> Result<Self, Error> {
        let id = client.call(false, move |s| -> Result<u64, Error> {
            let session = start(s)?;
            let id = s.id();
            s.zero.insert(id, Box::new(session));
            Ok(id)
        })?;
        Ok(Self { client: client.clone(), id, len, field: core::marker::PhantomData })
    }

    /// The session `id` of the service at the field `E`.
    fn session(s: &mut Server, id: u64) -> &mut GpuZerocheck<Rc<Device>, E> {
        s.zero.get_mut(&id).expect("zerocheck session live").downcast_mut().expect("a zerocheck session at its field")
    }

    /// [`GpuZerocheck::start_words`] on the service's device.
    pub fn start_words(client: &GpuClient, a: &[u64], b: &[u64], c: &[u64], eq6: &[E; 64]) -> Result<Self, Error> {
        let (la, lb, lc, eq6) = (Lent::new(a), Lent::new(b), Lent::new(c), *eq6);
        // SAFETY: the lender blocks in `call` until this job has finished.
        Self::start(client, a.len(), move |s| unsafe { GpuZerocheck::start_words(s.dev.clone(), la.get(), lb.get(), lc.get(), &eq6) })
    }

    #[track_caller]
    fn with<T: Send + 'static>(&self, f: impl FnOnce(&mut GpuZerocheck<Rc<Device>, E>) -> T + Send + 'static) -> T {
        let id = self.id;
        self.client.call(true, move |s| f(Self::session(s, id)))
    }

    /// The tables' current length.
    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// [`GpuZerocheck::sums`], queued.
    pub fn sums(&mut self, lo: Vec<E>, hi: Vec<E>) -> Pending<Result<Option<[E; 2]>, Error>> {
        let id = self.id;
        self.client.spawn(true, move |s| Self::session(s, id).sums(&lo, &hi).map(Some))
    }

    /// [`GpuZerocheck::bind`], queued; the length halves at once.
    pub fn bind(&mut self, r: E, next: Option<(Vec<E>, Vec<E>)>) -> Pending<Result<Option<[E; 2]>, Error>> {
        let id = self.id;
        self.len /= 2;
        self.client.spawn(true, move |s| {
            Self::session(s, id).bind(r, next.as_ref().map(|(lo, hi)| (&lo[..], &hi[..])))
        })
    }

    /// [`GpuZerocheck::download`] and the session's kernel milliseconds.
    pub fn download(&self) -> Result<([Vec<E>; 3], f64), Error> {
        self.with(|z| z.download().map(|t| (t, z.kernel_ms())))
    }

    /// [`GpuZerocheck::start_words_weighted`] on the service's device.
    pub fn start_words_weighted(client: &GpuClient, a: &[u64], b: &[u64], c: &[u64], eq6: &[E; 64], e: &[E]) -> Result<Self, Error> {
        let (la, lb, lc, le, eq6) = (Lent::new(a), Lent::new(b), Lent::new(c), Lent::new(e), *eq6);
        // SAFETY: the lender blocks in `call` until this job has finished.
        Self::start(client, a.len(), move |s| unsafe { GpuZerocheck::start_words_weighted(s.dev.clone(), la.get(), lb.get(), lc.get(), &eq6, le.get()) })
    }

    /// [`GpuZerocheck::start_words_live`] on the service's device.
    #[allow(clippy::too_many_arguments)]
    pub fn start_words_live(
        client: &GpuClient,
        a: &[u64],
        b: &[u64],
        c: &[u64],
        eq6: &[E; 64],
        factors: (Vec<E>, Vec<E>),
        live: &[u64],
        period_log: u32,
    ) -> Result<Self, Error> {
        let (la, lb, lc, ll, eq6) = (Lent::new(a), Lent::new(b), Lent::new(c), Lent::new(live), *eq6);
        // SAFETY: the lender blocks in `call` until this job has finished.
        Self::start(client, a.len(), move |s| unsafe {
            GpuZerocheck::start_words_live(s.dev.clone(), la.get(), lb.get(), lc.get(), &eq6, (&factors.0, &factors.1), ll.get(), period_log)
        })
    }

    /// [`GpuZerocheck::sums_weighted`], queued.
    pub fn sums_weighted(&mut self) -> Pending<Result<Option<[E; 4]>, Error>> {
        let id = self.id;
        self.client.spawn(true, move |s| Self::session(s, id).sums_weighted().map(Some))
    }

    /// [`GpuZerocheck::bind_weighted`], queued; the length halves at once.
    pub fn bind_weighted(&mut self, r: E, next: bool) -> Pending<Result<Option<[E; 4]>, Error>> {
        let id = self.id;
        self.len /= 2;
        self.client.spawn(true, move |s| Self::session(s, id).bind_weighted(r, next))
    }

    /// [`Self::download`] of a weighted session, with its weight table [`GpuZerocheck::weight`].
    pub fn download_weighted(&self) -> Result<([Vec<E>; 3], Vec<E>, f64), Error> {
        self.with(|z| Ok((z.download()?, z.weight()?, z.kernel_ms())))
    }
}

impl<E: ChallengeField> Drop for ServiceZerocheck<E> {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            s.zero.remove(&id);
        });
    }
}

/// A [`GpuSkip`] on the service thread: a skip zerocheck region's rows, uploaded once for its
/// products on the coset and then its row rounds.
pub struct ServiceSkip {
    client: GpuClient,
    id: u64,
    rows: usize,
}

impl ServiceSkip {
    /// [`GpuSkip::start`] on the service's device.
    pub fn start(client: &GpuClient, a: &[u64], b: &[u64], tables: &SkipTables) -> Result<Self, Error> {
        let (la, lb, lt) = (Lent::new(a), Lent::new(b), Lent::new(core::slice::from_ref(tables)));
        let id = client.call(false, move |s| -> Result<u64, Error> {
            // SAFETY: the lender blocks in `call` until this job has finished.
            let session = unsafe { GpuSkip::start(s.dev.clone(), la.get(), lb.get(), &lt.get()[0]) }?;
            let id = s.id();
            s.skip.insert(id, session);
            Ok(id)
        })?;
        Ok(Self { client: client.clone(), id, rows: a.len() / 2 })
    }

    /// [`GpuSkip::from_program`] on the service's device.
    pub fn from_program(
        client: &GpuClient,
        program: &[u32],
        seg_a: ServiceWords<'_>,
        seg_b: ServiceWords<'_>,
        groups: usize,
        kp: usize,
        tables: &SkipTables,
    ) -> Result<Self, Error> {
        let (lp, la, lb, lt) = (Lent::new(program), seg_a.lend(), seg_b.lend(), Lent::new(core::slice::from_ref(tables)));
        let id = client.call(false, move |s| -> Result<u64, Error> {
            let (ta, tb) = (la.table(s), lb.table(s));
            // SAFETY: the lender blocks in `call` until this job has finished.
            let session = unsafe {
                GpuSkip::from_program(s.dev.clone(), lp.get(), la.get(ta.as_deref()), lb.get(tb.as_deref()), groups, kp, &lt.get()[0])
            }?;
            let id = s.id();
            s.skip.insert(id, session);
            Ok(id)
        })?;
        Ok(Self { client: client.clone(), id, rows: kp * groups / 2 })
    }

    /// Rows of the region.
    pub fn rows(&self) -> usize {
        self.rows
    }

    /// [`GpuSkip::products`] and the session's kernel milliseconds so far.
    pub fn products(&mut self, eq_hi: &[BinExt]) -> Result<([BinExt; SKIP_POINTS], f64), Error> {
        let (id, eq) = (self.id, Lent::new(eq_hi));
        self.client.call(true, move |s| {
            let k = s.skip.get_mut(&id).expect("skip session live");
            // SAFETY: the lender blocks in `call` until this job has finished.
            let sums = k.products(unsafe { eq.get() })?;
            Ok((sums, k.kernel_ms()))
        })
    }

    /// [`GpuSkip::into_zerocheck`]: the row rounds' tables, as a [`ServiceZerocheck`].
    pub fn into_zerocheck(self, bitw: &[BinExt; 128]) -> Result<ServiceZerocheck, Error> {
        let (id, bitw, rows) = (self.id, *bitw, self.rows);
        let zid = self.client.call(false, move |s| -> Result<u64, Error> {
            let k = s.skip.remove(&id).expect("skip session live");
            let z = k.into_zerocheck(&bitw)?;
            let zid = s.id();
            s.zero.insert(zid, Box::new(z));
            Ok(zid)
        })?;
        Ok(ServiceZerocheck { client: self.client.clone(), id: zid, len: rows, field: core::marker::PhantomData })
    }
}

impl Drop for ServiceSkip {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            s.skip.remove(&id);
        });
    }
}

/// A [`GpuPointerLinkRowSumcheck`] on the service thread. Each round's evaluation comes back
/// with the job that computed it (the start, or the bind of the round before).
pub struct ServicePointerLinkRowSumcheck<E: ChallengeField = BinExt> {
    client: GpuClient,
    id: u64,
    pending: Option<RowRoundEval<E>>,
}

impl<E: ChallengeField> ServicePointerLinkRowSumcheck<E> {
    /// The session `id` of the service at the field `E`.
    fn session(s: &mut Server, id: u64) -> &mut GpuPointerLinkRowSumcheck<Rc<Device>, E> {
        s.rows.get_mut(&id).expect("row session live").downcast_mut().expect("a row session at its field")
    }

    /// [`GpuPointerLinkRowSumcheck::start_with_threshold`] on the service's device.
    #[allow(clippy::too_many_arguments)]
    pub fn start_with_threshold(
        client: &GpuClient,
        v_scaled: &[E],
        chunks: &[Vec<E>],
        mirrors: &[Vec<E>],
        en: Option<&[E]>,
        tau_rest_round0: &[E],
        tail_threshold: usize,
    ) -> Result<Self, Error> {
        let (v, c, m, en, tau) = (Lent::new(v_scaled), Lent::new(chunks), Lent::new(mirrors), en.map(Lent::new), Lent::new(tau_rest_round0));
        let (id, eval) = client.call(false, move |s| -> Result<(u64, RowRoundEval<E>), Error> {
            // SAFETY: the lender blocks in `call` until this job has finished.
            let mut session = unsafe {
                GpuPointerLinkRowSumcheck::start_with_threshold(
                    s.dev.clone(),
                    v.get(),
                    c.get(),
                    m.get(),
                    en.as_ref().map(|e| e.get()),
                    tau.get(),
                    tail_threshold,
                )
            }?;
            let eval = session.take_round_eval();
            let id = s.id();
            s.rows.insert(id, Box::new(session));
            Ok((id, eval))
        })?;
        Ok(Self { client: client.clone(), id, pending: Some(eval) })
    }

    pub fn take_round_eval(&mut self) -> RowRoundEval<E> {
        self.pending.take().expect("GPU round eval available")
    }

    pub fn stats(&self) -> PointerLinkRowStats {
        let id = self.id;
        self.client.call(true, move |s| Self::session(s, id).stats())
    }

    /// [`GpuPointerLinkRowSumcheck::bind_and_advance`]; the next round's evaluation is kept for
    /// [`Self::take_round_eval`].
    pub fn bind_and_advance(
        &mut self,
        r: E,
        next_tau_rest: &[E],
        next_need_u1: bool,
    ) -> Result<Option<RowTailTables<E>>, Error> {
        let (id, tau) = (self.id, next_tau_rest.to_vec());
        let out = self.client.call(true, move |s| -> Result<(Option<RowTailTables<E>>, Option<RowRoundEval<E>>), Error> {
            let session = Self::session(s, id);
            match session.bind_and_advance(r, &tau, next_need_u1)? {
                None => Ok((None, Some(session.take_round_eval()))),
                Some(tail) => Ok((Some(tail), None)),
            }
        })?;
        self.pending = out.1;
        Ok(out.0)
    }
}

impl<E: ChallengeField> Drop for ServicePointerLinkRowSumcheck<E> {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            s.rows.remove(&id);
        });
    }
}

// ------------------------------------------------------------------------------------------------
// The sidecar's BaseFold commitment
// ------------------------------------------------------------------------------------------------

impl Server {
    fn sidecar(&mut self) -> Rc<GpuBaseFold> {
        self.sidecar.get_or_insert_with(|| GpuBaseFold::new(self.dev.clone())).clone()
    }
}

impl GpuClient {
    /// What the sidecar's BaseFold kernels ran on the service's device so far (every client's).
    pub fn sidecar_stats(&self) -> BaseFoldGpuStats {
        self.call(true, |s| s.sidecar.as_ref().map(|a| a.stats()).unwrap_or_default())
    }

    /// What the sidecar's GKR sessions ran on the service's device so far (every client's).
    pub fn sidecar_gkr_stats(&self) -> GkrGpuStats {
        self.call(true, |s| {
            let mut t = s.sidecar_gkr_done;
            for g in s.sidecar_gkrs.values() {
                t.add(&g.stats());
            }
            t
        })
    }
}

/// The [`SidecarAccelerator`] proxy of a prover thread: each commitment is a job on the service
/// thread, whose codeword stays there (in VRAM) until the prover's handle drops.
pub struct ServiceBaseFold {
    client: GpuClient,
}

impl ServiceBaseFold {
    pub fn new(client: &GpuClient) -> Self {
        Self { client: client.clone() }
    }
}

/// A [`CommitJob`] lent to the service thread: its slices by pointer, its domain's plan cloned.
struct LentCommit {
    field: dsig_sidecar::accel::DeviceField,
    key: (&'static str, usize),
    log_size: usize,
    source: LentSource,
    coeffs: Lent<u64>,
    mask: Lent<u64>,
    salts: Option<dsig_sidecar::accel::SaltStream>,
    layer: usize,
    slots: usize,
    fiber_log: usize,
    mask_slots: usize,
    salt_bytes: usize,
    prefix: u8,
    digest_bytes: usize,
    keep_coeffs: bool,
}

enum LentSource {
    Twiddles(Vec<Lent<u64>>, Option<Vec<Lent<u64>>>),
    Ecfft(EcfftWords),
}

impl LentCommit {
    fn new(job: &CommitJob<'_>) -> Self {
        let source = match &job.domain.source {
            DomainSource::Twiddles { tw0, tw1 } => {
                LentSource::Twiddles(tw0.iter().map(|t| Lent::new(t)).collect(), tw1.as_ref().map(|t| t.iter().map(|x| Lent::new(x)).collect()))
            }
            DomainSource::Ecfft(plan) => LentSource::Ecfft((*plan).clone()),
        };
        Self {
            field: job.field,
            key: job.domain.key,
            log_size: job.domain.log_size,
            source,
            coeffs: Lent::new(job.coeffs),
            mask: Lent::new(job.mask),
            salts: job.salts,
            layer: job.layer,
            slots: job.slots,
            fiber_log: job.fiber_log,
            mask_slots: job.mask_slots,
            salt_bytes: job.salt_bytes,
            prefix: job.prefix,
            digest_bytes: job.digest_bytes,
            keep_coeffs: job.keep_coeffs,
        }
    }

    /// SAFETY: call only inside the job the lender is blocked on.
    unsafe fn get(&self) -> CommitJob<'_> {
        unsafe {
            CommitJob {
                field: self.field,
                domain: DomainWords {
                    key: self.key,
                    log_size: self.log_size,
                    source: match &self.source {
                        LentSource::Twiddles(tw0, tw1) => DomainSource::Twiddles {
                            tw0: tw0.iter().map(|t| t.get()).collect(),
                            tw1: tw1.as_ref().map(|t| t.iter().map(|x| x.get()).collect()),
                        },
                        LentSource::Ecfft(plan) => DomainSource::Ecfft(plan),
                    },
                },
                layer: self.layer,
                coeffs: self.coeffs.get(),
                slots: self.slots,
                fiber_log: self.fiber_log,
                mask: self.mask.get(),
                mask_slots: self.mask_slots,
                salts: self.salts,
                salt_bytes: self.salt_bytes,
                prefix: self.prefix,
                digest_bytes: self.digest_bytes,
                keep_coeffs: self.keep_coeffs,
            }
        }
    }
}

impl SidecarAccelerator for ServiceBaseFold {
    fn commit(&self, job: &CommitJob<'_>) -> Result<(Vec<u8>, Box<dyn DeviceCodeword>), String> {
        let lent = LentCommit::new(job);
        let (root, id) = self.client.call(false, move |s| -> Result<(Vec<u8>, u64), String> {
            // SAFETY: the lender blocks in `call` until this job has finished.
            let job = unsafe { lent.get() };
            let cw = s.sidecar().commit(&job).map_err(|e| format!("GPU BaseFold commitment: {e}"))?;
            let id = s.id();
            let root = cw.root().to_vec();
            s.sidecar_codewords.insert(id, cw);
            Ok((root, id))
        })?;
        Ok((root, Box::new(ServiceCodeword { client: self.client.clone(), id })))
    }

    fn gkr(&self, job: &GkrJob<'_>) -> Result<Box<dyn DeviceGkr>, String> {
        struct LentWiring {
            log_out: usize,
            log_in: usize,
            o1: u32,
            o2: u32,
            arrays: [Lent<u32>; 9],
            words: [Lent<u64>; 3],
        }
        let (field, copies, log_copies) = (job.field, job.copies, job.log_copies);
        let layers: Vec<LentWiring> = job
            .layers
            .iter()
            .map(|l| LentWiring {
                log_out: l.log_out,
                log_in: l.log_in,
                o1: l.o1,
                o2: l.o2,
                arrays: [l.p1_start, l.p1_groups, l.p1_terms, l.p2_start, l.p2_groups, l.p2_terms, l.fw_start, l.fw_groups, l.fw_terms].map(Lent::new),
                words: [l.coeffs, l.z1, l.z2].map(Lent::new),
            })
            .collect();
        let input = Lent::new(job.input);
        let id = self.client.call(false, move |s| -> Result<u64, String> {
            // SAFETY: the lender blocks in `call` until this job has finished.
            let job = unsafe {
                GkrJob {
                    field,
                    copies,
                    log_copies,
                    layers: layers
                        .iter()
                        .map(|l| GkrWiring {
                            log_out: l.log_out,
                            log_in: l.log_in,
                            o1: l.o1,
                            o2: l.o2,
                            p1_start: l.arrays[0].get(),
                            p1_groups: l.arrays[1].get(),
                            p1_terms: l.arrays[2].get(),
                            p2_start: l.arrays[3].get(),
                            p2_groups: l.arrays[4].get(),
                            p2_terms: l.arrays[5].get(),
                            fw_start: l.arrays[6].get(),
                            fw_groups: l.arrays[7].get(),
                            fw_terms: l.arrays[8].get(),
                            coeffs: l.words[0].get(),
                            z1: l.words[1].get(),
                            z2: l.words[2].get(),
                        })
                        .collect(),
                    input: input.get(),
                }
            };
            let g = GpuGkr::new(s.dev.clone(), &job).map_err(|e| format!("GPU GKR session: {e}"))?;
            let id = s.id();
            s.sidecar_gkrs.insert(id, g);
            Ok(id)
        })?;
        Ok(Box::new(ServiceGkr { client: self.client.clone(), id }))
    }

    fn grind(&self, seed: &[u64; 4], bits: u32) -> Result<u64, String> {
        let base = dsig_field::keccak::pow::pow_state(seed, 0);
        self.client.call(true, move |s| s.dev.keccak_pow_grind(&base, 4, 12, bits).map(|(n, _)| n).map_err(|e| format!("GPU grind: {e}")))
    }

    fn commit_bytes(&self, field: &DeviceField, shape: &CommitShape) -> Result<CommitBytes, String> {
        crate::sidecar::commit_bytes(self.client.info(), field, shape).map_err(|e| e.to_string())
    }

    fn gkr_bytes(&self, job: &GkrJob<'_>) -> Result<u64, String> {
        crate::sidecar::gkr_bytes(self.client.info(), job).map_err(|e| e.to_string())
    }

    fn pair_bytes(&self, field: &DeviceField, n: usize) -> Result<u64, String> {
        crate::sidecar::pair_bytes(self.client.info(), field, n).map_err(|e| e.to_string())
    }

    fn reserve(&self, phase: &'static str, field: &DeviceField, own: u64, domains: &[&DomainWords<'_>]) -> Result<Box<dyn Any>, String> {
        let info = self.client.info();
        let shared = domains
            .iter()
            .map(|d| crate::sidecar::domain_bytes(info, field, d).map(|bytes| (d.key, bytes)))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|e| e.to_string())?;
        let r = self.client.reserve(PhaseBytes { phase, own, shared }).map_err(|e| e.to_string())?;
        Ok(Box::new(r))
    }
}

/// A prover thread's handle to a [`GpuGkr`] on the service thread; each call is a short job.
struct ServiceGkr {
    client: GpuClient,
    id: u64,
}

impl ServiceGkr {
    fn with<T: Send + 'static>(&self, f: impl FnOnce(&mut GpuGkr) -> Result<T, crate::Error> + Send + 'static) -> Result<T, String> {
        let id = self.id;
        self.client.call(true, move |s| f(s.sidecar_gkrs.get_mut(&id).expect("GKR session live on the GPU service")).map_err(|e| format!("GPU GKR: {e}")))
    }
}

impl Drop for ServiceGkr {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            if let Some(g) = s.sidecar_gkrs.remove(&id) {
                s.sidecar_gkr_done.add(&g.stats());
            }
        });
    }
}

impl DevicePair for ServiceGkr {
    fn sums(&mut self) -> Result<Vec<u64>, String> {
        self.with(|g| g.sums())
    }

    fn fold_sums(&mut self, r: &[u64]) -> Result<Vec<u64>, String> {
        let r = r.to_vec();
        self.with(move |g| g.fold_sums(&r))
    }

    fn tables(&mut self) -> Result<(Vec<u64>, Vec<u64>), String> {
        self.with(|g| g.tables())
    }

    fn mask_claim(&mut self, mask: &[u64]) -> Result<Vec<u64>, String> {
        let mask = Lent::new(mask);
        // SAFETY: the lender blocks in `call` until this job has finished.
        self.with(move |g| g.mask_claim(unsafe { mask.get() }))
    }

    fn add_mask(&mut self, beta: &[u64]) -> Result<(), String> {
        let beta = beta.to_vec();
        self.with(move |g| g.add_mask(&beta))
    }

    fn commit_f(&mut self, job: &CommitJob<'_>) -> Result<(Vec<u8>, Box<dyn DeviceCodeword>), String> {
        let (lent, id) = (LentCommit::new(job), self.id);
        let (root, cid) = self.client.call(false, move |s| -> Result<(Vec<u8>, u64), String> {
            // SAFETY: the lender blocks in `call` until this job has finished.
            let job = unsafe { lent.get() };
            let bf = s.sidecar();
            let g = s.sidecar_gkrs.get(&id).expect("GKR session live on the GPU service");
            let cw = bf.commit_from(&job, Some(g.f_table())).map_err(|e| format!("GPU BaseFold commitment: {e}"))?;
            let cid = s.id();
            let root = cw.root().to_vec();
            s.sidecar_codewords.insert(cid, cw);
            Ok((root, cid))
        })?;
        Ok((root, Box::new(ServiceCodeword { client: self.client.clone(), id: cid })))
    }
}

impl DeviceGkr for ServiceGkr {
    fn outputs(&mut self) -> Result<Vec<u64>, String> {
        self.with(|g| g.outputs())
    }

    fn weights(&mut self, j: usize, log_lo: usize, terms: &[(&[u64], &[u64])]) -> Result<(), String> {
        let terms: Vec<(Lent<u64>, Lent<u64>)> = terms.iter().map(|(a, b)| (Lent::new(a), Lent::new(b))).collect();
        // SAFETY: the lender blocks in `call` until this job has finished.
        self.with(move |g| g.weights(j, log_lo, &terms.iter().map(|(a, b)| unsafe { (a.get(), b.get()) }).collect::<Vec<_>>()))
    }

    fn phase1(&mut self, j: usize) -> Result<(), String> {
        self.with(move |g| g.phase1(j))
    }

    fn phase2(&mut self, j: usize, log_lo: usize, eq: &[(&[u64], &[u64])]) -> Result<(), String> {
        let eq: Vec<(Lent<u64>, Lent<u64>)> = eq.iter().map(|(a, b)| (Lent::new(a), Lent::new(b))).collect();
        // SAFETY: the lender blocks in `call` until this job has finished.
        self.with(move |g| g.phase2(j, log_lo, &eq.iter().map(|(a, b)| unsafe { (a.get(), b.get()) }).collect::<Vec<_>>()))
    }

    fn sums(&mut self) -> Result<Vec<u64>, String> {
        self.with(|g| g.sums())
    }

    fn fold_sums(&mut self, r: &[u64]) -> Result<Vec<u64>, String> {
        let r = r.to_vec();
        self.with(move |g| g.fold_sums(&r))
    }

    fn tables(&mut self) -> Result<(Vec<u64>, Vec<u64>), String> {
        self.with(|g| g.tables())
    }
}

struct ServiceCodeword {
    client: GpuClient,
    id: u64,
}

impl Drop for ServiceCodeword {
    fn drop(&mut self) {
        let id = self.id;
        self.client.post(true, move |s| {
            s.sidecar_codewords.remove(&id);
        });
    }
}

impl DeviceCodeword for ServiceCodeword {
    fn open(&self, leaves: &[usize]) -> Result<DeviceOpening, String> {
        let (id, leaves) = (self.id, Lent::new(leaves));
        self.client.call(false, move |s| {
            let cw = s.sidecar_codewords.get(&id).expect("sidecar codeword live on the GPU service");
            // SAFETY: the lender blocks in `call` until this job has finished.
            s.sidecar.as_ref().expect("made with the codeword").open(cw, unsafe { leaves.get() }).map_err(|e| format!("GPU BaseFold opening: {e}"))
        })
    }

    fn pair(&self, weights: PairWeights<'_>) -> Result<Box<dyn DevicePair>, String> {
        enum Lw {
            Dense(Lent<u64>),
            Form(Lent<FormTerm>),
        }
        let lw = match weights {
            PairWeights::Dense(v) => Lw::Dense(Lent::new(v)),
            PairWeights::Form(t) => Lw::Form(Lent::new(t)),
        };
        let id = self.id;
        let pid = self.client.call(false, move |s| -> Result<u64, String> {
            let cw = s.sidecar_codewords.get(&id).expect("sidecar codeword live on the GPU service");
            // SAFETY: the lender blocks in `call` until this job has finished.
            let weights = unsafe {
                match &lw {
                    Lw::Dense(v) => PairWeights::Dense(v.get()),
                    Lw::Form(t) => PairWeights::Form(t.get()),
                }
            };
            let g = cw.pair(weights).map_err(|e| format!("GPU sumcheck tables: {e}"))?;
            let pid = s.id();
            s.sidecar_gkrs.insert(pid, g);
            Ok(pid)
        })?;
        Ok(Box::new(ServiceGkr { client: self.client.clone(), id: pid }))
    }
}

/// Run `f` with `client`'s GPU committing every sidecar BaseFold codeword and running every
/// sidecar GKR's tables on this thread ([`dsig_sidecar::accel`]): a field without kernels is an
/// error inside the scope, not a host fallback.
pub fn with_sidecar_service<R>(client: &GpuClient, f: impl FnOnce() -> R) -> R {
    dsig_sidecar::accel::with_sidecar_accelerator(Rc::new(ServiceBaseFold::new(client)), f)
}
