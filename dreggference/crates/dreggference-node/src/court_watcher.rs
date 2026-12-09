// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Worker side of the `Dispute58` court: find every case opened against this worker and answer it.
//!
//! A case lives at a PDA seeded by its challenger, so the worker cannot derive it. The watcher
//! scans the court program for `DRGD5801` accounts whose `WORKER` field is this worker
//! ([`list_worker_cases`]) and answers each from the defense retained for its receipt
//! ([`CaseDefenseSource`], backed by the worker's defense cache and its crash-persistent journal).
//! A worker that lets one of its rounds pass `WORKER_ROUND_TIMEOUT_SLOTS` is slashed, so `serve`
//! runs [`CourtWatcher`] whenever it is given a court program, and `defend` runs the same loop
//! without serving.
//!
//! Once a case is decided for the worker, the watcher also collects it: a bond-direct case is
//! released on the protocol program (`RELEASE_BOND_DISPUTE`) and then closed, which pays the
//! challenger's escrowed bond to the worker. Both instructions are permissionless; losing either
//! race to another caller is not an error.

use crate::chain::{ChainClient, RpcChainClient};
use crate::stream_dispute::{
    defend_dispute58_with_executor, DisputeTxError, DisputeTxExecutor, StreamModelCommitments,
    StreamWorkerDefense, Verdict,
};
use dreggference_sdk::bond_dispute::{bond_dispute_record_pda, ix_release_bond_dispute};
use dreggference_sdk::ix_d58_close_dispute;
use dreggference_wire::col_dispute::dispute58::{
    check_state_magic, off, Dispute58Status, DISPUTE58_CLOSED_MAGIC, DISPUTE58_MAGIC, DISPUTE58_STATE_LEN,
};
use solana_address::Address;
use solana_signer::Signer;
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::{self, JoinHandle};
use std::time::Duration;

/// Cases defended at once by one watcher. Each defense blocks its thread through the challenger's
/// rounds, so the bound is on threads, not on cases: a case over the bound waits for the next poll.
pub const MAX_PARALLEL_CASES: usize = 32;

/// Default scan period: a small fraction of the worker's `4,320`-slot round.
pub const DEFAULT_COURT_POLL: Duration = Duration::from_secs(10);

/// The defense material of one case: the retained [`StreamWorkerDefense`] whose `Y` root the case
/// names, and the model commitments of the matrix (and packed row) its `W` / `H'_W` roots name.
pub trait CaseDefenseSource: Send + Sync {
    /// `Ok(None)` when this worker retains no defense for the case `case_state` describes.
    fn defense_for_case(
        &self,
        case_state: &[u8],
    ) -> Result<Option<(StreamWorkerDefense, StreamModelCommitments)>, String>;
}

/// One live (`DRGD5801`) case naming this worker.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkerCase {
    pub pda: Address,
    pub status: Dispute58Status,
    pub receipt_digest: [u8; 32],
    pub challenger: Address,
    pub deadline_slot: u64,
    /// The bond record of a bond-direct case; `None` for a standalone case.
    pub source_record: Option<Address>,
}

impl WorkerCase {
    pub fn decided(&self) -> bool {
        matches!(
            self.status,
            Dispute58Status::SlashWorker | Dispute58Status::ExonerateWorker
        )
    }

    /// Whether the case is waiting on a worker move. Missing one of these rounds is a timeout
    /// slash, so these cases are defended before any other.
    pub fn worker_turn(&self) -> bool {
        matches!(
            self.status,
            Dispute58Status::WaitingWorkerY
                | Dispute58Status::WaitingWorkerCoarse
                | Dispute58Status::WaitingWorkerFine
        )
    }

    /// Scan priority: worker turns first, then decided cases (collection only), then cases
    /// waiting on the challenger, whose short deadlines would otherwise sort them ahead.
    fn urgency(&self) -> u8 {
        if self.worker_turn() {
            0
        } else if self.decided() {
            1
        } else {
            2
        }
    }

    /// The live case stored at `pda` with account data `st` (`None` for a tombstone or garbage).
    pub fn from_account(pda: Address, st: &[u8]) -> Option<Self> {
        if st.len() != DISPUTE58_STATE_LEN {
            return None;
        }
        let status = check_state_magic(st).ok()?;
        let source: [u8; 32] = st[off::SOURCE_RECORD..off::SOURCE_RECORD + 32].try_into().ok()?;
        Some(Self {
            pda,
            status,
            receipt_digest: st[off::RECEIPT_DIGEST..off::RECEIPT_DIGEST + 32].try_into().ok()?,
            challenger: Address::new_from_array(
                st[off::CHALLENGER..off::CHALLENGER + 32].try_into().ok()?,
            ),
            deadline_slot: u64::from_le_bytes(
                st[off::DEADLINE_SLOT..off::DEADLINE_SLOT + 8].try_into().ok()?,
            ),
            source_record: (source != [0u8; 32]).then(|| Address::new_from_array(source)),
        })
    }
}

/// Every live case of `court_id` naming `worker`: cases waiting on the worker first, then decided
/// cases, then cases waiting on the challenger, each group earliest deadline first. Closed cases
/// leave a `DRGD58CL` tombstone (or no account) and are not listed.
pub fn list_worker_cases<C: ChainClient + ?Sized>(
    chain: &C,
    court_id: &Address,
    worker: &Address,
) -> Result<Vec<WorkerCase>, String> {
    let worker_bytes = worker.to_bytes();
    let accounts = chain
        .get_program_accounts_memcmp(court_id, &DISPUTE58_MAGIC, &[(off::WORKER, &worker_bytes[..])])
        .map_err(|e| format!("scan Dispute58 cases of {worker}: {e}"))?;
    let mut cases: Vec<WorkerCase> = accounts
        .iter()
        .filter(|a| a.data.get(off::WORKER..off::WORKER + 32) == Some(&worker_bytes[..]))
        .filter_map(|a| WorkerCase::from_account(a.address, &a.data))
        .collect();
    sort_cases(&mut cases);
    Ok(cases)
}

fn sort_cases(cases: &mut [WorkerCase]) {
    cases.sort_by_key(|c| (c.urgency(), c.deadline_slot, c.pda.to_bytes()));
}

/// Accept a rejected transaction as a lost race only when a fresh read of `account` shows the
/// effect it was meant to have (`settled`). Any other rejection is an error, so the case is retried
/// on the next scan instead of being recorded as finished with the bond still held.
fn tolerate_race<E: DisputeTxExecutor + ?Sized>(
    exec: &E,
    r: Result<(), DisputeTxError>,
    what: &str,
    account: &Address,
    settled: fn(Option<&[u8]>) -> bool,
) -> Result<(), String> {
    match r {
        Ok(()) => Ok(()),
        Err(DisputeTxError::Rejected(why)) => {
            let now = exec.account_data(account).map_err(|e| format!("{what} rejected ({why}); re-read {account}: {e}"))?;
            if settled(now.as_deref()) {
                Ok(())
            } else {
                Err(format!("{what} rejected and {account} still shows it undone: {why}"))
            }
        }
        Err(e) => Err(format!("{what}: {e}")),
    }
}

/// `RELEASE_BOND_DISPUTE` closes the bond-dispute record.
fn record_closed(data: Option<&[u8]>) -> bool {
    data.is_none_or(|d| d.iter().all(|&b| b == 0))
}

/// `CLOSE_DISPUTE` leaves a `DRGD58CL` tombstone or no account.
fn case_closed(data: Option<&[u8]>) -> bool {
    data.is_none_or(|d| d.iter().all(|&b| b == 0) || d.starts_with(&DISPUTE58_CLOSED_MAGIC))
}

/// Release (bond-direct) and close an exonerated case so its challenger bond reaches the worker.
pub fn collect_exoneration<E: DisputeTxExecutor + ?Sized>(
    exec: &mut E,
    program_id: &Address,
    court_id: &Address,
    case: &WorkerCase,
    worker: &dyn Signer,
) -> Result<(), String> {
    let worker_addr = worker.pubkey();
    if let Some(record) = case.source_record.as_ref() {
        let release = ix_release_bond_dispute(
            program_id,
            &case.challenger,
            &worker_addr,
            &case.pda,
            &case.receipt_digest,
        );
        let r = exec.submit(&[release], worker);
        tolerate_race(exec, r, "RELEASE_BOND_DISPUTE", &bond_dispute_record_pda(program_id, &case.pda), record_closed)?;
        let close = ix_d58_close_dispute(court_id, &case.pda, &case.challenger, &worker_addr, Some(record));
        let r = exec.submit(&[close], worker);
        return tolerate_race(exec, r, "CLOSE_DISPUTE", &case.pda, case_closed);
    }
    let close = ix_d58_close_dispute(court_id, &case.pda, &case.challenger, &worker_addr, None);
    let r = exec.submit(&[close], worker);
    tolerate_race(exec, r, "CLOSE_DISPUTE", &case.pda, case_closed)
}

/// Answer the case at `case.pda` to its verdict, then collect it if the worker won. A case
/// already decided is only collected. Fails if the case still needs the worker and no defense
/// for its receipt is retained.
pub fn defend_case<E: DisputeTxExecutor + ?Sized>(
    exec: &mut E,
    program_id: &Address,
    court_id: &Address,
    case: &WorkerCase,
    worker: &dyn Signer,
    source: &dyn CaseDefenseSource,
) -> Result<Verdict, String> {
    let verdict = match case.status {
        Dispute58Status::SlashWorker => Verdict::SlashWorker,
        Dispute58Status::ExonerateWorker => Verdict::ExonerateWorker,
        _ => {
            let st = exec
                .account_data(&case.pda)?
                .ok_or_else(|| format!("Dispute58 case {} disappeared", case.pda))?;
            let (defense, model) = source.defense_for_case(&st)?.ok_or_else(|| {
                format!(
                    "no retained defense for Dispute58 case {} (receipt {})",
                    case.pda,
                    hex(&case.receipt_digest)
                )
            })?;
            defend_dispute58_with_executor(exec, *court_id, case.pda, worker, &defense, &model)?
        }
    };
    if verdict == Verdict::ExonerateWorker {
        collect_exoneration(exec, program_id, court_id, case, worker)?;
    }
    Ok(verdict)
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Where and how often a [`CourtWatcher`] looks.
#[derive(Clone, Debug)]
pub struct CourtWatcherConfig {
    pub rpc_url: String,
    pub program_id: Address,
    pub court_id: Address,
    pub poll: Duration,
}

/// Counters of a running [`CourtWatcher`].
#[derive(Debug, Default)]
pub struct CourtWatcherStats {
    pub scans: AtomicU64,
    pub scan_errors: AtomicU64,
    pub exonerated: AtomicU64,
    pub slashed: AtomicU64,
    pub defense_errors: AtomicU64,
}

/// Background court watcher: scans every [`CourtWatcherConfig::poll`], and defends each new case
/// on its own thread (at most [`MAX_PARALLEL_CASES`]). A defense that fails (a missed RPC, a
/// transport error) is retried on the next scan while the case stays live.
pub struct CourtWatcher {
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
    stats: Arc<CourtWatcherStats>,
}

impl CourtWatcher {
    pub fn spawn(
        cfg: CourtWatcherConfig,
        worker: Arc<dyn Signer + Send + Sync>,
        source: Arc<dyn CaseDefenseSource>,
    ) -> Result<Self, String> {
        let scanner = RpcChainClient::new(&cfg.rpc_url).map_err(|e| e.to_string())?;
        let stop = Arc::new(AtomicBool::new(false));
        let stats = Arc::new(CourtWatcherStats::default());
        let (stop_t, stats_t) = (Arc::clone(&stop), Arc::clone(&stats));
        let handle = thread::Builder::new()
            .name("dispute58-watcher".into())
            .spawn(move || watch_loop(cfg, scanner, worker, source, stop_t, stats_t))
            .map_err(|e| format!("spawn court watcher: {e}"))?;
        Ok(Self { stop, handle: Some(handle), stats })
    }

    pub fn stats(&self) -> &CourtWatcherStats {
        &self.stats
    }

    /// Block until the watcher thread exits (it runs until [`Self::stop`] or process exit).
    pub fn join(mut self) {
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }

    pub fn stop(&self) {
        self.stop.store(true, Ordering::Relaxed);
    }
}

impl Drop for CourtWatcher {
    fn drop(&mut self) {
        self.stop();
    }
}

fn watch_loop(
    cfg: CourtWatcherConfig,
    scanner: RpcChainClient,
    worker: Arc<dyn Signer + Send + Sync>,
    source: Arc<dyn CaseDefenseSource>,
    stop: Arc<AtomicBool>,
    stats: Arc<CourtWatcherStats>,
) {
    let worker_addr = worker.pubkey();
    let in_flight: Arc<Mutex<BTreeSet<Address>>> = Arc::default();
    // Cases already driven to a verdict this run; pruned to what the scan still sees.
    let finished: Arc<Mutex<BTreeSet<Address>>> = Arc::default();
    while !stop.load(Ordering::Relaxed) {
        stats.scans.fetch_add(1, Ordering::Relaxed);
        match list_worker_cases(&scanner, &cfg.court_id, &worker_addr) {
            Ok(cases) => {
                let live: BTreeSet<Address> = cases.iter().map(|c| c.pda).collect();
                finished.lock().unwrap_or_else(|e| e.into_inner()).retain(|p| live.contains(p));
                for case in cases {
                    if finished.lock().unwrap_or_else(|e| e.into_inner()).contains(&case.pda) {
                        continue;
                    }
                    let mut busy = in_flight.lock().unwrap_or_else(|e| e.into_inner());
                    if busy.contains(&case.pda) {
                        continue;
                    }
                    if busy.len() >= MAX_PARALLEL_CASES {
                        break;
                    }
                    busy.insert(case.pda);
                    drop(busy);
                    let job = CaseJob {
                        cfg: cfg.clone(),
                        case,
                        worker: Arc::clone(&worker),
                        source: Arc::clone(&source),
                        in_flight: Arc::clone(&in_flight),
                        finished: Arc::clone(&finished),
                        stats: Arc::clone(&stats),
                    };
                    if let Err(e) = thread::Builder::new()
                        .name("dispute58-defense".into())
                        .spawn(move || job.run())
                    {
                        eprintln!("[court-watcher] spawn defense thread: {e}");
                    }
                }
            }
            Err(e) => {
                stats.scan_errors.fetch_add(1, Ordering::Relaxed);
                eprintln!("[court-watcher] {e}");
            }
        }
        let mut slept = Duration::ZERO;
        while slept < cfg.poll && !stop.load(Ordering::Relaxed) {
            let step = Duration::from_millis(250).min(cfg.poll - slept);
            thread::sleep(step);
            slept += step;
        }
    }
}

struct CaseJob {
    cfg: CourtWatcherConfig,
    case: WorkerCase,
    worker: Arc<dyn Signer + Send + Sync>,
    source: Arc<dyn CaseDefenseSource>,
    in_flight: Arc<Mutex<BTreeSet<Address>>>,
    finished: Arc<Mutex<BTreeSet<Address>>>,
    stats: Arc<CourtWatcherStats>,
}

/// Clears a case's in-flight marker however its defense thread ends, so a defense that panics is
/// retried on the next scan instead of leaving the case permanently busy.
struct InFlightGuard {
    in_flight: Arc<Mutex<BTreeSet<Address>>>,
    pda: Address,
}

impl Drop for InFlightGuard {
    fn drop(&mut self) {
        self.in_flight.lock().unwrap_or_else(|e| e.into_inner()).remove(&self.pda);
    }
}

fn panic_message(payload: &(dyn std::any::Any + Send)) -> String {
    payload
        .downcast_ref::<&str>()
        .map(|s| (*s).to_string())
        .or_else(|| payload.downcast_ref::<String>().cloned())
        .unwrap_or_else(|| "non-string panic payload".into())
}

impl CaseJob {
    fn run(self) {
        self.run_with(|url| RpcChainClient::new(url).map_err(|e| e.to_string()))
    }

    /// [`Self::run`] over the executor `connect` opens for `cfg.rpc_url`.
    fn run_with<E: DisputeTxExecutor, F: FnOnce(&str) -> Result<E, String>>(self, connect: F) {
        let pda = self.case.pda;
        let _guard = InFlightGuard { in_flight: Arc::clone(&self.in_flight), pda };
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            connect(&self.cfg.rpc_url)
                .and_then(|mut exec| {
                    defend_case(
                        &mut exec,
                        &self.cfg.program_id,
                        &self.cfg.court_id,
                        &self.case,
                        &self.worker,
                        self.source.as_ref(),
                    )
                })
        }))
        .unwrap_or_else(|p| Err(format!("defense panicked: {}", panic_message(p.as_ref()))));
        match result {
            Ok(verdict) => {
                let counter = match verdict {
                    Verdict::ExonerateWorker => &self.stats.exonerated,
                    Verdict::SlashWorker => &self.stats.slashed,
                };
                counter.fetch_add(1, Ordering::Relaxed);
                eprintln!("[court-watcher] case {pda}: {verdict:?}");
                self.finished.lock().unwrap_or_else(|e| e.into_inner()).insert(pda);
            }
            Err(e) => {
                self.stats.defense_errors.fetch_add(1, Ordering::Relaxed);
                eprintln!("[court-watcher] case {pda}: {e}; retrying next scan");
            }
        }
    }
}

#[cfg(test)]
mod order_tests {
    use super::*;
    use solana_keypair::Keypair;

    fn case(status: Dispute58Status, deadline_slot: u64) -> WorkerCase {
        WorkerCase {
            pda: Address::new_unique(),
            status,
            receipt_digest: [0u8; 32],
            challenger: Address::new_unique(),
            deadline_slot,
            source_record: None,
        }
    }

    /// A challenger-turn case due sooner must not be scanned ahead of a case the worker has to
    /// answer: with every defense thread busy, the worker-turn case would miss its round.
    #[test]
    fn worker_turn_cases_sort_ahead_of_sooner_challenger_turn_cases() {
        let challenger_turn = case(Dispute58Status::WaitingPickChunk, 150);
        let decided = case(Dispute58Status::ExonerateWorker, 100);
        let worker_late = case(Dispute58Status::WaitingWorkerFine, 4_400);
        let worker_early = case(Dispute58Status::WaitingWorkerY, 4_320);
        let mut cases =
            vec![challenger_turn.clone(), decided.clone(), worker_late.clone(), worker_early.clone()];
        sort_cases(&mut cases);
        let order: Vec<Address> = cases.iter().map(|c| c.pda).collect();
        assert_eq!(order, vec![worker_early.pda, worker_late.pda, decided.pda, challenger_turn.pda]);
    }

    struct CaseStateOnly(Vec<u8>);

    impl DisputeTxExecutor for CaseStateOnly {
        fn submit(&mut self, _: &[solana_instruction::Instruction], _: &dyn Signer) -> Result<(), crate::stream_dispute::DisputeTxError> {
            unreachable!("the defense panics before any transaction")
        }
        fn account_data(&self, _: &Address) -> Result<Option<Vec<u8>>, String> { Ok(Some(self.0.clone())) }
        fn current_slot(&self) -> Result<u64, String> { Ok(0) }
        fn wait_until_slot(&mut self, _: u64) -> Result<(), String> { Ok(()) }
    }

    struct PanickingSource;

    impl CaseDefenseSource for PanickingSource {
        fn defense_for_case(&self, _: &[u8]) -> Result<Option<(StreamWorkerDefense, StreamModelCommitments)>, String> {
            panic!("defense blew up")
        }
    }

    /// Review 2026-12-08 sec. 3, "Stuck court case": through the job the watcher spawns, a defense
    /// that panics is reported as a defense error, is not marked finished, and leaves the case
    /// free for the next scan. Removing `catch_unwind` from `CaseJob::run_with` makes this test
    /// panic; removing the guard leaves the marker set.
    #[test]
    fn case_job_run_survives_a_panicking_defense_and_frees_the_case() {
        let in_flight: Arc<Mutex<BTreeSet<Address>>> = Arc::default();
        let finished: Arc<Mutex<BTreeSet<Address>>> = Arc::default();
        let stats: Arc<CourtWatcherStats> = Arc::default();
        let live = case(Dispute58Status::WaitingWorkerY, 4_320);
        in_flight.lock().unwrap().insert(live.pda);
        let job = CaseJob {
            cfg: CourtWatcherConfig {
                rpc_url: "unused".into(),
                program_id: Address::new_unique(),
                court_id: Address::new_unique(),
                poll: Duration::from_secs(1),
            },
            case: live.clone(),
            worker: Arc::new(Keypair::new()),
            source: Arc::new(PanickingSource),
            in_flight: Arc::clone(&in_flight),
            finished: Arc::clone(&finished),
            stats: Arc::clone(&stats),
        };
        job.run_with(|_| Ok(CaseStateOnly(vec![0u8; 8])));
        assert!(!in_flight.lock().unwrap().contains(&live.pda), "case left busy");
        assert!(!finished.lock().unwrap().contains(&live.pda), "a panicked defense is not a verdict");
        assert_eq!(stats.defense_errors.load(Ordering::Relaxed), 1);
    }

    /// Rejects every transaction; `accounts` is what a re-read sees.
    struct RejectingChain(std::collections::BTreeMap<Address, Vec<u8>>);

    impl DisputeTxExecutor for RejectingChain {
        fn submit(&mut self, _: &[solana_instruction::Instruction], _: &dyn Signer) -> Result<(), crate::stream_dispute::DisputeTxError> {
            Err(crate::stream_dispute::DisputeTxError::Rejected("custom program error".into()))
        }
        fn account_data(&self, a: &Address) -> Result<Option<Vec<u8>>, String> { Ok(self.0.get(a).cloned()) }
        fn current_slot(&self) -> Result<u64, String> { Ok(0) }
        fn wait_until_slot(&mut self, _: u64) -> Result<(), String> { Ok(()) }
    }

    /// Ledger F11-NPC-07: a rejected `RELEASE_BOND_DISPUTE` / `CLOSE_DISPUTE` was always treated as a
    /// lost race, so the case was marked finished with the bond record and case still open.
    #[test]
    fn rejected_collection_counts_as_a_race_only_if_the_chain_shows_it_done() {
        let program = Address::new_unique();
        let court = Address::new_unique();
        let worker = Keypair::new();
        let mut c = case(Dispute58Status::ExonerateWorker, 0);
        c.source_record = Some(Address::new_unique());
        let record = bond_dispute_record_pda(&program, &c.pda);
        let mut open_case = vec![0u8; 64];
        open_case[..8].copy_from_slice(&DISPUTE58_MAGIC);

        // Both still open: a genuine rejection, so the collection fails and is retried.
        let mut chain = RejectingChain([(record, vec![1u8; 40]), (c.pda, open_case.clone())].into());
        assert!(collect_exoneration(&mut chain, &program, &court, &c, &worker).unwrap_err().contains("RELEASE_BOND_DISPUTE"));
        // Record released by someone else, case still open: CLOSE_DISPUTE's rejection is real.
        chain.0.remove(&record);
        assert!(collect_exoneration(&mut chain, &program, &court, &c, &worker).unwrap_err().contains("CLOSE_DISPUTE"));
        // Both done by a racing transaction: the rejections were lost races.
        let mut tomb = vec![0u8; 64];
        tomb[..8].copy_from_slice(&DISPUTE58_CLOSED_MAGIC);
        chain.0.insert(c.pda, tomb);
        collect_exoneration(&mut chain, &program, &court, &c, &worker).unwrap();
        chain.0.remove(&c.pda);
        collect_exoneration(&mut chain, &program, &court, &c, &worker).unwrap();
    }

    /// A panicking defense clears its in-flight marker, so the next scan retries the case.
    #[test]
    fn panicking_defense_releases_its_in_flight_marker() {
        let in_flight: Arc<Mutex<BTreeSet<Address>>> = Arc::default();
        let pda = Address::new_unique();
        in_flight.lock().unwrap().insert(pda);
        let set = Arc::clone(&in_flight);
        let joined = thread::spawn(move || {
            let _guard = InFlightGuard { in_flight: set, pda };
            panic!("defense blew up");
        })
        .join();
        assert!(joined.is_err());
        assert!(!in_flight.lock().unwrap_or_else(|e| e.into_inner()).contains(&pda));
    }
}

#[cfg(all(test, feature = "litesvm-harness"))]
mod tests {
    use super::*;
    use crate::chain::LiteSvmChainClient;
    use dreggference_wire::col_dispute::dispute58::{DISPUTE58_CLOSED_MAGIC, DISPUTE58_TOMBSTONE_LEN};

    fn case_state(worker: &Address, status: Dispute58Status, deadline: u64) -> Vec<u8> {
        let mut st = vec![0u8; DISPUTE58_STATE_LEN];
        st[..8].copy_from_slice(&DISPUTE58_MAGIC);
        st[off::STATUS] = status as u8;
        st[off::RECEIPT_DIGEST..off::RECEIPT_DIGEST + 32].fill(0x5A);
        st[off::WORKER..off::WORKER + 32].copy_from_slice(&worker.to_bytes());
        st[off::CHALLENGER..off::CHALLENGER + 32].fill(0xC1);
        st[off::DEADLINE_SLOT..off::DEADLINE_SLOT + 8].copy_from_slice(&deadline.to_le_bytes());
        st
    }

    #[test]
    fn worker_case_scan_finds_only_live_cases_naming_this_worker() {
        let mut chain = LiteSvmChainClient::new();
        let court = Address::new_unique();
        let me = Address::new_unique();
        let other = Address::new_unique();
        let (late, early, theirs, closed, foreign_owner) = (
            Address::new_unique(),
            Address::new_unique(),
            Address::new_unique(),
            Address::new_unique(),
            Address::new_unique(),
        );
        chain
            .set_raw_account(late, case_state(&me, Dispute58Status::WaitingWorkerCoarse, 900), court)
            .unwrap();
        let mut bonded = case_state(&me, Dispute58Status::WaitingWorkerY, 500);
        bonded[off::SOURCE_RECORD..off::SOURCE_RECORD + 32].fill(0xB0);
        chain.set_raw_account(early, bonded, court).unwrap();
        chain
            .set_raw_account(theirs, case_state(&other, Dispute58Status::WaitingWorkerY, 100), court)
            .unwrap();
        let mut tomb = vec![0u8; DISPUTE58_TOMBSTONE_LEN];
        tomb[..8].copy_from_slice(&DISPUTE58_CLOSED_MAGIC);
        chain.set_raw_account(closed, tomb, court).unwrap();
        chain
            .set_raw_account(
                foreign_owner,
                case_state(&me, Dispute58Status::WaitingWorkerY, 50),
                Address::new_unique(),
            )
            .unwrap();

        let cases = list_worker_cases(&chain, &court, &me).unwrap();
        assert_eq!(cases.iter().map(|c| c.pda).collect::<Vec<_>>(), vec![early, late]);
        assert_eq!(cases[0].status, Dispute58Status::WaitingWorkerY);
        assert_eq!(cases[0].source_record, Some(Address::new_from_array([0xB0; 32])));
        assert_eq!(cases[0].challenger, Address::new_from_array([0xC1; 32]));
        assert_eq!(cases[1].source_record, None);
        assert!(!cases[1].decided());
    }
}
