// SPDX-License-Identifier: AGPL-3.0-or-later
//! What an operator asks a node: whether it can do its work (`GET /ready`), and how it stands (`GET /status` as JSON, `GET /metrics` for Prometheus).

use std::collections::{BTreeMap, VecDeque};
use std::fmt::Write as _;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::config::RoleKind;

/// The disk that `dir` is on: what this process may still write there, how large it is, and by what several nodes on one disk are known to be. `None` where the system does not say.
pub fn disk(dir: &std::path::Path) -> Option<Value> {
    use std::os::unix::ffi::OsStrExt as _;
    use std::os::unix::fs::MetadataExt as _;
    let path = std::ffi::CString::new(dir.as_os_str().as_bytes()).ok()?;
    let mut s = std::mem::MaybeUninit::<libc::statvfs>::uninit();
    // SAFETY: `path` ends with a zero, and `s` is written whole where the call says that it went well.
    let s = unsafe { (libc::statvfs(path.as_ptr(), s.as_mut_ptr()) == 0).then(|| s.assume_init()) }?;
    let bytes = |blocks: u64| blocks.saturating_mul(s.f_frsize as u64);
    #[allow(clippy::unnecessary_cast)]
    let (free, all) = (bytes(s.f_bavail as u64), bytes(s.f_blocks as u64));
    Some(json!({ "free_bytes": free, "total_bytes": all, "device": std::fs::metadata(dir).ok()?.dev() }))
}

#[derive(Default)]
struct Seen {
    answered: Option<Instant>,
    error: Option<String>,
    doing: Option<(String, Instant)>,
    taken: u64,
    refused: u64,
    last_refusal: Option<String>,
    /// What the payer had when it was last asked for.
    payer: Option<(u64, Instant)>,
    /// Lamports per day, remaining hours after rent and seconds of observations used.
    budget: Option<(u64, u64, u64)>,
    balances: VecDeque<(Instant, u64)>,
    /// What L1 refused for want of lamports in the settler's purse, and what the payer had when that was seen first. It is over with the next settlement, or when the payer is given more.
    short: Option<(String, Option<u64>)>,
}

impl Seen {
    /// The payer has `lamports`, with what its settlements hold. More than it had when L1 refused it is a gift, and whether that is enough the next settlement says.
    fn given(&mut self, lamports: u64) {
        match &mut self.short {
            Some((_, Some(had))) if lamports > *had => self.short = None,
            Some((_, had)) => *had = Some(had.map_or(lamports, |h| h.min(lamports))),
            None => {}
        }
    }
}

/// A sequencer whose payer has less than this many lamports cannot settle for long: a batch settled by proof cost 793,000 on Devnet (docs/guide/monitoring.md), so it is some 25 batches.
pub const LEAST_PAYER: u64 = 20_000_000;
/// Net spend over the last hour, starting afresh on a top-up. Moving
/// lamports between liquid funds and kept rent does not move this balance.
/// Wait ten minutes for a sample. With no observed spend use the budget.
fn recent(samples: &mut VecDeque<(Instant, u64)>, now: Instant, balance: u64) -> Option<(u64, u64)> {
    if samples.back().is_some_and(|p| balance > p.1) {
        samples.clear();
    }
    while samples.front().is_some_and(|p| now.duration_since(p.0).as_secs() > 3600) {
        samples.pop_front();
    }
    samples.push_back((now, balance));
    let &(then, had) = samples.front()?;
    let secs = now.duration_since(then).as_secs();
    if secs < 600 || had <= balance {
        return None;
    }
    let daily = (u128::from(had - balance) * 86_400).div_ceil(u128::from(secs));
    Some((daily.min(u128::from(u64::MAX)) as u64, secs))
}

#[test]
fn idle_purse_rate_tracks_recent_spending_and_resets_on_funding() {
    let mut values = VecDeque::new();
    let start = Instant::now();
    let mut sample = |secs, balance| recent(&mut values, start + Duration::from_secs(secs), balance);
    assert_eq!(sample(0, 1000), None);
    assert_eq!(sample(590, 900), None);
    assert_eq!(sample(600, 900), Some((14_400, 600)));
    assert_eq!(sample(4200, 800), Some((2400, 3600)));
    assert_eq!(sample(4201, 2000), None);
    assert_eq!(sample(4801, 2000), None);
    assert_eq!(sample(5401, 1900), Some((7200, 1200)));
}

/// How often the payer's balance is asked for: a provider counts the calls.
const PAYER_EVERY: Duration = Duration::from_secs(30);

/// A batch settles in seconds, and one that waits longer than this in milliseconds, with none before it settled meanwhile, stands.
const STANDS_MS: u64 = 180_000;

/// How long L1 may be silent, at the least, before a node says that it cannot go by it.
pub(crate) const LEAST_PATIENCE: Duration = Duration::from_secs(10);

/// What the L1 thread of a node is at.
pub struct L1Watch {
    begun: Instant,
    /// Silence for longer than this is a failure.
    patience: Duration,
    seen: Mutex<Seen>,
    /// Somebody wants it to look now ([`crate::core::NodeEffect::LookAtL1`]).
    look: Arc<AtomicBool>,
}

/// How often it asks whether somebody wants it to look.
const HEEDS: Duration = Duration::from_millis(20);

impl L1Watch {
    pub fn new(poll: Duration, look: Arc<AtomicBool>) -> Self {
        L1Watch { begun: Instant::now(), patience: (20 * poll).max(LEAST_PATIENCE), seen: Mutex::default(), look }
    }

    /// Wait until `every` is over, or something `done` on L1, or somebody wants it to look. `false`: nothing is done there any more.
    pub fn rests(&self, every: Duration, done: &std::sync::mpsc::Receiver<()>) -> bool {
        let end = Instant::now() + every;
        while !self.look.swap(false, Ordering::Relaxed) {
            let left = end.saturating_duration_since(Instant::now());
            match done.recv_timeout(left.min(HEEDS)) {
                Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => return false,
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) if left > HEEDS => {}
                _ => break,
            }
        }
        true
    }

    fn seen(&self) -> std::sync::MutexGuard<'_, Seen> {
        self.seen.lock().unwrap_or_else(|e| e.into_inner())
    }

    pub fn answered(&self) {
        let mut s = self.seen();
        (s.answered, s.error) = (Some(Instant::now()), None);
    }

    pub fn silent(&self, why: &str) {
        self.seen().error = Some(why.into());
    }

    /// Whether it is time to ask for the payer's balance again.
    pub fn wants_payer(&self) -> bool {
        self.seen().payer.is_none_or(|p| p.1.elapsed() >= PAYER_EVERY)
    }

    pub fn payer_has(&self, lamports: u64) {
        let mut s = self.seen();
        s.given(lamports);
        s.payer = Some((lamports, Instant::now()));
        s.budget = None;
    }

    pub fn settler_has(&self, liquid: u64, held: u64, reserve: u64, daily: u64) {
        let mut s = self.seen();
        let now = Instant::now();
        s.given(liquid.saturating_add(held));
        s.payer = Some((liquid, now));
        let free = liquid.saturating_sub(reserve.saturating_sub(held));
        let (rate, secs) = recent(&mut s.balances, now, liquid.saturating_add(held)).unwrap_or((daily, 0));
        s.budget = Some((rate, crate::bill::hours(free, rate), secs));
    }

    pub fn begins(&self, action: &str) {
        self.seen().doing = Some((action.into(), Instant::now()));
    }

    /// What came of the action that began last. What to raise an alarm with, where it failed for want of lamports to settle with.
    pub fn ends<T>(&self, r: &Result<T, String>) -> Option<String> {
        let mut s = self.seen();
        let what = s.doing.take().map_or(String::new(), |d| d.0);
        match r {
            Ok(_) => {
                s.taken += 1;
                if what.starts_with("Settle") {
                    s.short = None;
                }
                None
            }
            Err(e) => {
                s.refused += 1;
                s.last_refusal = Some(format!("{what}: {e}"));
                let short = e.find(crate::l1::SHORT).map(|at| e[at..].to_string())?;
                // The first look at the purse after this says what it has now.
                s.short = Some((short.clone(), None));
                Some(short)
            }
        }
    }

    fn short(&self) -> Option<String> {
        self.seen().short.as_ref().map(|s| s.0.clone())
    }

    fn last_refusal(&self) -> Option<String> {
        self.seen().last_refusal.clone()
    }

    /// Why this node cannot go by L1 now.
    fn trouble(&self) -> Option<String> {
        let s = self.seen();
        let quiet = s.answered.unwrap_or(self.begun).elapsed();
        if s.answered.is_some() && quiet <= self.patience {
            return None;
        }
        let why = s.error.as_deref().unwrap_or("no answer yet");
        Some(format!("L1 has not answered for {} s: {why}", quiet.as_secs()))
    }

    pub fn to_json(&self) -> Value {
        let s = self.seen();
        json!({
            "answered_ms_ago": s.answered.map(|t| t.elapsed().as_millis() as u64), "patience_ms": self.patience.as_millis() as u64, "error": s.error, "actions_taken": s.taken, "actions_refused": s.refused,
            "payer_sample_seconds": s.budget.map(|p| p.2), "payer_hours_left": s.budget.map(|p| p.1), "payer_lamports_per_day": s.budget.map(|p| p.0.to_string()),
            "short_of_lamports": s.short.as_ref().map(|x| &x.0), "last_refusal": s.last_refusal, "payer_lamports": s.payer.map(|p| p.0.to_string()), "doing": s.doing.as_ref().map(|d| json!({ "action": d.0, "for_ms": d.1.elapsed().as_millis() as u64 })),
        })
    }
}

/// How many of the last alarms `/status` has.
const LAST_ALARMS: usize = 16;

#[derive(Default)]
struct Raised {
    counts: BTreeMap<String, u64>,
    last: VecDeque<(Instant, String, String)>,
}

/// What a node's state machine found wrong, since the process began: a member that voted twice, a batch that cannot be proved, a hand-over that fails.
#[derive(Default)]
pub struct Alarms(Mutex<Raised>);

impl Alarms {
    /// Count an alarm. Whether it says something else than the last of its kind: one that is raised at each look is one line of the log.
    pub fn raise(&self, kind: &str, detail: &str) -> bool {
        let mut r = self.0.lock().unwrap_or_else(|e| e.into_inner());
        *r.counts.entry(kind.into()).or_default() += 1;
        let new = r.last.iter().rfind(|l| l.1 == kind).is_none_or(|l| l.2 != detail);
        if let Some(l) = r.last.iter_mut().rfind(|l| l.1 == kind && l.2 == detail) {
            l.0 = Instant::now();
        } else {
            r.last.push_back((Instant::now(), kind.into(), detail.into()));
            if r.last.len() > LAST_ALARMS {
                r.last.pop_front();
            }
        }
        new
    }

    pub fn to_json(&self) -> Value {
        let r = self.0.lock().unwrap_or_else(|e| e.into_inner());
        let last: Vec<Value> = r.last.iter().rev().map(|(at, kind, detail)| json!({ "kind": kind, "detail": detail, "ms_ago": at.elapsed().as_millis() as u64 })).collect();
        json!({ "counts": r.counts, "last": last })
    }
}

/// How a reason begins that is no more than how far the node is behind: that passes, or something else is the matter, which it says too.
pub const LACKS: &str = "it does not have";

/// Why a node of `role` with this status cannot do its work; empty when it can.
pub fn unready(role: RoleKind, l1: &L1Watch, status: &Value) -> Vec<String> {
    let mut why: Vec<String> = l1.trouble().into_iter().collect();
    let vault = &status["vault"];
    // It signs nothing that the disk does not have first. Without this line it would only be silent.
    if let Some(e) = status["disk_error"].as_str() {
        why.push(format!("its disk does not take what this node writes, and it signs nothing that is not there first: {e}"));
    }
    // In a frozen vault a light client shows accounts, and a watchtower has done its work: the others have none.
    if vault["frozen"] == true && !matches!(role, RoleKind::LightClient | RoleKind::Watchtower) {
        why.push("the vault is frozen: this network has ended".into());
    }
    if role == RoleKind::LightClient && status["shows_settled"] == false {
        why.push(format!("{LACKS} the state after batch {}, the last that L1 settled", vault["seq"].as_u64().unwrap_or(0).saturating_sub(1)));
    }
    // A producer can fall behind while another producer settles batches. A rolling restart also
    // needs each committee member to catch up before the next one goes down.
    let (next, settled) = (status["certified_seq"].as_u64().map_or(0, |n| n + 1), vault["seq"].as_u64().unwrap_or(0));
    if matches!(role, RoleKind::Committee | RoleKind::Sequencer) && next < settled && vault["frozen"] != true {
        why.push(format!("{LACKS} the batches from {next} on, of which L1 has settled those before {settled}"));
    }
    if role == RoleKind::LightClient && status["notes_whole"] == false {
        why.push(format!("{LACKS} the notes of every batch yet: a wallet that asks it may miss some of its own"));
    }
    if vault["solvent"] == false {
        why.push(format!("the vault holds {} lamports and owes {}", vault["held_lamports"], vault["owed_lamports"]));
    }
    let payer = l1.seen().payer.map(|p| p.0).filter(|n| *n < LEAST_PAYER);
    if let Some(n) = payer.filter(|_| role == RoleKind::Sequencer && vault["frozen"] != true) {
        why.push(format!("the account that pays for its transactions has {n} lamports: fill it up before batches stop settling"));
    }
    if let Some(short) = l1.short().filter(|_| vault["frozen"] != true) {
        why.push(short);
    }
    let held = &status["unprovable"]["held_back"];
    if held.is_object() && vault["frozen"] != true {
        let for_ms = held["for_ms"].as_u64().unwrap_or(0);
        match held["entry"].as_u64() {
            Some(n) if for_ms > STANDS_MS => why.push(format!("entry {n} of L1's queue, and none after it, can be taken in for {} s: {}", for_ms / 1_000, held["why"].as_str().unwrap_or(""))),
            Some(_) => {}
            None => why.push(format!("no batch can be made at {}: {}", held["seq"], held["why"].as_str().unwrap_or(""))),
        }
    }
    // The process is up and answers, and nothing settles. Nobody sees that unless it is said here.
    let s = &status["standing"];
    let for_ms = s["for_ms"].as_u64().unwrap_or(0);
    if vault["frozen"] != true && (s["stuck"] == true || for_ms > STANDS_MS) {
        let refusal = l1.last_refusal().map_or(String::new(), |r| format!("; L1 last refused {r}"));
        why.push(format!("batch {} has not settled for {} s: {}{refusal}", s["seq"], for_ms / 1_000, s["why"].as_str().unwrap_or("")));
    }
    why
}

/// Name, whether it only grows, what it says, and where the status has it.
const METRICS: &[(&str, bool, &str, &str)] = &[
    ("l1_slot", false, "Newest slot of L1 that the node has seen", "/l1_slot"),
    ("l1_answer_age_milliseconds", false, "Time since L1 last answered", "/l1/answered_ms_ago"),
    ("l1_action_milliseconds", false, "How long the L1 action in hand has taken so far; absent when there is none", "/l1/doing/for_ms"),
    ("l1_actions_taken_total", true, "L1 actions that were carried out", "/l1/actions_taken"),
    ("l1_actions_refused_total", true, "L1 actions that failed or had no answer", "/l1/actions_refused"),
    ("payer_hours_left", false, "Estimated whole hours of producer fees after settlement rent", "/l1/payer_hours_left"),
    ("payer_lamports_per_day", false, "Estimated daily producer spend in lamports", "/l1/payer_lamports_per_day"),
    ("payer_lamports", false, "What the account has that pays for this node's transactions; absent where there is none", "/l1/payer_lamports"),
    ("vault_seq", false, "Number of the batch L1 settles next", "/vault/seq"),
    ("vault_inbox", false, "First entry of L1's queue that no settled batch took in", "/vault/inbox"),
    ("vault_deposits_waiting", false, "Entries of L1's queue that no settled batch took in", "/vault/deposits_waiting"),
    ("vault_frozen", false, "1 when the vault is frozen for good", "/vault/frozen"),
    ("vault_staked", false, "All that is staked, in the token's smallest unit", "/vault/staked"),
    ("vault_operator_convicted", false, "1 when the operator's stake was taken for a fault", "/vault/convicted"),
    ("vault_queue_slots_left", false, "Slots until no batch settles that leaves the oldest entry of L1's queue behind; absent when none waits", "/vault/queue_slots_left"),
    ("vault_force_slots_left", false, "Slots until anybody's proof settles a batch that takes L1's queue in, without the committee; absent when none waits or the vault has no such window", "/vault/force_slots_left"),
    ("vault_wind_slots_left", false, "Slots until anybody may freeze the vault", "/vault/wind_slots_left"),
    ("vault_bonded", false, "The operator's bond, in the token's smallest unit", "/vault/bonded"),
    ("vault_held_lamports", false, "Lamports in the vault beyond its rent", "/vault/held_lamports"),
    ("vault_owed_lamports", false, "Lamports of the settled ledger and of the entries that wait", "/vault/owed_lamports"),
    ("vault_solvent", false, "1 when the vault holds what it owes", "/vault/solvent"),
    ("certified_seq", false, "Newest certified batch the node has checked", "/certified_seq"),
    ("batches_certified_unsettled", false, "Batches that a quorum certified, as far as the node has them, and L1 has not settled", "/certified_unsettled"),
    ("flow_reserve_lamports", false, "Lamports that private orders' crossings left in the shielded account beyond its notes, and draw on", "/flow_reserve/lamports"),
    ("flow_reserve_tokens", false, "The same of the pool's token, in its smallest unit", "/flow_reserve/tokens"),
    ("wal_records", false, "Records in the write-ahead log since it was last cut", "/wal_records"),
    ("wal_bytes", false, "Size of the write-ahead log", "/wal_bytes"),
    ("disk_free_bytes", false, "What may still be written to the disk that the node's directory is on", "/disk/free_bytes"),
    ("disk_refuses", false, "1 when the node's last write failed: it signs nothing until one succeeds", "/disk_refuses"),
    ("next_seq", false, "Number of the batch that takes what is sent now", "/next_seq"),
    ("batches_unsettled", false, "Batches sequenced and not settled on L1", "/unsettled"),
    ("batch_standing_milliseconds", false, "How long the first unsettled batch has waited since one settled; absent when there is none", "/standing/for_ms"),
    ("batch_stuck", false, "1 when a locked batch cannot be proved, and nothing goes on", "/standing/stuck"),
    ("batches_unprovable_total", true, "Drafts that could not be proved, and were made again without what spoiled them", "/unprovable/count"),
    ("queue_entry_held_back", false, "Entry of L1's queue with which no batch can be proved; absent when there is none", "/unprovable/held_back/entry"),
    ("tickets_left", false, "Single-use tickets that this node can still give in the epoch that runs", "/tickets_left"),
    ("envelopes_held_back", false, "Envelopes in no batch yet, since too few of the members that would open them answer or a key of theirs is not here", "/envelopes_held_back"),
    ("till_unsettled_proofs", false, "Proofs of provers outside that are taken and whose batches L1 has not settled, with the batches whose fees wait to be shared", "/till/unsettled_proofs"),
    ("till_log_frames", false, "Frames in the log of what provers outside have made", "/till/log_frames"),
    ("till_owed_lamports", false, "Lamports earned by provers outside and not paid yet", "/till/owed_lamports"),
    ("requests_waiting", false, "Requests that wait for the next batch", "/waiting"),
    ("promised_lamports", false, "Lamports promised and not settled", "/promised_lamports"),
    ("headroom_lamports", false, "Lamports the bond still covers promises of", "/headroom_lamports"),
    ("load_bps", false, "Share of the bond that is at risk, in basis points", "/load_bps"),
    ("headers_signed", false, "Headers this member has signed", "/headers_signed"),
    ("faults_open", false, "Double signatures the watchtower holds for which L1 has not taken the stake yet", "/faults_open"),
    ("equivocation_seen", false, "1 when the watchtower holds two promises of one number", "/equivocation"),
];

/// A status as Prometheus reads it. What a role does not have is left out.
pub fn metrics(role: RoleKind, unready: &[String], status: &Value) -> String {
    let labels = format!("{{role=\"{}\"}}", role.as_str());
    let mut out = String::new();
    let mut put = |name: &str, grows: bool, help: &str, n: &str| {
        let kind = if grows { "counter" } else { "gauge" };
        writeln!(out, "# HELP solana_squared_{name} {help}\n# TYPE solana_squared_{name} {kind}\nsolana_squared_{name}{labels} {n}").expect("a string takes text");
    };
    put("ready", false, "1 when the node can do its work", if unready.is_empty() { "1" } else { "0" });
    for (name, grows, help, at) in METRICS {
        let n = match status.pointer(at) {
            Some(Value::Number(n)) => n.to_string(),
            Some(Value::Bool(b)) => u8::from(*b).to_string(),
            // 64-bit amounts are decimal strings in the status.
            Some(Value::String(s)) if !s.is_empty() && s.bytes().all(|c| c.is_ascii_digit()) => s.clone(),
            _ => continue,
        };
        put(name, *grows, help, &n);
    }
    let counts = status.pointer("/alarms/counts").and_then(Value::as_object).filter(|c| !c.is_empty());
    if let Some(counts) = counts {
        out.push_str("# HELP solana_squared_alarms_total Alarms the node raised, by kind; the last are in its status\n# TYPE solana_squared_alarms_total counter\n");
        for (kind, n) in counts {
            writeln!(out, "solana_squared_alarms_total{{role=\"{}\",kind=\"{kind}\"}} {n}", role.as_str()).expect("a string takes text");
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_node_is_ready_when_it_can_do_its_work() {
        let watch = |patience| L1Watch { begun: Instant::now(), patience, seen: Mutex::default(), look: Arc::default() };
        let (l1, strict) = (watch(Duration::from_secs(60)), watch(Duration::ZERO));
        let status = |frozen: bool, shows: bool, solvent: bool| {
            json!({ "vault": { "seq": 4, "frozen": frozen, "solvent": solvent, "held_lamports": "1", "owed_lamports": "2" }, "shows_settled": shows, "certified_seq": 3 })
        };
        let good = status(false, true, true);
        l1.silent("connection refused");
        assert!(unready(RoleKind::Prover, &l1, &good)[0].contains("connection refused"));
        strict.answered();
        std::thread::sleep(Duration::from_millis(2));
        assert_eq!(unready(RoleKind::Prover, &strict, &good).len(), 1, "it was heard, and no more");
        l1.answered();
        l1.begins("SettleTrustlessProof");
        assert!(unready(RoleKind::Sequencer, &l1, &good).is_empty());
        assert_eq!(unready(RoleKind::Sequencer, &l1, &status(true, true, true)).len(), 1);
        let mut full = good.clone();
        full["disk_error"] = json!("No space left on device");
        assert!(matches!(&unready(RoleKind::Committee, &l1, &full)[..], [e] if e.contains("its disk") && e.contains("No space")));
        assert!(unready(RoleKind::LightClient, &l1, &status(true, true, true)).is_empty(), "a light client serves those who leave");
        assert!(unready(RoleKind::LightClient, &l1, &status(true, false, true))[0].contains("batch 3"));
        assert!(unready(RoleKind::Watchtower, &l1, &status(false, true, false))[0].contains("owes"));
        for role in [RoleKind::Committee, RoleKind::Sequencer] {
            let readiness = |certified: Value| {
                let mut s = good.clone();
                s["certified_seq"] = certified;
                unready(role, &l1, &s)
            };
            assert!(readiness(Value::Null)[0].starts_with(LACKS));
            assert!(readiness(json!(2))[0].contains("the batches from 3 on"));
            assert!(readiness(json!(3)).is_empty() && readiness(json!(9)).is_empty());
        }
        let mut late = status(true, true, true);
        late["notes_whole"] = json!(false);
        assert!(unready(RoleKind::LightClient, &l1, &late)[0].contains("notes"));
        let standing = |for_ms: u64, stuck: bool| {
            let mut s = good.clone();
            s["standing"] = json!({ "seq": 75, "for_ms": for_ms, "stuck": stuck, "why": "7 proofs of it were refused, the last one because: a signature" });
            unready(RoleKind::Sequencer, &l1, &s)
        };
        assert!(standing(STANDS_MS, false).is_empty(), "it is on its way");
        assert!(standing(STANDS_MS + 1, false)[0].contains("batch 75 has not settled for 180 s: 7 proofs"));
        assert_eq!(standing(0, true).len(), 1, "one that nobody can prove waits for nothing");
        let held = |for_ms: u64, entry: Value| {
            let mut s = good.clone();
            s["unprovable"] = json!({ "count": 1, "held_back": { "seq": 9, "entry": entry, "for_ms": for_ms, "why": "a claim" } });
            unready(RoleKind::Sequencer, &l1, &s)
        };
        assert!(held(STANDS_MS, json!(5)).is_empty() && held(STANDS_MS + 1, json!(5))[0].contains("entry 5"));
        assert!(held(0, Value::Null)[0].contains("no batch can be made at 9: a claim"));
        assert!(l1.wants_payer());
        l1.payer_has(LEAST_PAYER);
        assert!(!l1.wants_payer() && unready(RoleKind::Sequencer, &l1, &good).is_empty());
        l1.payer_has(LEAST_PAYER - 1);
        assert!(unready(RoleKind::Sequencer, &l1, &good)[0].contains("19999999 lamports") && unready(RoleKind::Prover, &l1, &good).is_empty());
        assert!(metrics(RoleKind::Sequencer, &[], &json!({ "l1": l1.to_json() })).contains("payer_lamports{role=\"sequencer\"} 19999999"));
        l1.settler_has(300, 0, 240, 240);
        assert_eq!(l1.to_json()["payer_hours_left"], 6);
        l1.settler_has(100, 200, 240, 240);
        assert_eq!(l1.to_json()["payer_hours_left"], 6);
        l1.settler_has(0, 500, 240, 240);
        assert_eq!(l1.to_json()["payer_hours_left"], 0);
        // A settlement that lacks lamports is said at once and by any role, until the purse is given more or one settles.
        let refused = Err::<u64, _>(format!("Custom(1); {}: K has 5", crate::l1::SHORT));
        for role in [RoleKind::Sequencer, RoleKind::Prover] {
            l1.payer_has(LEAST_PAYER);
            l1.begins("SettleTrustlessProof");
            assert_eq!(l1.ends(&refused).unwrap(), format!("{}: K has 5", crate::l1::SHORT));
            l1.payer_has(LEAST_PAYER + 5);
            l1.payer_has(LEAST_PAYER + 4);
            assert!(unready(role, &l1, &good)[0].contains("K has 5") && l1.to_json()["short_of_lamports"].is_string());
            l1.payer_has(LEAST_PAYER + 6);
            assert!(unready(role, &l1, &good).is_empty(), "it was given more");
        }
        l1.ends(&refused);
        l1.begins("SettleTrustlessProof");
        assert!(l1.ends(&Ok::<_, String>(1)).is_none() && l1.to_json()["short_of_lamports"].is_null());
        l1.payer_has(u64::MAX);
        l1.begins("SettleTrustlessProof");
        assert!(l1.ends(&Err::<u64, _>("no".to_string())).is_none());
        assert!(standing(STANDS_MS + 1, false)[0].contains("L1 last refused SettleTrustlessProof: no"));
        assert_eq!((&l1.to_json()["actions_refused"], &l1.to_json()["last_refusal"]), (&json!(4), &json!("SettleTrustlessProof: no")));
    }

    #[test]
    fn an_alarm_is_counted_kept_and_said_once() {
        let a = Alarms::default();
        assert!(a.raise("hand_over", "no disk") && !a.raise("hand_over", "no disk") && a.raise("equivocation", "two promises") && a.raise("hand_over", "no key"));
        let v = json!({ "alarms": a.to_json() });
        assert_eq!((&v["alarms"]["counts"]["hand_over"], v["alarms"]["last"].as_array().unwrap().len()), (&json!(3), 3));
        assert_eq!(v["alarms"]["last"][0]["detail"], "no key");
        let m = metrics(RoleKind::Committee, &[], &v);
        assert!(m.contains("\nsolana_squared_alarms_total{role=\"committee\",kind=\"hand_over\"} 3\n"), "{m}");
        (0..100).for_each(|i| { a.raise("producer", &i.to_string()); });
        assert_eq!(a.to_json()["last"].as_array().unwrap().len(), LAST_ALARMS);
        assert!(!metrics(RoleKind::Committee, &[], &json!({ "alarms": Alarms::default().to_json() })).contains("alarms"));
    }

    #[test]
    fn metrics_say_what_the_status_says() {
        let s = json!({ "vault": { "seq": 7, "frozen": false }, "promised_lamports": "18446744073709551615", "certified_seq": null, "l1": { "actions_taken": 3 } });
        let m = metrics(RoleKind::Sequencer, &[], &s);
        for line in ["solana_squared_ready{role=\"sequencer\"} 1", "solana_squared_vault_seq{role=\"sequencer\"} 7", "solana_squared_vault_frozen{role=\"sequencer\"} 0",
            "solana_squared_promised_lamports{role=\"sequencer\"} 18446744073709551615", "# TYPE solana_squared_l1_actions_taken_total counter"] {
            assert!(m.lines().any(|l| l == line), "{line} in\n{m}");
        }
        assert!(!m.contains("certified_seq"));
        // What an operator of a vault beside a verifier is woken by. What is null in the status is no line at all.
        let s = json!({
            "vault": { "deposits_waiting": 2, "force_slots_left": 90, "wind_slots_left": 6_400_000 }, "certified_unsettled": 3, "unsettled": 4, "tickets_left": 512, "faults_open": 1,
            "till": { "unsettled_proofs": 5, "log_frames": 9, "owed_lamports": "70000" }, "flow_reserve": { "lamports": "11", "tokens": "12" }, "alarms": { "counts": { "two_seals": 1 } },
        });
        let m = metrics(RoleKind::Sequencer, &[], &s);
        for line in ["vault_deposits_waiting{role=\"sequencer\"} 2", "vault_force_slots_left{role=\"sequencer\"} 90", "vault_wind_slots_left{role=\"sequencer\"} 6400000", "batches_certified_unsettled{role=\"sequencer\"} 3",
            "batches_unsettled{role=\"sequencer\"} 4", "tickets_left{role=\"sequencer\"} 512", "faults_open{role=\"sequencer\"} 1", "till_unsettled_proofs{role=\"sequencer\"} 5", "till_log_frames{role=\"sequencer\"} 9",
            "till_owed_lamports{role=\"sequencer\"} 70000", "flow_reserve_lamports{role=\"sequencer\"} 11", "flow_reserve_tokens{role=\"sequencer\"} 12", "alarms_total{role=\"sequencer\",kind=\"two_seals\"} 1"] {
            assert!(m.lines().any(|l| l.strip_prefix("solana_squared_") == Some(line)), "{line} in\n{m}");
        }
        let quiet = metrics(RoleKind::Watchtower, &[], &json!({ "vault": { "force_slots_left": null }, "till": null }));
        assert!(!quiet.contains("force_slots") && !quiet.contains("till_"));
        let names: std::collections::BTreeSet<_> = METRICS.iter().map(|m| m.0).collect();
        assert_eq!(names.len(), METRICS.len());
    }
}
