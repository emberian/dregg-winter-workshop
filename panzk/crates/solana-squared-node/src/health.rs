// SPDX-License-Identifier: AGPL-3.0-or-later
//! What an operator asks a node: whether it can do its work (`GET /ready`), and how it stands (`GET /status` as JSON, `GET /metrics` for Prometheus).

use std::fmt::Write as _;
use std::sync::Mutex;
use std::time::{Duration, Instant};

use serde_json::{Value, json};

use crate::config::RoleKind;

#[derive(Default)]
struct Seen {
    answered: Option<Instant>,
    error: Option<String>,
    doing: Option<(String, Instant)>,
    taken: u64,
    refused: u64,
    last_refusal: Option<String>,
}

/// A batch settles in seconds, and one that waits longer than this in milliseconds, with none before it settled meanwhile, stands.
const STANDS_MS: u64 = 180_000;

/// What the L1 thread of a node is at.
pub struct L1Watch {
    begun: Instant,
    /// Silence for longer than this is a failure.
    patience: Duration,
    seen: Mutex<Seen>,
}

impl L1Watch {
    pub fn new(poll: Duration) -> Self {
        L1Watch { begun: Instant::now(), patience: (20 * poll).max(Duration::from_secs(10)), seen: Mutex::default() }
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

    pub fn begins(&self, action: &str) {
        self.seen().doing = Some((action.into(), Instant::now()));
    }

    pub fn ends<T>(&self, r: &Result<T, String>) {
        let mut s = self.seen();
        let what = s.doing.take().map_or(String::new(), |d| d.0);
        match r {
            Ok(_) => s.taken += 1,
            Err(e) => {
                s.refused += 1;
                s.last_refusal = Some(format!("{what}: {e}"));
            }
        }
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
            "answered_ms_ago": s.answered.map(|t| t.elapsed().as_millis() as u64), "error": s.error, "actions_taken": s.taken, "actions_refused": s.refused,
            "last_refusal": s.last_refusal, "doing": s.doing.as_ref().map(|d| json!({ "action": d.0, "for_ms": d.1.elapsed().as_millis() as u64 })),
        })
    }
}

/// Why a node of `role` with this status cannot do its work; empty when it can.
pub fn unready(role: RoleKind, l1: &L1Watch, status: &Value) -> Vec<String> {
    let mut why: Vec<String> = l1.trouble().into_iter().collect();
    let vault = &status["vault"];
    // In a frozen vault a light client shows accounts, and a watchtower has done its work: the others have none.
    if vault["frozen"] == true && !matches!(role, RoleKind::LightClient | RoleKind::Watchtower) {
        why.push("the vault is frozen: this network has ended".into());
    }
    if role == RoleKind::LightClient && status["shows_settled"] == false {
        why.push(format!("it does not have the state after batch {}, the last that L1 settled", vault["seq"].as_u64().unwrap_or(0).saturating_sub(1)));
    }
    if vault["solvent"] == false {
        why.push(format!("the vault holds {} lamports and owes {}", vault["held_lamports"], vault["owed_lamports"]));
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
    ("vault_seq", false, "Number of the batch L1 settles next", "/vault/seq"),
    ("vault_inbox", false, "First entry of L1's queue that no settled batch took in", "/vault/inbox"),
    ("vault_deposits_waiting", false, "Entries of L1's queue that no settled batch took in", "/vault/deposits_waiting"),
    ("vault_frozen", false, "1 when the vault is frozen for good", "/vault/frozen"),
    ("vault_staked", false, "All that is staked, in the token's smallest unit", "/vault/staked"),
    ("vault_operator_convicted", false, "1 when the operator's stake was taken for a fault", "/vault/convicted"),
    ("vault_queue_slots_left", false, "Slots until no batch settles that leaves the oldest entry of L1's queue behind; absent when none waits", "/vault/queue_slots_left"),
    ("vault_wind_slots_left", false, "Slots until anybody may freeze the vault", "/vault/wind_slots_left"),
    ("vault_bonded", false, "The operator's bond, in the token's smallest unit", "/vault/bonded"),
    ("vault_held_lamports", false, "Lamports in the vault beyond its rent", "/vault/held_lamports"),
    ("vault_owed_lamports", false, "Lamports of the settled ledger and of the entries that wait", "/vault/owed_lamports"),
    ("vault_solvent", false, "1 when the vault holds what it owes", "/vault/solvent"),
    ("certified_seq", false, "Newest certified batch the node has checked", "/certified_seq"),
    ("wal_records", false, "Records in the write-ahead log since it was last cut", "/wal_records"),
    ("wal_bytes", false, "Size of the write-ahead log", "/wal_bytes"),
    ("next_seq", false, "Number of the batch that takes what is sent now", "/next_seq"),
    ("batches_unsettled", false, "Batches sequenced and not settled on L1", "/unsettled"),
    ("batch_standing_milliseconds", false, "How long the first unsettled batch has waited since one settled; absent when there is none", "/standing/for_ms"),
    ("batch_stuck", false, "1 when a locked batch cannot be proved, and nothing goes on", "/standing/stuck"),
    ("requests_waiting", false, "Requests that wait for the next batch", "/waiting"),
    ("promised_lamports", false, "Lamports promised and not settled", "/promised_lamports"),
    ("headroom_lamports", false, "Lamports the bond still covers promises of", "/headroom_lamports"),
    ("load_bps", false, "Share of the bond that is at risk, in basis points", "/load_bps"),
    ("headers_signed", false, "Headers this member has signed", "/headers_signed"),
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
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_node_is_ready_when_it_can_do_its_work() {
        let watch = |patience| L1Watch { begun: Instant::now(), patience, seen: Mutex::default() };
        let (l1, strict) = (watch(Duration::from_secs(60)), watch(Duration::ZERO));
        let status = |frozen: bool, shows: bool, solvent: bool| {
            json!({ "vault": { "seq": 4, "frozen": frozen, "solvent": solvent, "held_lamports": "1", "owed_lamports": "2" }, "shows_settled": shows })
        };
        let good = status(false, true, true);
        l1.silent("connection refused");
        assert!(unready(RoleKind::Prover, &l1, &good)[0].contains("connection refused"));
        strict.answered();
        std::thread::sleep(Duration::from_millis(2));
        assert_eq!(unready(RoleKind::Prover, &strict, &good).len(), 1, "it was heard, and no more");
        l1.answered();
        l1.begins("SettleBatch");
        assert!(unready(RoleKind::Sequencer, &l1, &good).is_empty());
        assert_eq!(unready(RoleKind::Sequencer, &l1, &status(true, true, true)).len(), 1);
        assert!(unready(RoleKind::LightClient, &l1, &status(true, true, true)).is_empty(), "a light client serves those who leave");
        assert!(unready(RoleKind::LightClient, &l1, &status(true, false, true))[0].contains("batch 3"));
        assert!(unready(RoleKind::Watchtower, &l1, &status(false, true, false))[0].contains("owes"));
        let standing = |for_ms: u64, stuck: bool| {
            let mut s = good.clone();
            s["standing"] = json!({ "seq": 75, "for_ms": for_ms, "stuck": stuck, "why": "7 proofs of it were refused, the last one because: a signature" });
            unready(RoleKind::Sequencer, &l1, &s)
        };
        assert!(standing(STANDS_MS, false).is_empty(), "it is on its way");
        assert!(standing(STANDS_MS + 1, false)[0].contains("batch 75 has not settled for 180 s: 7 proofs"));
        assert_eq!(standing(0, true).len(), 1, "one that nobody can prove waits for nothing");
        l1.ends(&Err::<u64, _>("no".to_string()));
        assert!(standing(STANDS_MS + 1, false)[0].contains("L1 last refused SettleBatch: no"));
        assert_eq!((&l1.to_json()["actions_refused"], &l1.to_json()["last_refusal"]), (&json!(1), &json!("SettleBatch: no")));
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
        let names: std::collections::BTreeSet<_> = METRICS.iter().map(|m| m.0).collect();
        assert_eq!(names.len(), METRICS.len());
    }
}
