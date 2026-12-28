// SPDX-License-Identifier: AGPL-3.0-or-later
//! What is true of a network for as long as it runs, held against what its nodes and Solana show ([`Watch`]), and who looks ([`Watcher`]; `solana-squared watch`).
//!
//! * **One history.** Whatever anybody shows of a batch is the same, whoever shows it and whenever: a header, a state, the digest in a receipt, what L1 settled.
//! * **It goes on.** While something is owed, and enough of the network is up to do it, L1 settles a batch or takes an entry in within the vault's lease.
//! * **Every promise is kept, everywhere.** An entry of L1's queue is taken in within the vault's window. A batch that somebody has a receipt for is settled within a lease for each batch
//!   that L1 had yet to settle up to it. What L1 settled is, a lease later, at every node that says it is ready and shows the ledger.
//! * **Nobody honest pays.** The vault holds what it owes; no stake is taken, no token burnt and nothing frozen that was not said before.
//! * **A node that says it is ready is.** It answers within the time that a busy one may take, and does not lack what L1 had settled when it can last have heard from L1.
//! * **One that is not ready gets there.** Over any lease in which it is up and enough of the network is, it comes nearer to what L1 has settled, or it says what is the matter beside that it is behind.
//!
//! The bounds are the vault's and the nodes' own. Solana's slots are the clock of what is owed there. The watcher asks over HTTP, WebSocket and Solana's RPC and is part of nothing. It is told
//! what is done to the network on purpose ([`Word`]): of a node that does not answer it never supposes that it is meant to be down.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fmt;
use std::path::PathBuf;
use std::str::FromStr;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, MutexGuard};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use dsig_solana_wire::finality::quorum;
use dsig_solana_wire::keccak::HostKeccak256;
use futures_util::StreamExt as _;
use serde_json::{Value, json};

use crate::config::{L1ExecutionKind, NetworkManifest, RoleKind, decode_hex_exact};
use crate::health::LACKS;
use crate::l1::{L1Adapter as _, L1VaultSnapshot, SolanaRpcL1Client};
use crate::ops::LOOK;
use crate::wire::{WsEvent, read_header};

#[path = "watch_tell.rs"]
mod tell;

use tell::Teller;
pub(crate) use tell::told_by;

// --- What is watched ---

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Part {
    /// By its place in the list of producers. The sequencer is the first.
    Maker(usize),
    Member,
    Prover,
    /// It shows the ledger, or looks on: nothing waits for it.
    Other,
}

fn part(name: &str) -> Result<Part, String> {
    let (of, n) = name.rsplit_once('-').and_then(|(of, n)| Some((of, n.parse::<usize>().ok()?))).unwrap_or((name, 0));
    Ok(match of {
        "sequencer" => Part::Maker(0),
        "producer" => Part::Maker(n),
        "committee" => Part::Member,
        "prover" => Part::Prover,
        "light-client" | "watchtower" | "follower" => Part::Other,
        _ => return Err(format!("{name:?} is no node's name: sequencer, producer-<i>, committee-<i>, prover-<i>, light-client, watchtower-<i> or follower-<i>")),
    })
}

/// The network as it was made.
#[derive(Clone, Debug)]
pub struct Plan {
    /// Every node and its address.
    pub nodes: Vec<(String, String)>,
    /// How many members have to be up for a batch.
    quorum: usize,
    members: usize,
    /// Of the producers, who then have to be up with a quorum of it; empty where the sequencer makes every batch.
    stakes: Vec<u64>,
    execution: L1ExecutionKind,
    /// Watch only the nodes explicitly named on the command line (e.g. a standalone follower on another machine).
    only_nodes: bool,
    /// Whether the network has a shielded pool whose notes' history a follower must keep.
    has_pool: bool,
}

impl Plan {
    /// The nodes that the manifest names, and `more` that it does not.
    pub fn of(m: &NetworkManifest, more: &[(String, String)]) -> Result<Plan, String> {
        Self::of_for(m, more, false)
    }

    /// Like [`Self::of`], optionally restricting the watched list to `more` alone (`only_nodes`).
    pub fn of_for(m: &NetworkManifest, more: &[(String, String)], only_nodes: bool) -> Result<Plan, String> {
        let base = |u: &str| u.trim_end_matches('/').to_string();
        let producers = m.producers.as_ref().map_or(&[][..], |p| &p.list);
        let mut nodes: Vec<(String, String)> = if only_nodes {
            if more.is_empty() {
                return Err("--only-nodes requires at least one --node <name>=<url>".into());
            }
            vec![]
        } else {
            let all = std::iter::once(("sequencer".to_string(), base(&m.sequencer_url)))
                .chain(producers.iter().enumerate().skip(1).map(|(i, p)| (format!("producer-{i}"), base(&p.endpoint))))
                .chain(m.members.iter().map(|e| (format!("committee-{}", e.index), base(&e.endpoint))))
                .chain(std::iter::once(("light-client".to_string(), base(&m.light_client_url))))
                .chain(m.watchtower_urls.iter().enumerate().map(|(i, u)| (if i == 0 { "watchtower".into() } else { format!("watchtower-{i}") }, base(u))));
            // A manifest that strangers are shown has one address for everything, and that is the light client's.
            let front = m.sequencer_url == m.light_client_url;
            all.filter(|(n, u)| !u.is_empty() && !(front && n == "sequencer")).collect()
        };
        for (name, url) in more {
            part(name)?;
            nodes.retain(|n| n.0 != *name);
            nodes.push((name.clone(), base(url)));
        }
        Ok(Plan {
            nodes, quorum: m.handoff()?.quorum as usize, members: m.members.len(), stakes: producers.iter().map(|p| p.stake).collect(), execution: m.execution.clone(),
            only_nodes, has_pool: m.genesis_pool.is_some(),
        })
    }

    /// Whether, with `down` away, the network makes batches; and whether what it certified gets to L1.
    fn works(&self, down: &BTreeSet<String>) -> (bool, bool) {
        if self.only_nodes && self.nodes.iter().all(|(n, _)| part(n) == Ok(Part::Other)) {
            return (false, false);
        }
        let away = |of: fn(&Part) -> bool| down.iter().filter_map(|n| part(n).ok()).filter(of).count();
        let makers: BTreeSet<usize> = down.iter().filter_map(|n| if let Ok(Part::Maker(i)) = part(n) { Some(i) } else { None }).collect();
        let provers = self.nodes.iter().filter(|n| part(&n.0) == Ok(Part::Prover)).count();
        // Where it knows of none, somebody else proves.
        let proved = provers == 0 || away(|p| *p == Part::Prover) < provers;
        let made = match self.stakes.iter().sum::<u64>() {
            0 => !makers.contains(&0),
            all => quorum(self.stakes.iter().enumerate().filter(|(i, _)| !makers.contains(i)).map(|s| s.1).sum(), all),
        };
        let members = self.members == 0 || self.members.saturating_sub(away(|p| *p == Part::Member)) >= self.quorum;
        // A certified batch can still settle when a prover is available.
        (made && members && proved, proved)
    }
}

/// What whoever does something to a network says of it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Word {
    /// The node is down, or cut off, from now on. Said before it is done.
    Down(String),
    /// It is back, and answers.
    Up(String),
    /// A stake is taken for a fault.
    Conviction,
    /// The operator takes some of its stake out.
    Unstake,
    /// Somebody freezes the vault although enough of the network is up.
    Freeze,
    /// The network is over: it owes no progress any more.
    Ended,
}

impl FromStr for Word {
    type Err = String;

    fn from_str(s: &str) -> Result<Self, String> {
        let node = |n: &str| part(n).map(|_| n.to_string());
        match s.split_whitespace().collect::<Vec<_>>()[..] {
            ["down", n] => node(n).map(Word::Down),
            ["up", n] => node(n).map(Word::Up),
            ["expect", "conviction"] => Ok(Word::Conviction),
            ["expect", "unstake"] => Ok(Word::Unstake),
            ["expect", "freeze"] => Ok(Word::Freeze),
            ["ended"] => Ok(Word::Ended),
            _ => Err(format!("{s:?}: say `down <node>`, `up <node>`, `expect conviction|unstake|freeze`, `ended` or `stop`")),
        }
    }
}

/// Of the vault, what is held against anything.
#[derive(Clone, Debug)]
pub struct Vault {
    pub slot: u64,
    pub seq: u64,
    pub state: Vec<u8>,
    /// The digests of the last batches, up to that of `seq - 1`.
    pub settled: Vec<[u8; 32]>,
    pub last_settled_slot: u64,
    pub inbox: u64,
    /// The entries that wait: the number of each, and the slot that its waiting is counted from.
    pub waiting: Vec<(u64, u64)>,
    pub window: u64,
    pub lease: u64,
    pub bonded: u64,
    pub convicted: bool,
    pub supply: u64,
    pub frozen: bool,
    /// The last slot in which nobody may freeze it, if it settles nothing more; none where nobody ever may.
    pub freezes_after: Option<u64>,
}

impl From<&L1VaultSnapshot> for Vault {
    fn from(l: &L1VaultSnapshot) -> Self {
        Vault {
            slot: l.slot,
            seq: l.seq,
            state: l.state.clone(),
            settled: l.settled.clone(),
            last_settled_slot: l.last_settled_slot,
            inbox: l.inbox,
            waiting: l.pending_deposits.iter().map(|d| (d.index, d.since)).collect(),
            window: l.window,
            lease: l.lease_slots,
            bonded: l.bonded,
            convicted: l.convicted,
            supply: l.dregg_supply,
            frozen: l.frozen,
            freezes_after: l.freezes_after(),
        }
    }
}

/// What came of asking a node how it is.
#[derive(Clone, Debug)]
pub enum Answer {
    /// `ready`: what `GET /ready` said; `None` where that is not to be asked, as at a front. `why`: why it is not, as it says. `status`: `null` where it was too busy to say.
    Says { ready: Option<bool>, why: String, status: Value },
    Silence(String),
}

/// A statement that does not hold, and what was seen.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Broken {
    pub what: Statement,
    pub said: String,
    pub at_ms: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Statement {
    OneHistory,
    GoesOn,
    Promises,
    NobodyPays,
    Ready,
    GetsThere,
}

impl fmt::Display for Statement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Statement::OneHistory => "one history",
            Statement::GoesOn => "it goes on",
            Statement::Promises => "every promise is kept",
            Statement::NobodyPays => "nobody honest pays",
            Statement::Ready => "a node that says it is ready is",
            Statement::GetsThere => "a node that is not ready gets there",
        })
    }
}

/// What a person is told of, each with its own time since it was told last.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Broken(Statement),
    /// A node says itself that it cannot do its work. That breaks no statement, and somebody has to do something.
    NotReady,
    /// A follower lags behind what Solana settled longer than allowed.
    Behind,
    /// Solana's vault is frozen and the follower does not hold its frozen state (or notes history).
    FrozenState,
    /// The watch does not hear from Solana, and so sees nothing late.
    Solana,
    Purse,
    PurseUrgent,
    /// A disk that nodes write to will be full in days, or is nearly.
    DiskShort,
    DiskFull,
    /// No batch for a whole lease, though nothing is owed: whoever makes one on a quiet network has failed, and in the end the vault can be frozen.
    Idle,
    Whole,
    Ended,
}

impl fmt::Display for Kind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Kind::Broken(s) => s.fmt(f),
            Kind::NotReady => f.write_str("a node is not ready"),
            Kind::Behind => f.write_str("a follower is behind Solana"),
            Kind::FrozenState => f.write_str("a follower does not have Solana's frozen state"),
            Kind::Solana => f.write_str("Solana is silent"),
            Kind::Purse => f.write_str("a settler needs funds"),
            Kind::PurseUrgent => f.write_str("a settler needs funds urgently"),
            Kind::DiskShort => f.write_str("a disk gets short"),
            Kind::DiskFull => f.write_str("a disk is nearly full"),
            Kind::Idle => f.write_str("nobody makes a batch"),
            Kind::Whole => f.write_str("whole again"),
            Kind::Ended => f.write_str("the watch ended"),
        }
    }
}

/// What has to be seen before something that was wrong is right again.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Until {
    /// Nothing mends it: two histories, or a stake that is gone.
    Never,
    /// L1 settled this batch.
    Settled(u64),
    /// This entry of L1's queue does not wait any more.
    Taken(u64),
    /// L1 has another next batch or entry than these.
    Moved((u64, u64)),
    Answers(String),
    Ready(String),
    /// The follower has caught up to Solana's settled batch (and notes, if any).
    CaughtUp(String),
    /// The follower holds Solana's exact frozen state (seq, state root, and notes if any).
    FrozenState(String),
    /// The node has seen L1 settle the batches before this one.
    Hears(String, u64),
    /// The node shows the batches before this one.
    Shows(String, u64),
    Solvent(String),
    Funded(String),
    /// L1's slot goes on.
    Solana,
    /// The disk of this name has room again.
    Room(String),
}

impl Until {
    fn node(&self) -> Option<&str> {
        match self {
            Until::Answers(n) | Until::Ready(n) | Until::CaughtUp(n) | Until::FrozenState(n) | Until::Hears(n, _) | Until::Shows(n, _) | Until::Solvent(n) | Until::Funded(n) => Some(n),
            _ => None,
        }
    }

    /// For whoever has not read what this watches, and is tired.
    fn plain(&self, kind: Kind) -> String {
        match self {
            Until::Never if kind == Kind::Broken(Statement::OneHistory) => "Two answers about the same batch differ. Keep every log, and restart nothing yet.".into(),
            Until::Never if kind == Kind::Broken(Statement::NobodyPays) => "A stake was taken, tokens were burnt or the vault was frozen, and nobody had said that it would be.".into(),
            Until::Never => "The watch itself is broken in part.".into(),
            Until::Settled(n) => format!("Batch {n} is late: somebody has a receipt for it, and Solana has not settled it."),
            Until::Taken(n) => format!("Entry {n} of the vault's queue, a deposit or a way out, waits for too long."),
            Until::Moved(_) if kind == Kind::Idle => "No batch was made for a whole lease of the vault. Nobody came, and the maker, which has one made on a quiet network, did not either. Look at the maker: is it running, and what does its log say? If this goes on, anybody may freeze the vault for good.".into(),
            Until::Moved(_) => "The network stands: something waits, and Solana settles nothing.".into(),
            Until::Answers(n) => format!("{n} does not answer."),
            Until::Ready(n) if kind == Kind::NotReady => format!("{n} says that it cannot do its work."),
            Until::Ready(n) => format!("{n} is behind Solana and does not catch up."),
            Until::CaughtUp(n) => format!("{n} is behind Solana."),
            Until::FrozenState(n) => format!("Solana's vault is frozen, and {n} does not have its frozen state."),
            Until::Hears(n, _) => format!("{n} says that it is ready, and has not heard what Solana settled."),
            Until::Shows(n, _) => format!("{n} says that it is ready, and lacks batches that Solana settled."),
            Until::Funded(n) => format!("Top up the settlement payer of {n}."),
            Until::Solvent(_) => "The vault holds less than it owes.".into(),
            Until::Room(d) if kind == Kind::DiskFull => format!("The disk of {d} is nearly full. A node that cannot write stops, and with it the network."),
            Until::Room(d) => format!("The disk of {d} will be full in a few days."),
            Until::Solana => "Solana does not answer the watch, which sees nothing that is late meanwhile.".into(),
        }
    }
}

/// Something that is wrong, or was.
#[derive(Clone, Debug)]
struct Trouble {
    id: u64,
    kind: Kind,
    key: String,
    plain: String,
    said: String,
    since_ms: u64,
    seen_ms: u64,
    /// The batch that L1 was to settle next when it was seen.
    batch: Option<u64>,
    until: Until,
    over_ms: Option<u64>,
}

impl Trouble {
    fn for_good(&self) -> bool {
        self.until == Until::Never
    }
}

impl fmt::Display for Broken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "BROKEN after {:.1} s: {}: {}", self.at_ms as f64 / 1_000.0, self.what, self.said)
    }
}

// --- The core ---

/// Something of a batch, and who showed it first.
#[derive(Clone, Debug)]
struct Shown {
    what: Vec<u8>,
    by: String,
    at_ms: u64,
}

#[derive(Clone, Debug, Default)]
struct Batch {
    digest: Option<Shown>,
    state: Option<Shown>,
    /// The first receipt of it: who gave it, and its slot.
    receipt: Option<Owed>,
    /// That somebody showed it certified.
    certified: Option<Owed>,
}

/// Something that L1 has yet to do.
#[derive(Clone, Debug)]
struct Owed {
    by: String,
    /// The slot it is owed from: that of the first look at L1 after it was seen, so never one before it was there.
    from: Option<u64>,
    /// Batches that L1 had yet to settle up to this one, itself among them.
    leases: u64,
    /// It was late, and that is said.
    late: bool,
}

impl Owed {
    fn new(by: &str) -> Self {
        Owed { by: by.into(), from: None, leases: 1, late: false }
    }
}

#[derive(Clone, Debug, Default)]
struct Node {
    /// It has not answered since a question of then.
    silent: Option<u64>,
    /// Since when it is up, in milliseconds, and the slot of the look at L1 after that.
    up_ms: u64,
    up_slot: Option<u64>,
    answers: u64,
    /// A positive /ready and the role from /status in the same poll.
    ready_as: Option<RoleKind>,
    headers: u64,
    /// The last that it said of the last batch it has.
    certified: Option<u64>,
    /// For how long it said that it was not ready, and since when it does.
    unready_ms: u64,
    unready: Option<u64>,
    /// Since when a follower did not hold Solana's frozen state.
    frozen_mismatch: Option<u64>,
    /// While it says no more than that it is behind: the slots of the looks at L1, and how many batches it lacked then of those that L1 had settled. The first is a lease old, or the first there is.
    lacks: VecDeque<(u64, u64)>,
}

/// Troubles that are remembered until somebody is told.
const TROUBLES: usize = 1 << 10;
/// So long a node may say that it is not ready, and Solana be silent, before a person is told.
const PATIENT_MS: u64 = 300_000;
/// A disk is short when it is full in this many days as it fills now, or has less than so many bytes; and nearly full by the second marks. It has room again a quarter above.
const DISK_SHORT: (u64, u64) = (4, 20 << 30);
const DISK_FULL: (u64, u64) = (1, 5 << 30);
const DAY_MS: u64 = 86_400_000;
/// How fast it fills is not known before nearly a day, for builds and backups beside the nodes take some GB and give them back within hours. What it was is looked at so often.
const DISK_LEAST_MS: u64 = 23 * 3_600_000;
const DISK_EVERY_MS: u64 = 600_000;
/// Hours of fees at which whoever settles is short, where nobody says another number.
const PURSE_HOURS: u64 = 24;
/// And at which that is urgent, or half of what the first number is if that is less.
const URGENT_HOURS: u64 = 6;
/// Batches of which it is remembered what was shown.
const KEPT: usize = 1 << 16;

/// How a network stands to the statements, by all that was seen of it. Without I/O and without a clock: times are the caller's milliseconds.
#[derive(Debug)]
pub struct Watch {
    plan: Plan,
    /// Slots that are held for the lease and for the window where those are longer: whoever watches asks for more than the vault does.
    within: Option<u64>,
    /// Whoever settles is short when it has fees for so many hours or fewer.
    purse_hours: u64,
    /// How long a node may be unready or behind Solana (or Solana silent) before alerting.
    patient_ms: u64,
    down: BTreeSet<String>,
    ended: bool,
    expected: BTreeSet<&'static str>,
    /// The first look at the vault, which what nobody may take is compared with, and the last.
    first: Option<Vault>,
    l1: Option<Vault>,
    /// Of a custody vault: how many settlements it had at the last look, whether a batch is known that left its state, and if none is, the slot since when.
    counted: Option<(u64, bool, u64)>,
    /// When L1 was first seen to have settled how many batches: the time, the slot, and the number.
    looks: VecDeque<(u64, u64, u64)>,
    batches: BTreeMap<u64, Batch>,
    /// Entries of L1's queue that are late, and said to be.
    late: BTreeSet<u64>,
    /// Since which slot batches can be made, and certified ones settled. `None`: they cannot; `Some(None)`: since the next look at L1.
    makes: Option<Option<u64>>,
    settles: Option<Option<u64>>,
    /// The batch before which L1 stood too long, when that was said.
    stood: Option<(u64, u64)>,
    nodes: BTreeMap<String, Node>,
    broken: Vec<Broken>,
    said: BTreeSet<(Statement, String)>,
    /// What is wrong now, and what was since somebody was told that all is well.
    troubles: Vec<Trouble>,
    next_trouble: u64,
    /// What was left of each disk that nodes are on, as they say it, in the last day: the first node that said so, and when there were how many bytes.
    disks: BTreeMap<(u64, u64), (String, VecDeque<(u64, u64)>)>,
    /// The last slot of L1's, and when it was first seen.
    heard: Option<(u64, u64)>,
    receipts: u64,
    entries: BTreeSet<u64>,
    slowest: u64,
}

impl Watch {
    pub fn new(plan: Plan) -> Watch {
        let nodes = plan.nodes.iter().map(|n| (n.0.clone(), Node::default())).collect();
        let mut w = Watch {
            plan, nodes, within: None, purse_hours: PURSE_HOURS, patient_ms: PATIENT_MS, down: BTreeSet::new(), ended: false, expected: BTreeSet::new(), first: None, l1: None, counted: None, looks: VecDeque::new(), batches: BTreeMap::new(), late: BTreeSet::new(),
            makes: None, settles: None, stood: None, broken: vec![], said: BTreeSet::new(), troubles: vec![], next_trouble: 0, disks: BTreeMap::new(), heard: None, receipts: 0, entries: BTreeSet::new(), slowest: 0,
        };
        w.works();
        w
    }

    pub fn broken(&self) -> &[Broken] {
        &self.broken
    }

    /// `key`: what makes it another breach than one that was said. `since`: when it began, and `until`: what ends it.
    fn breaks(&mut self, ms: u64, since: u64, what: Statement, key: String, until: Until, said: String) {
        self.trouble(ms, since, Kind::Broken(what), &key, until, &said);
        if self.said.insert((what, key)) {
            self.broken.push(Broken { what, said, at_ms: ms });
        }
    }

    // --- What is wrong now ---

    fn trouble(&mut self, ms: u64, since: u64, kind: Kind, key: &str, until: Until, said: &str) {
        if self.troubles.iter().any(|t| t.over_ms.is_none() && t.kind == kind && t.key == key) {
            return;
        }
        if self.troubles.len() >= TROUBLES {
            // One that is over is forgotten before one that is not.
            let i = self.troubles.iter().position(|t| t.over_ms.is_some()).unwrap_or(0);
            self.troubles.remove(i);
        }
        let (id, batch) = (self.next_trouble, self.settled());
        self.next_trouble += 1;
        self.troubles.push(Trouble { id, kind, key: key.into(), plain: until.plain(kind), said: said.into(), since_ms: since, seen_ms: ms, batch, until, over_ms: None });
    }

    fn mends(&mut self, ms: u64, by: impl Fn(&Until) -> bool) {
        self.troubles.iter_mut().filter(|t| t.over_ms.is_none() && by(&t.until)).for_each(|t| t.over_ms = Some(ms));
    }

    /// How many batches L1 has settled.
    fn settled(&self) -> Option<u64> {
        self.l1.as_ref().map(|l| l.seq)
    }

    /// Everybody who is to be there answers now, and none says that it is not ready.
    fn well(&self) -> bool {
        self.blind().is_empty() && self.nodes.iter().all(|(name, n)| !self.is_up(name) || (n.silent.is_none() && n.unready.is_none() && n.frozen_mismatch.is_none()))
    }

    fn sampled(&self, name: &str, role: RoleKind, settled: u64) -> bool {
        self.settled().is_some_and(|n| n >= settled) && self.is_up(name)
            && self.nodes.get(name).is_some_and(|n| n.ready_as == Some(role)) && self.well()
    }

    /// It has looked for so long that whatever was late when it began has been said to be.
    fn has_looked(&self) -> bool {
        if self.plan.only_nodes {
            return self.first.is_some() && self.l1.is_some();
        }
        self.first.as_ref().zip(self.l1.as_ref()).is_some_and(|(first, l)| l.slot > first.slot.saturating_add(l.lease.max(l.window)))
    }

    /// L1 gave no answer at `ms`, or none of a later slot than before.
    pub fn no_slot(&mut self, ms: u64, why: &str) {
        let (slot, since) = *self.heard.get_or_insert((0, ms));
        if ms.saturating_sub(since) >= self.patient_ms {
            self.trouble(ms, since, Kind::Solana, "L1", Until::Solana, &format!("the last slot that was heard of is {slot}. {why}"));
        }
    }

    fn works(&mut self) {
        let (makes, settles) = self.plan.works(&self.down);
        let next = |is: bool, was: Option<Option<u64>>| if is { was.or(Some(None)) } else { None };
        (self.makes, self.settles) = (next(makes && !self.ended, self.makes), next(settles && !self.ended, self.settles));
    }

    pub fn is_up(&self, name: &str) -> bool {
        !self.down.contains(name)
    }

    /// Be told what is done to the network.
    pub fn word(&mut self, ms: u64, w: &Word) {
        match w {
            Word::Down(n) => {
                self.down.insert(n.clone());
                self.mends(ms, |u| u.node() == Some(n));
            }
            Word::Up(n) => {
                self.down.remove(n);
                let node = self.nodes.entry(n.clone()).or_default();
                (node.silent, node.up_ms, node.up_slot, node.certified, node.unready) = (None, ms, None, None, None);
                node.ready_as = None;
                node.lacks.clear();
            }
            Word::Conviction => drop(self.expected.insert("conviction")),
            Word::Unstake => drop(self.expected.insert("unstake")),
            Word::Freeze => drop(self.expected.insert("freeze")),
            Word::Ended => {
                self.ended = true;
                self.mends(ms, |u| matches!(u, Until::Settled(_) | Until::Taken(_) | Until::Moved(_)));
            }
        }
        self.works();
    }

    // --- One history ---

    fn shows(&mut self, ms: u64, by: &str, seq: u64, digest: Option<&[u8]>, state: Option<&[u8]>) {
        let of = self.batches.entry(seq).or_default();
        let mut other = vec![];
        for (name, new, kept) in [("digest", digest, &mut of.digest), ("state", state, &mut of.state)] {
            let Some(new) = new else { continue };
            match kept {
                Some(k) if k.what != new => other.push((name, format!(
                    "batch {seq} has the {name} {} at {by} after {:.1} s, and had {} at {} after {:.1} s",
                    hex::encode(new), ms as f64 / 1_000.0, hex::encode(&k.what), k.by, k.at_ms as f64 / 1_000.0
                ))),
                Some(_) => {}
                None => *kept = Some(Shown { what: new.to_vec(), by: by.into(), at_ms: ms }),
            }
        }
        for (name, said) in other {
            self.breaks(ms, ms, Statement::OneHistory, format!("{name} of {seq} at {by}"), Until::Never, said);
        }
        while self.batches.len() > KEPT {
            self.batches.pop_first();
        }
    }

    /// `by` shows a certified batch: the number that it was asked for, that of the header, and the header's digest and state after it.
    pub fn header(&mut self, ms: u64, by: &str, asked: u64, seq: u64, digest: &[u8], state: &[u8]) {
        self.nodes.entry(by.into()).or_default().headers += 1;
        if asked != seq {
            self.breaks(ms, ms, Statement::OneHistory, format!("{asked} at {by}"), Until::Never, format!("{by} shows batch {seq} as batch {asked}"));
        }
        self.shows(ms, by, seq, Some(digest), Some(state));
        self.certified(by, seq);
    }

    /// `by` says that a batch is certified, and the state after it.
    pub fn state(&mut self, ms: u64, by: &str, seq: u64, state: &[u8]) {
        self.shows(ms, by, seq, None, Some(state));
        self.certified(by, seq);
    }

    fn certified(&mut self, by: &str, seq: u64) {
        if self.l1.as_ref().is_none_or(|l| seq >= l.seq) {
            self.batches.entry(seq).or_default().certified.get_or_insert_with(|| Owed::new(by));
        }
    }

    /// `by` gave somebody a receipt for batch `seq`, whose header has `digest`.
    pub fn receipt(&mut self, ms: u64, by: &str, seq: u64, digest: &[u8]) {
        self.receipts += 1;
        self.shows(ms, by, seq, Some(digest), None);
        self.batches.entry(seq).or_default().receipt.get_or_insert_with(|| Owed::new(by));
    }

    // --- L1 ---

    /// Make `v.seq` the number of the batch that L1 goes on with, and say whether it is known. A custody vault counts settlements, and one may be of several batches ([`crate::quorum_seat::joined`]): the
    /// last of them is the one that left the vault's state. Until somebody shows that one, it is at least as many further as there were settlements.
    fn stands(&mut self, v: &mut Vault) -> bool {
        if !self.plan.execution.custody_room() || v.seq == 0 {
            return true;
        }
        let count = v.seq;
        let (had, known, since) = self.counted.unwrap_or((0, true, v.slot));
        let Some(more) = count.checked_sub(had) else { return false };
        let least = self.l1.as_ref().map_or(0, |l| l.seq) + more;
        let same = more == 0 && known && self.l1.as_ref().is_some_and(|l| l.state == v.state);
        let last = self.batches.range(least - 1..).rev().find(|(_, b)| b.state.as_ref().is_some_and(|s| s.what == v.state)).map(|(seq, _)| *seq);
        v.seq = last.map_or(least, |n| n + 1);
        let now = same || last.is_some();
        self.counted = Some((count, now, if known { v.slot } else { since }));
        now
    }

    /// A look at the vault, whose answer came at `ms`.
    pub fn vault(&mut self, ms: u64, mut v: Vault) {
        // The vault's own lease, and not what whoever watches asks for: that a quiet network makes no batch for some minutes is as it should be.
        let idle = v.freezes_after.filter(|_| !v.frozen && !self.ended && v.slot > v.last_settled_slot.saturating_add(v.lease));
        let most = self.within.unwrap_or(u64::MAX);
        (v.lease, v.window) = (v.lease.min(most), v.window.min(most));
        if self.heard.is_none_or(|(slot, _)| v.slot > slot) {
            self.heard = Some((v.slot, ms));
            self.mends(ms, |u| *u == Until::Solana);
        } else {
            self.no_slot(ms, "It answers, and its slot does not go on.");
        }
        // An RPC of many machines answers with an older slot now and then.
        if self.l1.as_ref().is_some_and(|l| v.slot < l.slot) {
            return;
        }
        let known = self.stands(&mut v);
        if let Some(l) = self.l1.as_ref().filter(|l| v.seq < l.seq) {
            let said = format!("L1 has settled {} batches at slot {}, and had settled {} at slot {}", v.seq, v.slot, l.seq, l.slot);
            self.breaks(ms, ms, Statement::OneHistory, format!("L1 back to {}", v.seq), Until::Never, said);
        }
        let begins = v.seq.saturating_sub(v.settled.len() as u64);
        for (seq, d) in (begins..v.seq).zip(&v.settled) {
            self.shows(ms, "L1", seq, Some(d), None);
        }
        if let Some(last) = v.seq.checked_sub(1) {
            if known {
                self.shows(ms, "L1", last, None, Some(&v.state));
            } else if let Some((_, _, since)) = self.counted
                && v.slot > since.saturating_add(v.lease)
                && self.batches.range(last..).any(|(_, b)| b.state.is_some())
            {
                let state = hex::encode(&v.state);
                let said = format!("L1 stands at the state {state} since slot {since}, and no batch that anybody shows left it");
                self.breaks(ms, ms, Statement::OneHistory, format!("the state {state} of L1"), Until::Never, said);
            }
        }
        self.mends(ms, |u| match u {
            Until::Settled(seq) => v.seq > *seq,
            Until::Taken(index) => v.waiting.iter().all(|w| w.0 != *index),
            Until::Moved(at) => (v.seq, v.inbox) != *at,
            _ => false,
        });
        self.pays(ms, &v);
        if v.frozen {
            // Also where too few were up for it to be anybody's breach: it is the end of the vault, and nobody said that it would come.
            // A standalone follower watch checks whether the follower holds the frozen state rather than blaming it for the freeze.
            if self.expected.contains("freeze") || self.ended || self.plan.only_nodes {
                self.mends(ms, |u| matches!(u, Until::Settled(_) | Until::Taken(_) | Until::Moved(_)));
            } else if self.first.as_ref().is_some_and(|f| !f.frozen) {
                let said = format!("the vault is frozen at slot {} before batch {}", v.slot, v.seq);
                self.trouble(ms, ms, Kind::Broken(Statement::NobodyPays), "freeze", Until::Never, &said);
            }
            self.ended = true;
            self.works();
        }
        if self.looks.back().is_none_or(|l| l.2 != v.seq) {
            self.looks.push_back((ms, v.slot, v.seq));
            if self.looks.len() > KEPT {
                self.looks.pop_front();
            }
        }
        for since in [&mut self.makes, &mut self.settles].into_iter().flatten() {
            since.get_or_insert(v.slot);
        }
        for n in self.nodes.values_mut() {
            n.up_slot.get_or_insert(v.slot);
        }
        self.owed(ms, &v);
        if let Some(end) = idle
            && !self.plan.only_nodes
        {
            let said = format!("Solana has settled no batch since slot {}, and it is slot {}. After slot {end} anybody may freeze the vault", v.last_settled_slot, v.slot);
            self.trouble(ms, ms, Kind::Idle, "idle", Until::Moved((v.seq, v.inbox)), &said);
        }
        self.first.get_or_insert_with(|| v.clone());
        self.l1 = Some(v);
    }

    fn pays(&mut self, ms: u64, v: &Vault) {
        let Some(first) = &self.first else { return };
        let mut all = vec![];
        let conviction = self.expected.contains("conviction");
        if v.convicted && !first.convicted && !conviction {
            all.push(("conviction", format!("the operator is convicted at slot {}, and nobody said that it would be", v.slot)));
        }
        if v.bonded < first.bonded && !conviction && !self.expected.contains("unstake") {
            all.push(("bond", format!("the operator has {} at stake at slot {}, and had {}: nobody said that any of it would go", v.bonded, v.slot, first.bonded)));
        }
        if v.supply < first.supply && !conviction {
            all.push(("supply", format!("there are {} of the token at slot {}, and there were {}: somebody's stake was burnt, and nobody said that it would be", v.supply, v.slot, first.supply)));
        }
        // Whom the vault waits for in vain it is wound out without: that is its rule. While enough are up, somebody has to have said it.
        if v.frozen && !first.frozen && self.makes.is_some() && !self.expected.contains("freeze") {
            all.push(("freeze", format!("the vault is frozen at slot {} before batch {}, and enough of the network was up to go on", v.slot, v.seq)));
        }
        for (key, said) in all {
            self.breaks(ms, ms, Statement::NobodyPays, key.into(), Until::Never, said);
        }
    }

    /// What is owed at the slot of `v`, and how late it is.
    fn owed(&mut self, ms: u64, v: &Vault) {
        // What L1 settled is owed no more.
        for (_, b) in self.batches.range_mut(..v.seq) {
            if let Some(from) = b.receipt.take().and_then(|r| r.from) {
                self.slowest = self.slowest.max(v.last_settled_slot.saturating_sub(from));
            }
            b.certified = None;
        }
        self.entries.extend(v.waiting.iter().map(|e| e.0));
        while self.entries.len() > KEPT {
            self.entries.pop_first();
        }
        for (seq, b) in self.batches.range_mut(v.seq..) {
            for o in [&mut b.receipt, &mut b.certified].into_iter().flatten().filter(|o| o.from.is_none()) {
                (o.from, o.leases) = (Some(v.slot), seq - v.seq + 1);
            }
        }
        let mut late = vec![];
        // The first that waits, by who has to be there for it, and since when.
        let mut waits: Vec<(u64, String)> = vec![];
        if let Some(Some(since)) = self.makes {
            for &(index, from) in &v.waiting {
                waits.push((from.max(since), format!("entry {index} of L1's queue")));
                let due = from.saturating_add(v.window).max(since.saturating_add(v.lease));
                if v.slot > due && self.late.insert(index) {
                    late.push((format!("entry {index}"), Until::Taken(index), format!("entry {index} of L1's queue is counted from slot {from} and was to be taken in by slot {due}. At slot {} L1 has taken in those before {}", v.slot, v.inbox)));
                }
            }
            for (seq, b) in self.batches.range_mut(v.seq..) {
                let Some(o) = &mut b.receipt else { continue };
                let from = o.from.unwrap_or(v.slot).max(since);
                waits.push((from, format!("batch {seq}, for which {} gave a receipt", o.by)));
                let due = from.saturating_add(o.leases.saturating_mul(v.lease));
                if v.slot > due && !o.late {
                    o.late = true;
                    late.push((format!("receipt {seq}"), Until::Settled(*seq), format!("{} gave a receipt for batch {seq} by slot {}, and L1 was to settle it by slot {due}. At slot {} L1 has settled those before {}", o.by, o.from.unwrap_or(v.slot), v.slot, v.seq)));
                }
            }
        }
        if let Some(Some(since)) = self.settles {
            for (seq, b) in self.batches.range(v.seq..) {
                if let Some(o) = &b.certified {
                    waits.push((o.from.unwrap_or(v.slot).max(since), format!("batch {seq}, which {} shows certified", o.by)));
                }
            }
        }
        for (key, until, said) in late {
            let said = format!("{said}. {}", self.stand());
            self.breaks(ms, ms, Statement::Promises, key, until, said);
        }
        let at = (v.seq, v.inbox);
        if let Some((from, what)) = waits.into_iter().min().map(|(from, what)| (from.max(v.last_settled_slot), what))
            && v.slot > from.saturating_add(v.lease)
            && self.stood != Some(at)
        {
            self.stood = Some(at);
            let said = format!("{what} waits, and L1 stands before batch {} since slot {from}: at slot {} that is longer than the lease of {} slots. {}", v.seq, v.slot, v.lease, self.stand());
            // The last batch that L1 took came then, or this watch.
            let since = self.looks.back().map_or(ms, |l| l.0);
            self.breaks(ms, since, Statement::GoesOn, format!("{at:?}"), Until::Moved(at), said);
        }
    }

    // --- The nodes ---

    /// What came of asking `name` at `asked` how it is, at `ms`.
    pub fn node(&mut self, asked: u64, ms: u64, name: &str, answer: Answer) {
        let up = self.is_up(name);
        if let Answer::Says { status, .. } = &answer {
            self.disk(ms, name, &status["disk"]);
        }
        let (slot, can) = (self.l1.as_ref().map(|l| (l.slot, l.lease)), self.makes.is_some());
        // What L1 had settled by the look that is `back` milliseconds before the question.
        let had = |back: u64| asked.checked_sub(back).and_then(|t| self.looks.iter().rfind(|l| l.0 <= t)).map(|l| l.2);
        let settled = self.l1.as_ref().map(|l| l.seq);
        let lease_ago = slot.and_then(|(now, lease)| now.checked_sub(lease)).and_then(|then| self.looks.iter().rfind(|l| l.1 <= then)).map(|l| l.2);
        let l1_snapshot = self.l1.clone();
        let patient_ms = self.patient_ms;
        let has_pool = self.plan.has_pool;
        let n = self.nodes.entry(name.into()).or_default();
        // It was asked while it was down, or before it was back.
        if !up || asked < n.up_ms {
            return;
        }
        let mut all: Vec<(u64, Statement, String, Until, String)> = vec![];
        let mut extra: Vec<(u64, Kind, String, Until, String)> = vec![];
        let hours = match &answer {
            Answer::Says { status, .. } => status["l1"]["payer_hours_left"].as_u64().map(|h| (h, status["l1"]["payer_sample_seconds"].as_u64().unwrap_or(0))),
            _ => None,
        };
        // Whether L1 refused it a settlement for want of lamports: that is no estimate.
        let short = match &answer {
            Answer::Says { status, .. } => Some(status["l1"]["short_of_lamports"].as_str().map(str::to_owned)),
            _ => None,
        };
        let mut unready = None;
        // What this answer shows to be right again.
        let mut right: Vec<Until> = vec![];
        let (mut hears, mut has_all) = (0, 0);
        match answer {
            Answer::Silence(why) => {
                let since = *n.silent.get_or_insert(asked);
                if ms.saturating_sub(since) >= LOOK.as_millis() as u64 {
                    all.push((since, Statement::Ready, format!("silence of {name} since {since}"), Until::Answers(name.into()), format!("{name} has not answered for {:.1} s, and nobody said that it would be down: {why}", (ms - since) as f64 / 1_000.0)));
                }
            }
            Answer::Says { ready, why, status } => {
                n.silent = None;
                n.answers += 1;
                n.ready_as = if ready == Some(true) { serde::Deserialize::deserialize(&status["role"]).ok() } else { None };
                right.push(Until::Answers(name.into()));
                if ready == Some(true) {
                    right.push(Until::Ready(name.into()));
                }
                match (ready, n.unready) {
                    (Some(false), None) => n.unready = Some(asked),
                    (Some(true), Some(since)) => (n.unready, n.unready_ms) = (None, n.unready_ms + asked.saturating_sub(since)),
                    _ => {}
                }
                let is_follower = status["role"].as_str() == Some("follower");
                let mut follower_behind_alerted = false;
                if is_follower && let Some(v) = &l1_snapshot {
                    let got_next = status["certified_seq"].as_u64().map_or(0, |c| c + 1);
                    let got_agreed = status["agreed_seq"].as_u64();
                    let notes_needed = status["notes_needed"].as_bool().unwrap_or(has_pool);
                    let got_notes = status["notes_seq"].as_u64();
                    if v.frozen {
                        let want_state = hex::encode(&v.state);
                        let got_frozen = status["vault"]["frozen"].as_bool() == Some(true);
                        let got_state = status["state_hex"].as_str();
                        let state_ok = got_state.is_some_and(|s| s.eq_ignore_ascii_case(&want_state));
                        let notes_ok = !notes_needed || status["notes_ready"].as_bool().unwrap_or(got_notes == Some(v.seq));
                        let matches = got_frozen && got_next == v.seq && got_agreed == Some(v.seq) && state_ok && notes_ok;
                        if matches {
                            n.frozen_mismatch = None;
                            right.push(Until::FrozenState(name.into()));
                            right.push(Until::CaughtUp(name.into()));
                        } else {
                            let since = *n.frozen_mismatch.get_or_insert(asked);
                            let grace = if got_frozen { patient_ms.min(5_000) } else { patient_ms };
                            if asked.saturating_sub(since) >= grace {
                                let said = format!(
                                    "Solana froze before batch {} with state {want_state}, and {name} has frozen={got_frozen}, next={got_next}, agreed={got_agreed:?}, state={}, notes_ready={notes_ok}",
                                    v.seq, got_state.unwrap_or("none")
                                );
                                extra.push((since, Kind::FrozenState, name.into(), Until::FrozenState(name.into()), said));
                                follower_behind_alerted = true;
                            }
                        }
                    } else {
                        n.frozen_mismatch = None;
                        let agreed = got_agreed.unwrap_or(0);
                        let due_opt = had(patient_ms);
                        let within_window = got_next >= v.seq
                            && due_opt.is_none_or(|due| agreed >= due && (!notes_needed || due == 0 || got_notes.is_some_and(|ns| ns >= due)));
                        if within_window {
                            right.push(Until::CaughtUp(name.into()));
                        } else if let Some(due) = due_opt
                            && (got_next < due || agreed < due || (notes_needed && due > 0 && got_notes.is_none_or(|ns| ns < due)))
                        {
                            let since = asked.saturating_sub(patient_ms);
                            let said = format!(
                                "Solana had settled {due} batches {} s ago (now {}), and {name} has {got_next} (agreed {agreed}, notes {got_notes:?})",
                                patient_ms / 1_000, v.seq
                            );
                            extra.push((since, Kind::Behind, name.into(), Until::CaughtUp(name.into()), said));
                            follower_behind_alerted = true;
                        }
                    }
                }
                if ready == Some(false)
                    && !follower_behind_alerted
                    && let Some(since) = n.unready.filter(|since| asked.saturating_sub(*since) >= patient_ms)
                {
                    unready = Some((since, why.clone()));
                }
                let vault = &status["vault"];
                if vault["solvent"] == true {
                    right.push(Until::Solvent(name.into()));
                }
                if vault["solvent"] == false {
                    let said = format!("{name} says at batch {} that the vault holds {} lamports and owes {}", vault["seq"], vault["held_lamports"], vault["owed_lamports"]);
                    all.push((ms, Statement::NobodyPays, "solvent".into(), Until::Solvent(name.into()), said));
                }
                n.certified = status["certified_seq"].as_u64();
                (hears, has_all) = (vault["seq"].as_u64().unwrap_or(0), n.certified.map_or(0, |c| c + 1));
                let shows = matches!(status["role"].as_str(), Some("light-client" | "committee" | "follower" | "sequencer"));
                let behind = ready == Some(false) && why.split("; ").all(|w| w.starts_with(LACKS));
                match (slot, settled) {
                    (Some((now, lease)), Some(settled)) if behind && can && !status.is_null() => {
                        let has = if shows { n.certified.map_or(0, |c| c + 1) } else { vault["seq"].as_u64().unwrap_or(0) };
                        if n.lacks.back().is_none_or(|l| l.0 < now) {
                            n.lacks.push_back((now, settled.saturating_sub(has)));
                        }
                        while n.lacks.get(1).is_some_and(|l| l.0.saturating_add(lease) < now) {
                            n.lacks.pop_front();
                        }
                        if let (Some(&(then, lacked)), Some(&(_, lacks))) = (n.lacks.front(), n.lacks.back())
                            && then.saturating_add(lease) < now
                            && lacks >= lacked
                        {
                            all.push((n.unready.unwrap_or(ms), Statement::GetsThere, format!("{name} since {:?}", n.unready), Until::Ready(name.into()), format!(
                                "{name} is up and not ready, lacked {lacked} batches of those that L1 had settled at slot {then}, and lacks {lacks} at slot {now}, more than a lease of {lease} slots later. It says no more than: {why}"
                            )));
                        }
                    }
                    _ => n.lacks.clear(),
                }
                if ready == Some(true) {
                    // It says itself for how long L1 may be silent before it is not ready.
                    let patience = status["l1"]["patience_ms"].as_u64().unwrap_or(crate::health::LEAST_PATIENCE.as_millis() as u64);
                    if let (Some(has), Some(l1)) = (vault["seq"].as_u64(), had(patience))
                        && has < l1
                    {
                        all.push((ms, Statement::Ready, format!("{name} behind {l1}"), Until::Hears(name.into(), l1), format!("{name} says that it is ready and that L1 has settled the batches before {has}, and those before {l1} were settled {patience} ms ago")));
                    }
                    let long = n.up_slot.zip(slot).is_some_and(|(up, (now, lease))| now > up.saturating_add(lease));
                    if shows && long && can
                        && let Some(l1) = lease_ago
                        && n.certified.map_or(0, |c| c + 1) < l1
                    {
                        let has = n.certified.map_or("no batch".into(), |c| format!("batch {c} as its last"));
                        all.push((ms, Statement::Promises, format!("{name} lacks {l1}"), Until::Shows(name.into(), l1), format!("{name} says that it is ready and has {has}: L1 had settled those before {l1} a lease ago")));
                    }
                }
            }
        }
        self.mends(ms, |u| match u {
            Until::Hears(n, seq) => n == name && hears >= *seq,
            Until::Shows(n, seq) => n == name && has_all >= *seq,
            _ => right.contains(u),
        });
        let needs = match (short, hours) {
            (Some(Some(why)), _) => Some(Some((Kind::PurseUrgent, format!("Solana refused {name} a settlement: {why}.")))),
            (_, Some((h, seconds))) if h <= self.purse_hours => {
                let rate = if seconds == 0 { "the busy-day budget".to_owned() } else { format!("the last {} minutes of spending", seconds / 60) };
                Some(Some((if h <= URGENT_HOURS.min(self.purse_hours / 2) { Kind::PurseUrgent } else { Kind::Purse }, format!("{name} has {h} hours left for settlement fees based on {rate}."))))
            }
            (Some(None), _) => Some(None),
            // It did not say.
            (None, _) => None,
        };
        if let Some(needs) = needs {
            let until = Until::Funded(name.into());
            if let Some((kind, said)) = needs {
                // Retire the other level so the urgent warning has its own notification.
                for t in self.troubles.iter_mut().filter(|t| t.over_ms.is_none() && t.until == until && t.kind != kind) {
                    t.over_ms = Some(ms);
                }
                if let Some(t) = self.troubles.iter_mut().find(|t| t.over_ms.is_none() && t.until == until) {
                    t.said = said;
                } else {
                    self.trouble(ms, ms, kind, name, until, &said);
                }
            } else {
                self.mends(ms, |u| *u == until);
            }
        }
        for (since, kind, key, until, said) in extra {
            self.trouble(ms, since, kind, &key, until, &said);
        }
        if let Some((since, why)) = unready {
            self.trouble(ms, since, Kind::NotReady, name, Until::Ready(name.into()), &format!("it says: {why}"));
        }
        for (since, what, key, until, said) in all {
            self.breaks(ms, since, what, key, until, said);
        }
    }

    /// `name` says that of `total` bytes of its disk `free` are left. Everything on the machine fills it, builds as well as the network, and the watch may be on another one: so it goes by what the nodes say.
    fn disk(&mut self, ms: u64, name: &str, d: &Value) {
        let Some((free, total)) = d["free_bytes"].as_u64().zip(d["total_bytes"].as_u64()) else { return };
        let (first, was) = self.disks.entry((d["device"].as_u64().unwrap_or(0), total)).or_insert_with(|| (name.into(), VecDeque::new()));
        // One node speaks for the others on its disk.
        if first != name {
            return;
        }
        let first = first.clone();
        if was.back().is_none_or(|w| ms.saturating_sub(w.0) >= DISK_EVERY_MS) {
            was.push_back((ms, free));
        }
        while was.get(1).is_some_and(|w| ms.saturating_sub(w.0) >= DAY_MS) {
            was.pop_front();
        }
        let (then, had) = was[0];
        let over = ms.saturating_sub(then);
        let a_day = if over < DISK_LEAST_MS { 0 } else { (u128::from(had.saturating_sub(free)) * u128::from(DAY_MS) / u128::from(over)) as u64 };
        let gb = |n: u64| n as f64 / f64::from(1 << 30);
        let mut room = true;
        for (kind, (days, least)) in [(Kind::DiskFull, DISK_FULL), (Kind::DiskShort, DISK_SHORT)] {
            let mark = least.min(total / 4).max(a_day.saturating_mul(days));
            room &= free > mark.saturating_add(mark / 4);
            if free < mark {
                let fills = if a_day == 0 { "How fast it fills is not known yet".to_string() } else { format!("It loses {:.1} GB a day as things are, and so is full in {:.1} days", gb(a_day), free as f64 / a_day as f64) };
                let said = format!("{:.1} GB of {:.0} GB are left on the disk that {first}'s directory is on. {fills}. Stop what else writes there, and delete nothing in a node's wal directory", gb(free), gb(total));
                self.trouble(ms, ms, kind, &first, Until::Room(first.clone()), &said);
            }
        }
        if room {
            self.mends(ms, |u| matches!(u, Until::Room(d) if *d == first));
        }
    }

    /// How each node stands, for whoever reads that something is late.
    fn stand(&self) -> String {
        let one = |(name, n): (&String, &Node)| match (self.is_up(name), n.silent, n.certified) {
            (false, ..) => format!("{name} is down"),
            (_, Some(_), _) => format!("{name} is silent"),
            (_, _, c) => format!("{name}{}{}", c.map_or(String::new(), |c| format!(" has {c}")), if n.unready.is_some() { ", not ready" } else { "" }),
        };
        self.nodes.iter().map(one).collect::<Vec<_>>().join("; ")
    }

    /// The batches whose header may be asked for again.
    fn known(&self) -> std::ops::Range<u64> {
        self.batches.first_key_value().map_or(0, |b| *b.0)..self.batches.last_key_value().map_or(0, |b| *b.0 + 1)
    }

    /// Whoever looked at nothing saw nothing wrong: what was never seen of what is up.
    fn blind(&self) -> Vec<String> {
        let mut all: Vec<String> = self.l1.is_none().then(|| "L1 never answered".into()).into_iter().collect();
        all.extend(self.nodes.iter().filter(|(name, n)| self.is_up(name) && n.answers == 0).map(|(name, _)| format!("{name} never answered")));
        if self.l1.as_ref().is_some_and(|l| l.seq > 0) && self.nodes.values().all(|n| n.headers == 0) {
            all.push("no node showed a batch".into());
        }
        all
    }

    pub fn report(&self, ms: u64) -> Report {
        let nodes = self.nodes.iter().map(|(name, n)| {
            let unready = n.unready_ms + n.unready.map_or(0, |since| ms.saturating_sub(since));
            (name.clone(), json!({ "answers": n.answers, "headers": n.headers, "last_batch": n.certified, "not_ready_ms": unready, "down": !self.is_up(name) }))
        });
        let l1 = self.l1.as_ref();
        Report {
            broken: self.broken.clone(),
            blind: self.blind(),
            seen: json!({
                "ms": ms, "batches": l1.map(|l| l.seq), "slot": l1.map(|l| l.slot), "receipts": self.receipts, "entries": self.entries.len(),
                "slowest_receipt_slots": self.slowest, "within": self.within, "lease_slots": l1.map(|l| l.lease), "window_slots": l1.map(|l| l.window), "frozen": l1.map(|l| l.frozen),
                "nodes": nodes.collect::<serde_json::Map<_, _>>(),
            }),
        }
    }
}

/// What a watcher saw, from its start to its end.
#[derive(Clone, Debug)]
pub struct Report {
    pub broken: Vec<Broken>,
    /// What it was to look at and never saw.
    pub blind: Vec<String>,
    pub seen: Value,
}

impl Report {
    pub fn result(&self) -> Result<(), String> {
        let all: Vec<String> = self.broken.iter().map(Broken::to_string).chain(self.blind.iter().map(|b| format!("NOT SEEN: {b}"))).collect();
        if all.is_empty() { Ok(()) } else { Err(all.join("\n")) }
    }

    fn to_json(&self) -> Value {
        json!({
            "holds": self.result().is_ok(), "not_seen": self.blind, "seen": self.seen,
            "broken": self.broken.iter().map(|b| json!({ "statement": b.what.to_string(), "said": b.said, "after_ms": b.at_ms })).collect::<Vec<_>>(),
        })
    }
}

// --- Who looks ---

struct Shared {
    begun: Instant,
    watch: Mutex<Watch>,
    stop: AtomicBool,
    every: Duration,
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, Watch> {
        self.watch.lock().unwrap_or_else(|e| e.into_inner())
    }

    fn ms(&self) -> u64 {
        self.begun.elapsed().as_millis() as u64
    }

    fn goes_on(&self) -> bool {
        !self.stop.load(Ordering::Relaxed)
    }

    /// Do `f` every so often, until the end.
    fn each(&self, mut f: impl FnMut()) {
        while self.goes_on() {
            f();
            std::thread::sleep(self.every);
        }
    }
}

/// Threads that ask the nodes and L1, from [`Watcher::start`] to [`Watcher::end`].
pub struct Watcher {
    shared: Arc<Shared>,
    threads: Vec<JoinHandle<()>>,
}

enum Got {
    Ok(Value),
    /// It answered, with this status, and what it says of it.
    No(u16, String),
    Silence(String),
}

/// The largest answer of a node.
const MOST: u64 = 256 << 20;
/// Batches that a node is asked for in one round, at most.
const AT_ONCE: usize = 8;
/// So many batches before a node's last one are asked for when it is first seen: as many as every node keeps.
const BEFORE: u64 = 64;

fn get(agent: &ureq::Agent, url: &str) -> Got {
    use std::io::Read as _;
    match agent.get(url).call() {
        Ok(r) => match serde_json::from_reader::<_, Value>(std::io::BufReader::new(r.into_reader().take(MOST))) {
            Ok(mut v) => Got::Ok(v["ok"].take()),
            Err(e) => Got::Silence(format!("{url}: {e}")),
        },
        Err(ureq::Error::Status(s, r)) => Got::No(s, r.into_json::<Value>().ok().and_then(|v| Some(v["error"].as_str()?.to_owned())).unwrap_or_default()),
        Err(e) => Got::Silence(e.to_string()),
    }
}

/// Number, digest and state of what `GET /light/batch/<n>` answered.
fn header_in(v: &Value) -> Result<(u64, [u8; 32], Vec<u8>), String> {
    let bytes = hex::decode(v["header_hex"].as_str().ok_or("no header_hex")?).map_err(|e| e.to_string())?;
    let h = read_header(&bytes)?;
    Ok((h.seq, h.digest(&HostKeccak256), h.post_state.to_vec()))
}

/// Which batches a node was asked for.
#[derive(Default)]
struct Asked {
    /// The next that it was not asked for yet, and the next that it is asked for again.
    next: Option<u64>,
    again: u64,
}

fn ask_node(s: &Shared, agent: &ureq::Agent, name: &str, url: &str, asked: &mut Asked) {
    if !s.lock().is_up(name) {
        return;
    }
    let at = s.ms();
    let ready = get(agent, &format!("{url}/ready"));
    let (ready, why) = match ready {
        Got::Ok(_) => (Some(true), String::new()),
        Got::No(503, why) => (Some(false), why),
        // A front does not pass it on.
        Got::No(..) => (None, String::new()),
        Got::Silence(why) => return s.lock().node(at, s.ms(), name, Answer::Silence(why)),
    };
    let status = match get(agent, &format!("{url}/status")) {
        Got::Ok(v) => v,
        Got::No(..) => Value::Null,
        Got::Silence(why) => return s.lock().node(at, s.ms(), name, Answer::Silence(why)),
    };
    s.lock().node(at, s.ms(), name, Answer::Says { ready, why, status: status.clone() });
    let (Some(last), Some("light-client" | "committee" | "follower")) = (status["certified_seq"].as_u64(), status["role"].as_str()) else { return };
    let mut wanted: Vec<u64> = vec![];
    let next = asked.next.get_or_insert(last.saturating_sub(BEFORE));
    while *next <= last && wanted.len() < AT_ONCE {
        wanted.push(*next);
        *next += 1;
    }
    // And one that somebody showed before: what was shown once is shown so ever after.
    let known = s.lock().known();
    if !known.is_empty() {
        asked.again = if known.contains(&asked.again) { asked.again } else { known.start };
        wanted.push(asked.again);
        asked.again += 1;
    }
    for seq in wanted {
        // One that it does not keep is none of its own to show.
        let Got::Ok(v) = get(agent, &format!("{url}/light/batch/{seq}")) else { continue };
        let (h, ms, mut w) = (header_in(&v), s.ms(), s.lock());
        match h {
            Ok((of, digest, state)) => w.header(ms, name, seq, of, &digest, &state),
            Err(e) => w.breaks(ms, ms, Statement::OneHistory, format!("{seq} at {name}"), Until::Never, format!("{name} shows something as batch {seq} that is no header: {e}")),
        }
    }
}

/// Read what a node tells as it happens, from now until the connection ends.
async fn listen(s: &Shared, http: &reqwest::Client, name: &str, url: &str) -> Result<(), String> {
    use tokio_tungstenite::WebSocketStream;
    use tokio_tungstenite::tungstenite::handshake::client::generate_key;
    use tokio_tungstenite::tungstenite::protocol::Role;
    let why = |e: reqwest::Error| e.to_string();
    let asks = http.get(format!("{url}/ws")).header("Connection", "Upgrade").header("Upgrade", "websocket").header("Sec-WebSocket-Version", "13").header("Sec-WebSocket-Key", generate_key());
    let r = asks.send().await.map_err(why)?;
    if r.status() != reqwest::StatusCode::SWITCHING_PROTOCOLS {
        return Err(format!("HTTP {}", r.status()));
    }
    let mut ws = WebSocketStream::from_raw_socket(r.upgrade().await.map_err(why)?, Role::Client, None).await;
    while let Some(m) = ws.next().await {
        let m = m.map_err(|e| e.to_string())?;
        let Some(e) = m.to_text().ok().and_then(|t| serde_json::from_str::<WsEvent>(t).ok()) else { continue };
        let (ms, mut w) = (s.ms(), s.lock());
        match e {
            WsEvent::PreconfIssued(r) => match decode_hex_exact::<32>("a receipt's digest", &r.preconf_digest_hex) {
                Ok(d) => w.receipt(ms, name, r.seq, &d),
                Err(e) => w.breaks(ms, ms, Statement::OneHistory, format!("receipt {} at {name}", r.seq), Until::Never, format!("{name} gave a receipt for batch {} that names none: {e}", r.seq)),
            },
            WsEvent::BatchCertified { seq, post_state_hex, .. } => match hex::decode(&post_state_hex) {
                Ok(state) => w.state(ms, name, seq, &state),
                Err(e) => w.breaks(ms, ms, Statement::OneHistory, format!("state {seq} at {name}"), Until::Never, format!("{name} says that batch {seq} is certified, with a state that is none: {e}")),
            },
            WsEvent::BlindBatchLocked { .. } | WsEvent::BatchSettledOnL1 { .. } | WsEvent::WatchtowerAlert { .. } => {}
        }
    }
    Ok(())
}

impl Watcher {
    /// Watch the network of `m`, with the nodes `more` that it does not name.
    /// `within`: slots by which it is to go on and to keep its promises, if that is less than the vault has.
    pub fn start(m: &NetworkManifest, more: &[(String, String)], every: Duration, within: Option<u64>) -> Result<Watcher, String> {
        Self::start_for(m, more, every, within, PURSE_HOURS, false, PATIENT_MS)
    }

    /// `purse_hours`: with fees for so many hours, or fewer, whoever settles is short of them.
    fn start_for(m: &NetworkManifest, more: &[(String, String)], every: Duration, within: Option<u64>, purse_hours: u64, only_nodes: bool, patient_ms: u64) -> Result<Watcher, String> {
        let plan = Plan::of_for(m, more, only_nodes)?;
        let l1 = SolanaRpcL1Client::from_manifest(m, None, None)?;
        let nodes = plan.nodes.clone();
        let watch = Watch { within, purse_hours, patient_ms, ..Watch::new(plan) };
        let shared = Arc::new(Shared { begun: Instant::now(), watch: Mutex::new(watch), stop: AtomicBool::new(false), every });
        let mut w = Watcher { shared: shared.clone(), threads: vec![] };
        w.thread("watch-l1", move |s| {
            s.each(|| match l1.observe_vault() {
                Ok(v) => s.lock().vault(s.ms(), Vault::from(&v)),
                // While it is silent its slots are not seen either, and nothing is late by them.
                Err(e) => {
                    let (ms, mut w) = (s.ms(), s.lock());
                    if w.l1.is_none() {
                        eprintln!("L1: {e}");
                    }
                    w.no_slot(ms, &e);
                }
            });
        })?;
        for (name, url) in nodes.clone() {
            w.thread("watch-node", move |s| {
                let agent = ureq::AgentBuilder::new().timeout(LOOK).build();
                let mut asked = Asked::default();
                s.each(|| ask_node(s, &agent, &name, &url, &mut asked));
            })?;
        }
        let ws_nodes: Vec<_> = nodes.into_iter().filter(|(name, _)| !name.starts_with("follower")).collect();
        if !ws_nodes.is_empty() {
            let http = reqwest::Client::builder().http1_only().connect_timeout(LOOK).build().map_err(|e| format!("the HTTP client: {e}"))?;
            let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().map_err(|e| format!("tokio: {e}"))?;
            w.thread("watch-events", move |s| {
                runtime.block_on(async {
                    let ends = async {
                        while s.goes_on() {
                            tokio::time::sleep(Duration::from_millis(50)).await;
                        }
                    };
                    let http = &http;
                    let all = futures_util::future::join_all(ws_nodes.iter().map(|(name, url)| async move {
                        loop {
                            if s.lock().is_up(name) {
                                // What it does not tell so is asked for beside this, but for the receipts.
                                let _ = listen(s, http, name, url).await;
                            }
                            tokio::time::sleep(s.every).await;
                        }
                    }));
                    tokio::select! {
                        () = ends => {}
                        _ = all => {}
                    }
                });
            })?;
        }
        Ok(w)
    }

    fn thread(&mut self, name: &str, f: impl FnOnce(&Shared) + Send + 'static) -> Result<(), String> {
        let s = self.shared.clone();
        self.threads.push(std::thread::Builder::new().name(name.into()).spawn(move || f(&s)).map_err(|e| format!("{name}: {e}"))?);
        Ok(())
    }

    /// Say what is done to the network: a node is down before it is stopped, and up after it answers.
    pub fn say(&self, w: &Word) {
        let ms = self.shared.ms();
        self.shared.lock().word(ms, w);
    }

    /// Whether a thread of this broke off, so that something is not looked at any more.
    fn lame(&self) -> bool {
        self.shared.goes_on() && self.threads.iter().any(JoinHandle::is_finished)
    }

    pub fn broken(&self) -> Vec<Broken> {
        self.shared.lock().broken().to_vec()
    }

    /// Has the watcher seen the settlement, heard from all live nodes and
    /// received a ready answer from this role? The final report still checks the whole run.
    pub fn sampled(&self, name: &str, role: RoleKind, settled: u64) -> bool {
        self.shared.lock().sampled(name, role, settled)
    }

    /// Look no more. A question that is under way is waited for.
    pub fn end(mut self) -> Report {
        self.halt();
        self.shared.lock().report(self.shared.ms())
    }

    fn halt(&mut self) {
        self.shared.stop.store(true, Ordering::Relaxed);
        for t in self.threads.drain(..) {
            if t.join().is_err() {
                let ms = self.shared.ms();
                self.shared.lock().breaks(ms, ms, Statement::Ready, "watcher".into(), Until::Never, "a thread of the watcher itself broke off: what it was to look at was not looked at".into());
            }
        }
    }
}

impl Drop for Watcher {
    fn drop(&mut self) {
        self.halt();
    }
}

// --- The command ---

fn named(s: &str) -> Result<(String, String), String> {
    let (name, url) = s.split_once('=').ok_or("write <name>=<url>")?;
    part(name)?;
    Ok((name.into(), url.into()))
}

#[derive(Debug, clap::Args)]
pub struct Options {
    /// The network's manifest, or the address of its front (`https://<host>/node`). Of a network seen by its front alone, only that and Solana are watched.
    #[arg(long)]
    pub manifest: PathBuf,
    /// Expected SHA-256 digest (64 hex chars) of the local `--manifest` file. Refuses URLs and checks the digest on every start.
    #[arg(long)]
    pub manifest_sha256: Option<String>,
    /// A node that the manifest does not name, a prover or a follower, or another address of one that it does: `prover-0=http://10.0.0.4:18920`. It may be given many times.
    #[arg(long = "node", value_parser = named)]
    pub nodes: Vec<(String, String)>,
    /// Watch only the nodes given with `--node`, and not those listed in the manifest (for watching a follower on another machine independently).
    #[arg(long)]
    pub only_nodes: bool,
    /// Seconds a node may be unready or behind Solana (or Solana silent) before alerting via `--tell` (default: 300).
    #[arg(long)]
    pub behind_s: Option<u64>,
    /// A file with what is done to the network on purpose, a line each, read as it grows: `down <node>` before the node is stopped, `up <node>` once it answers again,
    /// `expect conviction`, `expect unstake`, `expect freeze`, `ended`, and `stop`, which ends this.
    #[arg(long)]
    pub control: Option<PathBuf>,
    /// Write what was seen to this file at the end, as JSON.
    #[arg(long)]
    pub report: Option<PathBuf>,
    /// End after so many seconds (default: when it is stopped).
    #[arg(long = "for")]
    pub seconds: Option<u64>,
    /// Solana's RPC (default: the manifest's).
    #[arg(long)]
    pub rpc_url: Option<String>,
    /// How often everybody is asked, in milliseconds.
    #[arg(long, default_value_t = 1_000)]
    pub every_ms: u64,
    /// Hold the network to so many slots of Solana for a batch, a receipt and an entry of the queue, where the vault's lease is longer. It is your bound and not the protocol's: a sequencer
    /// whose purse is empty leaves an entry for half of the lease, and that is as it should be.
    #[arg(long)]
    pub within: Option<u64>,
    /// Whoever settles is short of money when it has fees for so many busy hours or fewer, and urgently at six, or at half of this number if that is less. Give less than what its purse has when it is full (`bootstrap --producer-hours`): a
    /// purse that is filled for 18 hours never has more than 24.
    #[arg(long, default_value_t = PURSE_HOURS)]
    pub purse_hours: u64,
    /// Go on after something is broken, and fail at the end.
    #[arg(long)]
    pub go_on: bool,
    /// Run this shell command with a message for a person on its standard input: when something breaks, a node says for five minutes that it is not ready or Solana is silent for as long; when all is
    /// whole again; and when this ends without being told to. Of each kind of thing at most every ten minutes. A command that fails or takes longer than 30 seconds is run again a minute later.
    #[arg(long, value_name = "COMMAND")]
    pub tell: Option<String>,
    /// Keep in this file what was told, so that a watch that is started again does not say it again, and says when it is over.
    #[arg(long, requires = "tell")]
    pub told: Option<PathBuf>,
    /// Watch nothing. Tell that the watch with these options died, unless it said so itself, and end: for whatever sees its process end, as systemd's `OnFailure`.
    #[arg(long, requires = "tell")]
    pub died: bool,
}

/// The whole lines of the control file after the first `had` bytes.
fn new_lines(file: &std::path::Path, had: &mut usize) -> Result<Vec<String>, String> {
    let text = match std::fs::read_to_string(file) {
        Ok(t) => t,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(vec![]),
        Err(e) => return Err(format!("{}: {e}", file.display())),
    };
    let new = text.get(*had..).ok_or_else(|| format!("{} is shorter than it was: lines are only added to it", file.display()))?;
    let whole = new.rfind('\n').map_or(0, |i| i + 1);
    *had += whole;
    Ok(new[..whole].lines().map(str::trim).filter(|l| !l.is_empty() && !l.starts_with('#')).map(str::to_owned).collect())
}

/// How a watch ended that did not fail itself.
#[derive(PartialEq, Eq)]
enum End {
    Told,
    Broken,
}

fn load_manifest(o: &Options) -> Result<NetworkManifest, String> {
    match &o.manifest_sha256 {
        Some(pin) => NetworkManifest::load_pinned(&o.manifest, pin),
        None => NetworkManifest::load(&o.manifest),
    }
}

/// Watch until told to stop. An error is what broke.
pub fn run(o: &Options) -> Result<(), String> {
    let teller = o.tell.as_ref().map(|c| Arc::new(Mutex::new(Teller::new(&o.manifest.display().to_string(), c, o.told.as_deref()))));
    let ended = |why: &str| teller.as_ref().map_or(Ok(()), |t| t.lock().unwrap_or_else(|e| e.into_inner()).ended(why));
    if o.died {
        if let (Some(t), Ok(m)) = (&teller, load_manifest(o)) {
            t.lock().unwrap_or_else(|e| e.into_inner()).name(&m.name);
        }
        return ended("its process died or was killed. The reason is in the log of its unit.");
    }
    let (why, result) = match watch(o, teller.as_ref()) {
        Ok((End::Told, r)) => (None, r.result()),
        Ok((End::Broken, r)) => (Some("something broke, and without --go-on it ends then.".to_string()), r.result()),
        Err(e) => (Some(e.clone()), Err(e)),
    };
    if let Some(why) = why
        && let Err(e) = ended(&why)
    {
        eprintln!("{e}");
    }
    result
}

fn watch(o: &Options, teller: Option<&Arc<Mutex<Teller>>>) -> Result<(End, Report), String> {
    let patient_ms = match o.behind_s {
        Some(0) => return Err("--behind-s must be at least 1".into()),
        Some(s) => s.saturating_mul(1_000),
        None => PATIENT_MS,
    };
    let mut m = load_manifest(o)?;
    if let Some(u) = &o.rpc_url {
        m.l1_rpc_url = u.clone();
    }
    if let Some(t) = teller {
        t.lock().unwrap_or_else(|e| e.into_inner()).name(&m.name);
    }
    let mut w = Watcher::start_for(&m, &o.nodes, Duration::from_millis(o.every_ms.max(10)), o.within, o.purse_hours, o.only_nodes, patient_ms)?;
    let begun = tell::unix_ms().saturating_sub(w.shared.ms());
    if let Some(t) = teller.cloned() {
        // The command may take its time, and so has a thread for itself.
        w.thread("watch-tell", move |s| s.each(|| t.lock().unwrap_or_else(|e| e.into_inner()).look(&s.watch, begun, false)))?;
    }
    println!("watching {:?}: {} nodes", m.name, w.shared.lock().plan.nodes.len());
    let runtime = tokio::runtime::Builder::new_current_thread().enable_all().build().map_err(|e| format!("tokio: {e}"))?;
    let stopped: Result<End, String> = runtime.block_on(async {
        use tokio::signal::unix::{SignalKind, signal};
        let of = |k| signal(k).map_err(|e| format!("signals: {e}"));
        let (mut int, mut term) = (of(SignalKind::interrupt())?, of(SignalKind::terminate())?);
        let (mut told, mut had) = (0, 0);
        loop {
            tokio::select! {
                _ = int.recv() => return Ok(End::Told),
                _ = term.recv() => return Ok(End::Told),
                () = tokio::time::sleep(Duration::from_millis(50)) => {}
            }
            for line in o.control.iter().map(|f| new_lines(f, &mut had)).collect::<Result<Vec<_>, _>>()?.into_iter().flatten() {
                // Whoever writes it may say when, in milliseconds, for whoever reads it afterwards.
                let what = line.split_once(' ').filter(|l| l.0.bytes().all(|c| c.is_ascii_digit())).map_or(&line[..], |l| l.1);
                if what == "stop" {
                    return Ok(End::Told);
                }
                let word: Word = what.parse()?;
                if let Word::Down(n) | Word::Up(n) = &word
                    && !w.shared.lock().nodes.contains_key(n)
                {
                    return Err(format!("{line:?}: {n} is not watched. The manifest does not name it, and neither does --node"));
                }
                w.say(&word);
                println!("told: {line}");
            }
            let broken = w.broken();
            broken[told..].iter().for_each(|b| println!("{b}"));
            told = broken.len();
            if w.lame() {
                return Err("a thread of the watch broke off, and part of the network was not looked at any more".into());
            }
            if told > 0 && !o.go_on {
                return Ok(End::Broken);
            }
            if o.seconds.is_some_and(|n| w.shared.begun.elapsed() >= Duration::from_secs(n)) {
                return Ok(End::Told);
            }
        }
    });
    let shared = w.shared.clone();
    let r = w.end();
    if let Some(t) = teller {
        t.lock().unwrap_or_else(|e| e.into_inner()).look(&shared.watch, begun, true);
    }
    let text = serde_json::to_string_pretty(&r.to_json()).map_err(|e| e.to_string())?;
    if let Some(f) = &o.report {
        std::fs::write(f, &text).map_err(|e| format!("{}: {e}", f.display()))?;
    }
    println!("{text}");
    Ok((stopped?, r))
}

#[cfg(test)]
#[path = "watch_tests.rs"]
mod tests;
