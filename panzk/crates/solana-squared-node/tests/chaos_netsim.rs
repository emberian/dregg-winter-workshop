// SPDX-License-Identifier: AGPL-3.0-or-later
//! `a_member_takes_the_state_after_a_batch_that_it_has` settles through the L1 prover. Other consensus tests supply an in-memory check.
//! A cluster on a network that delays, drops, doubles, reorders and partitions, with nodes that crash and members that cheat.
//!
//! The nodes run [`NodeCore`] with their logs on disk. The vault runs in LiteSVM.
//! One seed drives the clock and network. An auditor reads every message
//! when it is sent, whether it arrives or not, so what an honest node ever signed is what is judged at the end.
//!
//!     SOLANA_SQUARED_SBF_SO=solana_squared_sbf.so cargo test --profile measure -p solana-squared-node --test chaos_netsim -- --nocapture

#![cfg(feature = "litesvm-backend")]

use dsig_solana_wire::ledger_run::Crossing;
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::PathBuf;
use std::sync::Arc;

use dsig_solana_wire::bridge_vault::{Header, SETTLER};
use dsig_solana_wire::samasika::Preconf;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::blind_seq::{
    Ballot, BlindBatch, Certificate, Committee, Lane, Member, Phase, Reservation, SealedOrder, Vote, seal,
};
use panzk_zkvm::solana_squared::economics::Prices;
use panzk_zkvm::solana_squared::evidence::VkDesc;
use panzk_zkvm::solana_squared::self_upgrade::{Candidates, Treasury, interface};
use panzk_zkvm::solana_squared::step::claims::{Claim, key_of, vk_of};
use panzk_zkvm::solana_squared::step::{Keys, Ledger, Moves, Root, home_of, orders, tx_of, wide};
use panzk_zkvm::solana_squared::vault::{self, VaultProof};
use panzk_zkvm::solana_squared::{Account, VkAccount, net, solana_key};
use pqtr_sched::{PublishedTicketKey, TicketRelease};
use serde_json::{Value, json};
use solana_squared_node::again::PART;
use solana_squared_node::book::{Cleared, DeskState, Env, blind_fee, blind_fee_message, blind_payload, transfer_bits};
use solana_squared_node::cli::{GeneratedCluster, KeygenOptions, bootstrap_l1, generate_cluster_configs};
use solana_squared_node::config::{L1ExecutionKind, NetworkManifest, RiskToml, RoleConfig, load_ed25519_signing_key, load_secret_32, load_solana_keypair};
use solana_squared_node::core::{BroadcastTarget, Checks, NodeCore, NodeEffect, NodeIn, execute_prover_job};
use solana_squared_node::l1::{Evidence, InMemoryLiteSvmL1, L1Action, L1Adapter, L1VaultSnapshot};
use solana_squared_node::net::{MAX_PEER_BODY, PeerEnvelope};
use solana_squared_node::prover_market::Event as ProofEvent;
use solana_squared_node::purse::PurseToml;
use solana_squared_node::terms::{MadeKeys, secret_file};
use solana_squared_node::wire::{
    MempoolAction, PeerId, PreconfReceipt, ProverJob, ProverOutput, RpcRequest, RpcResponse, WireMsg, WsEvent, decode_blind_batch, decode_ticket_key,
    decode_ticket_release, decode_vote, encode_blind_batch, encode_blind_cert, encode_vote,
};

/// The wallet's own light client reads what the nodes hand to wallets.
mod engine {
    pub use panzk_zkvm::solana_squared::operator;
}
#[macro_use]
#[allow(dead_code, unused_macros)]
#[path = "../../../../dreggference/web/wallet-ext/wallet-wasm/src/json.rs"]
mod json;
#[allow(dead_code)]
#[path = "../../../../dreggference/web/wallet-ext/wallet-wasm/src/light.rs"]
mod light;
#[path = "netsim/sealed.rs"]
mod sealed;
mod trader;
#[path = "netsim/inclusion.rs"]
mod inclusion;
#[allow(dead_code)]
#[path = "netsim/scenario.rs"]
mod scenario;
#[path = "netsim/storm.rs"]
mod storm;
#[path = "netsim/proved_flow.rs"]
mod proved_flow;

use scenario::{Rng, Weather};

const TICK: u64 = 50;
/// Milliseconds of a slot, and between two observations of L1.
const SLOT: u64 = 400;
const SEQ: PeerId = PeerId::Sequencer;
/// How long a node's ticks may fail for one reason, in milliseconds.
const STANDS: u64 = 30_000;
const SOL: u64 = 1_000_000_000;
/// What every user's account commits to.
const PLAIN: Root = [7, 0, 0, 0];
const USERS: usize = 24;

fn user(n: usize) -> SigningKey {
    SigningKey::from_bytes(&[n as u8 + 0x40; 32])
}

fn address(k: &SigningKey) -> [u8; 32] {
    k.verifying_key().to_bytes()
}

/// The one-time keys that a user trades by, and the account under them.
fn trader(u: &SigningKey) -> (Keys, Root) {
    let keys = Keys::new(address(u));
    let at = home_of(&keys.vk(), None, &PLAIN, 0);
    (keys, at)
}

// --- A cluster's files ---

struct Cluster {
    made: GeneratedCluster,
    manifest: NetworkManifest,
    prove: bool,
    so: Vec<u8>,
    _dir: tempfile::TempDir,
}

fn cluster(of: (u32, u32), change: impl FnOnce(&mut NetworkManifest)) -> Arc<Cluster> {
    cluster_with(of, |_| (), change)
}

fn proof_cluster(change: impl FnOnce(&mut NetworkManifest)) -> Arc<Cluster> {
    let mut c = cluster((4, 1), change);
    Arc::get_mut(&mut c).unwrap().prove = true;
    c
}

fn cluster_with((n, f): (u32, u32), options: impl FnOnce(&mut KeygenOptions), change: impl FnOnce(&mut NetworkManifest)) -> Arc<Cluster> {
    let so = std::env::var_os("SOLANA_SQUARED_SBF_SO").expect("SOLANA_SQUARED_SBF_SO names solana_squared_sbf.so");
    let dir = tempfile::tempdir().unwrap();
    let mut o = KeygenOptions { no_lattice_tibe: true, committee_size: n, fault_bound: f, ticket_bits: 2, max_seqs: 24, max_rounds: 6, ..KeygenOptions::new(dir.path().join("net")) };
    options(&mut o);
    let made = generate_cluster_configs(&o).unwrap();
    let mut manifest = made.manifest.clone();
    // The users have accounts from the start, with tokens; their lamports are deposits.
    let from = manifest.genesis_ledger().unwrap();
    let usd = manifest.genesis_pool.as_ref().unwrap().usd_asset;
    let mut accounts: Vec<(Root, Account)> = from.accounts().map(|(k, a)| (*k, a.clone())).collect();
    for u in (0..USERS).map(user) {
        let pk = address(&u);
        let v = VkAccount { vk: wide(&vk_of(&VkDesc::Signer(pk))), floor: None, commitment: wide(&PLAIN), port: vec![(0, 0), (usd, 1 << 40)], nonce: 0 };
        let (keys, at) = trader(&u);
        accounts.push((at, Account::Vk(VkAccount { vk: wide(&keys.vk()), ..v.clone() })));
        accounts.push((key_of(&pk), Account::Vk(v)));
    }
    manifest.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[]).unwrap().to_snapshot_bytes());
    change(&mut manifest);
    Arc::new(Cluster { made, manifest, prove: false, so: std::fs::read(&so).unwrap(), _dir: dir })
}

impl Cluster {
    fn key(&self, name: &str) -> PathBuf {
        self.made.keys_dir.join(name)
    }

    fn config(&self, p: PeerId) -> RoleConfig {
        let path = match p {
            PeerId::Sequencer => &self.made.sequencer,
            PeerId::Committee(i) => &self.made.committee[i as usize],
            PeerId::Prover(i) => &self.made.provers[i as usize],
            PeerId::Watchtower(_) => &self.made.watchtower,
            _ => &self.made.light_client,
        };
        RoleConfig { poll_interval_ms: TICK, round_timeout_ms: 1_500, ..RoleConfig::load(path).unwrap() }
    }

    /// The members whose secrets a cheater has.
    fn member(&self, i: u32) -> Member {
        let m = &self.manifest;
        let secret = load_secret_32(self.key(&format!("committee-{i}.master.key"))).unwrap();
        Member::new(&m.handoff().unwrap(), i, &secret, m.shares().numbers(0), m.max_rounds, m.ticket_bits).unwrap()
    }

    fn committee(&self) -> Committee {
        let m = &self.manifest;
        Committee::new(m.handoff().unwrap(), &m.member_pubkeys().unwrap(), m.ticket_bits, &m.member_registrations().unwrap()).unwrap()
    }
}

// --- What was sent ---

/// What the auditor has seen signed or handed out, by whom.
#[derive(Default)]
struct Audit {
    votes: Vec<Vote>,
    /// The proposals: round of the vote, and the batch.
    proposals: BTreeMap<(u64, u8), BlindBatch>,
    locks: Vec<(BlindBatch, Certificate)>,
    releases: Vec<(u32, u64, TicketRelease)>,
    promises: Vec<Preconf>,
    headers: BTreeMap<(u32, u64), BTreeSet<Vec<u8>>>,
    /// Who signed the inputs of which batch when it gave what opens them, and who gave a share of its orders' sum, and keys of its tickets.
    sealed: Vec<(u32, u64)>,
    shares: Vec<(u32, u64)>,
    tickets: Vec<(u32, u64)>,
    /// Who gave what opens a batch before the sequencer had shown anybody a lock of it.
    early: BTreeSet<(u32, u64)>,
    /// The public parts that the sequencer proposed batches with.
    words: Vec<String>,
    /// The public parts of the batches that the members were asked to sign.
    publics: BTreeMap<u64, String>,
}

impl Audit {
    fn see(&mut self, com: &Committee, from: PeerId, msg: &WireMsg) {
        let raw = |s: &str| hex::decode(s).unwrap();
        match msg {
            WireMsg::CastVote { vote_wire_hex } => self.votes.push(decode_vote(&raw(vote_wire_hex)).unwrap()),
            WireMsg::ProposeBlind { lane_hex, batch_wire_hex, public_hex, .. } if from == SEQ => {
                self.words.extend(public_hex.iter().map(|p| String::from_utf8(p.as_slice().to_vec()).unwrap()));
                let (lane, b) = (raw(lane_hex), decode_blind_batch(&raw(batch_wire_hex)).unwrap());
                let was = self.proposals.insert((b.lane.seq, lane[48]), b.clone());
                assert!(was.is_none_or(|w| w.root() == b.root()), "one round, two proposals");
            }
            WireMsg::RequestTicketRelease { batch_wire_hex, lock_cert_hex, .. } if from == SEQ => {
                let b = decode_blind_batch(&raw(batch_wire_hex)).unwrap();
                if self.locks.iter().all(|l| l.0.root() != b.root()) {
                    let c = solana_squared_node::wire::decode_blind_cert(&raw(lock_cert_hex)).unwrap();
                    // The auditor has the keys of the first epoch.
                    if b.lane.epoch == com.roster.epoch {
                        com.locks(&c, &b, &[]).unwrap();
                    }
                    self.locks.push((b, c));
                }
            }
            WireMsg::TicketReleaseReply { member, seq, release_wire_hex, flow_share_hex, tickets_hex, seal_vote_hex, .. } => {
                self.releases.extend(release_wire_hex.iter().map(|r| (*member, *seq, decode_ticket_release(&raw(r)).unwrap())));
                // What a member gives of a locked batch's sum and envelopes, and its signature of the batch's inputs with it. It is asked again until it has answered, so each may be here more than once.
                self.sealed.extend(seal_vote_hex.iter().map(|_| (*member, *seq)));
                if (flow_share_hex.is_some() || tickets_hex.is_some()) && self.locks.iter().all(|l| l.0.lane.seq != *seq) {
                    self.early.insert((*member, *seq));
                }
                self.shares.extend(flow_share_hex.iter().map(|_| (*member, *seq)));
                self.tickets.extend(tickets_hex.iter().map(|_| (*member, *seq)));
            }
            WireMsg::PreconfGossip { instance_hex, slot, seq, digest_hex, .. } => {
                self.promises.push(Preconf { instance: raw(instance_hex).try_into().unwrap(), slot: *slot, seq: *seq, digest: raw(digest_hex).try_into().unwrap() });
            }
            WireMsg::HeaderSignatureReply { member, seq, header_bytes_hex, .. } => {
                self.headers.entry((*member, *seq)).or_default().insert(raw(header_bytes_hex));
            }
            WireMsg::CertifySettledBatch { at_seq, sequencing, .. } => {
                // One that was opened again may have been opened with other members' shares: it is the same batch by its public part as it was locked.
                let locked = |p: &str| solana_squared_node::book::PublicPart::locked(&raw(p)).unwrap();
                let public = hex::encode(sequencing.public_hex.as_slice());
                let was = self.publics.insert(*at_seq, public.clone());
                assert!(was.is_none_or(|w| locked(&w) == locked(&public)), "two batches {at_seq}");
            }
            _ => {}
        }
    }

    /// Whom the votes convict.
    fn double_voters(&self, com: &Committee) -> BTreeSet<u32> {
        let mut by: BTreeMap<(Vec<u8>, Phase, u32), BTreeMap<[u8; 50], &Vote>> = BTreeMap::new();
        for v in &self.votes {
            by.entry((v.ballot.lane.bytes().to_vec(), v.ballot.phase, v.signed.member)).or_default().entry(v.ballot.batch).or_insert(v);
        }
        by.values()
            .filter(|m| m.len() > 1)
            .flat_map(|m| {
                let l: Vec<_> = m.values().collect();
                com.convicts_votes(l[0], l[1])
            })
            .collect()
    }

    /// Whom the seeds convict that were handed out, for any ticket that the lock of its number did not ask for.
    fn leakers(&self, com: &Committee, tickets: u32) -> BTreeSet<u32> {
        let mut out = BTreeSet::new();
        for (member, seq, r) in &self.releases {
            let Some((b, lock)) = self.locks.iter().find(|l| l.0.lane.seq == *seq) else { continue };
            for t in (0..tickets).filter(|t| r.covers(*t)) {
                if com.convicts_opening(lock, b, &r.opening(t).unwrap()) {
                    out.insert(*member);
                }
            }
        }
        out
    }

    /// Nothing an honest node sent can be held against it: no two votes of a round, no seed beyond a lock, no two promises or headers of
    /// a number; and no number has two locks.
    fn honest_are_clean(&self, com: &Committee, corrupt: u32, bits: u8) {
        let n = com.roster.committee_size;
        let honest = |l: BTreeSet<u32>| l.into_iter().filter(|m| *m < n - corrupt).collect::<Vec<_>>();
        assert_eq!(honest(self.double_voters(com)), [0u32; 0], "an honest member voted twice");
        assert_eq!(honest(self.leakers(com, 1 << bits)), [0u32; 0], "an honest member gave a seed that no lock asked for");
        for (i, p) in self.promises.iter().enumerate() {
            assert!(self.promises[..i].iter().all(|q| !p.conflicts(q)), "the sequencer promised two batches at {}", p.seq);
        }
        for ((m, seq), h) in self.headers.iter().filter(|h| h.0.0 < n - corrupt) {
            assert_eq!(h.len(), 1, "member {m} signed two headers of {seq}");
        }
        let mut locked = BTreeMap::new();
        for (b, _) in &self.locks {
            assert!(locked.insert(b.lane.seq, b.root()).is_none_or(|r| r == b.root()), "two locks at {}", b.lane.seq);
        }
    }
}

// --- The network ---

#[derive(Clone, Copy)]
struct Faults {
    /// The longest delay of a packet, and how many in a hundred are dropped or sent twice.
    delay: u64,
    drop: u64,
    double: u64,
}

const CALM: Faults = Faults { delay: 20, drop: 0, double: 0 };

/// Where a node is when it goes down.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Moment {
    Propose,
    Prevote,
    Precommit,
    Release,
    Promise,
    Header,
    /// A certified batch, which the sequencer settles in the same step.
    Publish,
}

struct Crash {
    who: PeerId,
    at: Moment,
    /// The messages of that moment are lost: the log has them and nobody else.
    silent: bool,
    torn: bool,
    down: u64,
    /// Who goes down in the same instant.
    with: Vec<PeerId>,
}

enum Event {
    Packet { from: PeerId, to: PeerId, msg: WireMsg },
    Proved { by: PeerId, output: ProverOutput },
    Up(PeerId),
    Keys(PeerId, MadeKeys),
    /// Checks of proofs that a node asked for, which others get to before.
    Checked(PeerId, u64, Checks),
    /// A node goes down, with or without a torn log, for so long.
    Down(PeerId, bool, u64),
    /// A node's transaction gets to L1, and whether the node hears what came of it.
    Lands(PeerId, L1Action, bool),
}

type Cut = Box<dyn Fn(PeerId, PeerId, &WireMsg) -> bool>;

struct Sim {
    c: Arc<Cluster>,
    com: Committee,
    dir: tempfile::TempDir,
    l1: InMemoryLiteSvmL1,
    /// The same L1 with the watchtower's purse.
    finder: InMemoryLiteSvmL1,
    nodes: BTreeMap<PeerId, Option<NodeCore>>,
    risk: Option<RiskToml>,
    purse: Option<PurseToml>,
    queue: BTreeMap<(u64, u64), Event>,
    count: u64,
    now: u64,
    rng: Rng,
    faults: Faults,
    /// What does not get through.
    cuts: Vec<Cut>,
    /// Provers whose results are kept back, and the results.
    held: BTreeSet<PeerId>,
    kept: Vec<(PeerId, ProverOutput)>,
    /// Jobs to run explicitly when controlling the proof's progress.
    paused: Option<Vec<(PeerId, ProverJob, u64)>>,
    /// How much longer every proof takes that no member waits for.
    slow: u64,
    /// Who began such a proof, the job and when.
    runs: Vec<(PeerId, u64, u64)>,
    crashes: Vec<Crash>,
    crashed: Vec<(PeerId, Moment, u64)>,
    /// The sequencer goes down when it is about to settle.
    dies_settling: bool,
    /// What becomes of the watchtower's next slashes: each is lost, and `true` takes the watchtower down too.
    lost: VecDeque<bool>,
    corrupt: BTreeMap<u32, Member>,
    audit: Audit,
    replies: BTreeMap<u64, Result<Value, String>>,
    asked: u64,
    /// Nodes whose last tick failed, since when and why.
    failing: BTreeMap<PeerId, (u64, String)>,
    alerts: Vec<(PeerId, String)>,
    acts: Vec<(PeerId, &'static str, Result<u64, String>)>,
    /// What the network begins with, if that is not the manifest's.
    genesis: Option<DeskState>,
    /// The longest message that a peer takes here. Each is measured when there is one.
    limit: Option<usize>,
    /// The parts of states that were sent, by whom they are for.
    parts: BTreeMap<PeerId, Vec<u64>>,
    /// Provers that stop for good at the next job they are given, and take it with them.
    leaves: BTreeSet<PeerId>,
    /// What a scenario does to the network.
    weather: Weather,
    /// Who does not follow the protocol, and how, beside those that cheat.
    wrong: BTreeMap<PeerId, scenario::Wrong>,
    hands: BTreeMap<PeerId, scenario::Hands>,
    /// The batch that such a sequencer proposed last, and its public part.
    shows: Option<(String, Option<solana_squared_node::wire::PayloadBytes>)>,
    /// Lamports a million bits, where the sequencer shares fees among outside provers.
    shares_fees: Option<u64>,
    /// What nodes said of proofs, as their tills would write it down.
    proofs: Vec<ProofEvent<u32>>,
}

fn name(by: PeerId, a: &L1Action) -> &'static str {
    match a {
        L1Action::SettleTrustlessProof { .. } | L1Action::SimulatedCheck { .. } if by == PeerId::Sequencer => "settle",
        L1Action::SettleTrustlessProof { .. } | L1Action::SimulatedCheck { .. } => "rescue",
        L1Action::Slash { evidence: Evidence::Broken(_), .. } => "slash broken promise",
        L1Action::Slash { .. } => "slash equivocation",
        L1Action::WindOut => "wind out",
        L1Action::HandoffCommittee { .. } => "hand over",
        _ => "other",
    }
}

impl Sim {
    fn new(c: &Arc<Cluster>, seed: u64, corrupt: u32, risk: Option<RiskToml>) -> Self {
        Self::with_purse(c, seed, corrupt, risk, None)
    }

    fn with_purse(c: &Arc<Cluster>, seed: u64, corrupt: u32, risk: Option<RiskToml>, allowance: Option<PurseToml>) -> Self {
        Self::from_state(c, seed, corrupt, risk, allowance, None, USERS)
    }

    fn from_state(c: &Arc<Cluster>, seed: u64, corrupt: u32, risk: Option<RiskToml>, allowance: Option<PurseToml>, genesis: Option<DeskState>, funded: usize) -> Self {
        let l1 = bootstrap_l1(&c.manifest, &c.so, &c.made.keys_dir).unwrap();
        for u in (0..funded).map(user) {
            l1.deposit(100 * SOL, &solana_key(&address(&u)), None).unwrap();
        }
        let purse = Arc::new(load_solana_keypair(c.key("finder.key")).unwrap());
        let finder = InMemoryLiteSvmL1::new(l1.rpc.clone(), &c.manifest, Some(purse), None).unwrap();
        let n = c.manifest.members.len() as u32;
        // A member loses its secret when its epoch is over, and other networks of this cluster begin with the same.
        let dir = tempfile::tempdir().unwrap();
        for i in 0..n {
            std::fs::copy(c.key(&format!("committee-{i}.master.key")), dir.path().join(format!("committee-{i}.master.key"))).unwrap();
            let rounds = format!("committee-{i}.master.key.rounds");
            if c.key(&rounds).exists() {
                std::fs::copy(c.key(&rounds), dir.path().join(rounds)).unwrap();
            }
            let flow = format!("committee-{i}.flow.key");
            if c.key(&flow).exists() {
                std::fs::copy(c.key(&flow), dir.path().join(flow)).unwrap();
            }
        }
        let mut s = Sim {
            com: c.committee(),
            c: c.clone(),
            dir,
            l1,
            finder,
            nodes: BTreeMap::new(),
            risk,
            purse: allowance,
            queue: BTreeMap::new(),
            count: 0,
            now: 0,
            rng: Rng(seed),
            faults: CALM,
            cuts: vec![],
            held: BTreeSet::new(),
            kept: vec![],
            paused: None,
            slow: 0,
            runs: vec![],
            crashes: vec![],
            crashed: vec![],
            dies_settling: false,
            lost: VecDeque::new(),
            corrupt: (n - corrupt..n).map(|i| (i, c.member(i))).collect(),
            audit: Audit::default(),
            replies: BTreeMap::new(),
            asked: 0,
            failing: BTreeMap::new(),
            alerts: vec![],
            acts: vec![],
            genesis,
            limit: None,
            parts: BTreeMap::new(),
            leaves: BTreeSet::new(),
            weather: Weather::default(),
            wrong: BTreeMap::new(),
            hands: BTreeMap::new(),
            shows: None,
            shares_fees: None,
            proofs: vec![],
        };
        let all = (0..n).map(PeerId::Committee).chain([SEQ, PeerId::Prover(0), PeerId::Prover(1), PeerId::Watchtower(0), PeerId::LightClient(0)]);
        all.for_each(|p| s.up(p));
        s
    }

    fn wal(&self, p: PeerId) -> PathBuf {
        self.dir.path().join(format!("{p:?}"))
    }

    fn up(&mut self, p: PeerId) {
        let mut cfg = RoleConfig { wal_dir: self.wal(p), ..self.c.config(p) };
        cfg.risk = self.risk.unwrap_or(cfg.risk);
        cfg.purse = self.purse;
        if let Some(bit) = self.shares_fees {
            (cfg.provers_share_fees, cfg.prices.bit) = (true, bit);
        }
        if let PeerId::Committee(i) = p {
            cfg.member_master_seed_file = Some(self.dir.path().join(format!("committee-{i}.master.key")));
            cfg.flow_secret_file = cfg.flow_secret_file.map(|_| self.dir.path().join(format!("committee-{i}.flow.key")));
        }
        let genesis = self.genesis.clone();
        let initial = |env: &solana_squared_node::book::Env| genesis.map_or_else(|| DeskState::genesis(env, &self.c.manifest), Ok);
        let mut node = if self.c.prove {
            NodeCore::open_from(&cfg, &self.c.manifest, initial)
        } else {
            NodeCore::open_simulation(&cfg, &self.c.manifest, initial)
        }.unwrap_or_else(|e| panic!("{p:?} does not come up: {e}"));
        assert_eq!(node.peer_id, p);
        node.check_beside();
        self.nodes.insert(p, Some(node));
        self.weather.starts(p, self.now);
        // A daemon looks at L1 when it starts.
        let l1 = self.seen(p);
        self.feed(p, NodeIn::L1Observed(l1));
    }

    /// Take a node down, as a lost process: with nothing but its log.
    fn down(&mut self, p: PeerId, torn: bool) {
        self.nodes.insert(p, None);
        // What its own threads were at is lost with it.
        self.queue.retain(|_, e| !matches!(e, Event::Proved { by: q, .. } | Event::Keys(q, _) | Event::Checked(q, ..) if *q == p));
        if torn {
            scenario::tear(self.wal(p), |n| self.rng.below(n));
        }
    }

    fn at(&mut self, when: u64, e: Event) {
        self.count += 1;
        self.queue.insert((when, self.count), e);
    }

    fn send(&mut self, from: PeerId, to: PeerId, msg: WireMsg) {
        // As the daemons send it: a message that does not fit, or does not read, arrives nowhere.
        let body = serde_json::to_vec(&PeerEnvelope { from, msg }).unwrap();
        assert!(body.len() <= MAX_PEER_BODY, "a message of {from:?} to {to:?} has {} bytes, and no peer takes it", body.len());
        if let Some(most) = self.limit {
            assert!(body.len() <= most, "a message of {from:?} to {to:?} has {} bytes: {}", body.len(), String::from_utf8_lossy(&body[..300]));
        }
        let msg = serde_json::from_slice::<PeerEnvelope>(&body).unwrap_or_else(|e| panic!("a message of {from:?} to {to:?} does not read: {e}")).msg;
        if let WireMsg::StatePart { part, .. } = &msg {
            self.parts.entry(to).or_default().push(*part);
        }
        // The auditor reads what the node signed, and the others get what its owner makes of that.
        self.audit.see(&self.com, from, &msg);
        if self.weather.keeps(from) && matches!(msg, WireMsg::TicketReleaseReply { .. }) {
            return;
        }
        self.asks_early(from, to, &msg);
        let msg = match self.wrong.get(&from).copied() {
            Some(w) => match w.sends(self.hands.get(&from), to, self.com.roster.committee_size, msg) {
                Some(m) => m,
                None => return,
            },
            None => msg,
        };
        if self.cuts.iter().any(|c| c(from, to, &msg)) || self.weather.parts(from, to) || self.rng.percent(self.faults.drop) {
            return;
        }
        for _ in 0..1 + u64::from(self.rng.percent(self.faults.double)) {
            let reaches = self.now + 1 + self.weather.slowness(to) + self.rng.below(self.faults.delay);
            let when = self.weather.read((from, to), reaches, &msg, body.len());
            self.at(when, Event::Packet { from, to, msg: msg.clone() });
        }
    }

    fn feed(&mut self, p: PeerId, input: NodeIn) {
        let tick = matches!(input, NodeIn::Tick { .. });
        let could = tick && self.could_go_on();
        let Some(node) = self.nodes.get_mut(&p).and_then(Option::as_mut) else { return };
        // A node that refuses a message says why, and goes on.
        let handled = node.handle(input);
        if tick {
            // One tick may find something amiss. One after another with the same error is a node that stands, and nobody else would say so.
            match &handled {
                Ok(_) => drop(self.failing.remove(&p)),
                Err(e) => {
                    let (since, was) = self.failing.entry(p).or_insert_with(|| (self.now, e.clone()));
                    // Nobody stands for whom there is nobody to go on with.
                    if *was != *e || !could {
                        (*since, *was) = (self.now, e.clone());
                    }
                    assert!(self.now - *since < STANDS, "{p:?} has done nothing for {STANDS} ms: {e}");
                }
            }
        }
        let effects = handled.unwrap_or_else(|e| {
            if std::env::var_os("CHAOS_LOG").is_some() {
                println!("{:>7} {p:?} refused: {e}", self.now);
            }
            vec![]
        });
        if let Some((covered, _)) = node.covered() {
            assert!(covered, "the desk promised more than its bond is good for");
        }
        self.carry(p, effects);
    }

    /// A sequencer that wants to read what is sealed before the batch is locked: it shows each member what it has, the quorum's prevotes or the lock of the batch before, as the lock of the batch that
    /// it proposes. The auditor hears nothing of it: these are no locks.
    fn asks_early(&mut self, from: PeerId, to: PeerId, msg: &WireMsg) {
        if self.wrong.get(&from) != Some(&scenario::Wrong::AsksEarly) || !matches!(to, PeerId::Committee(_)) {
            return;
        }
        let batch = |b: &BlindBatch| hex::encode(encode_blind_batch(b));
        let ask = match msg {
            WireMsg::ProposeBlind { batch_wire_hex, public_hex, .. } => {
                self.shows = Some((batch_wire_hex.clone(), public_hex.clone()));
                self.audit.locks.last().map(|l| hex::encode(encode_blind_cert(&l.1).unwrap()))
            }
            WireMsg::PolkaReached { polka_cert_hex } => Some(polka_cert_hex.clone()),
            _ => None,
        };
        let Some(((batch_wire_hex, public_hex), lock_cert_hex)) = self.shows.clone().zip(ask) else { return };
        debug_assert!(self.audit.proposals.values().any(|b| batch(b) == batch_wire_hex));
        let when = self.now + 1 + self.rng.below(self.faults.delay);
        self.at(when, Event::Packet { from, to, msg: WireMsg::RequestTicketRelease { batch_wire_hex, lock_cert_hex, public_hex } });
    }

    fn moment(e: &NodeEffect) -> Option<Moment> {
        Some(match e {
            NodeEffect::Broadcast { msg: WireMsg::ProposeBlind { .. }, .. } => Moment::Propose,
            NodeEffect::Broadcast { msg: WireMsg::PreconfGossip { .. }, .. } => Moment::Promise,
            NodeEffect::Broadcast { msg: WireMsg::PublishDaStrip { .. }, .. } => Moment::Publish,
            NodeEffect::Send { msg: WireMsg::TicketReleaseReply { .. }, .. } => Moment::Release,
            NodeEffect::Send { msg: WireMsg::HeaderSignatureReply { .. }, .. } => Moment::Header,
            NodeEffect::Send { msg: WireMsg::CastVote { vote_wire_hex }, .. } => match decode_vote(&hex::decode(vote_wire_hex).unwrap()).unwrap().ballot.phase {
                Phase::Prevote => Moment::Prevote,
                Phase::Precommit => Moment::Precommit,
            },
            _ => return None,
        })
    }

    fn carry(&mut self, p: PeerId, effects: Vec<NodeEffect>) {
        let hit = self.crashes.iter().position(|c| c.who == p && effects.iter().any(|e| Self::moment(e) == Some(c.at)));
        let crash = hit.map(|i| self.crashes.remove(i));
        for e in effects {
            if self.dies_settling && matches!(&e, NodeEffect::SubmitL1(L1Action::SettleTrustlessProof { .. } | L1Action::SimulatedCheck { .. })) && p == SEQ {
                self.down(SEQ, false);
                return;
            }
            if crash.as_ref().is_some_and(|c| c.silent) {
                // Signed and lost: an auditor does not see what nobody ever got.
                continue;
            }
            match e {
                NodeEffect::Send { to, msg } => self.send(p, to, msg),
                NodeEffect::Broadcast { target, msg } => {
                    let to: Vec<PeerId> = self.nodes.keys().copied().filter(|q| *q != p && match target {
                        BroadcastTarget::AllCommittee => matches!(q, PeerId::Committee(_)),
                        BroadcastTarget::AllProducers => matches!(q, PeerId::Producer(_)),
                        BroadcastTarget::AllProvers => matches!(q, PeerId::Prover(_)),
                        BroadcastTarget::AllWatchtowers => matches!(q, PeerId::Watchtower(_)),
                        BroadcastTarget::AllLightClients => matches!(q, PeerId::LightClient(_)),
                    }).collect();
                    to.into_iter().for_each(|q| self.send(p, q, msg.clone()));
                }
                NodeEffect::RpcReply { req_id, resp } => {
                    let r = match resp {
                        RpcResponse::Ok(v) => Ok(v),
                        RpcResponse::Err(e) => Err(e),
                    };
                    assert!(self.replies.insert(req_id, r).is_none(), "a request answered twice");
                }
                NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind, detail }) => {
                    if std::env::var_os("CHAOS_LOG").is_some() {
                        println!("{:>7} {p:?} says {kind}: {detail}", self.now);
                    }
                    self.alerts.push((p, kind));
                }
                NodeEffect::WsBroadcast(_) => {}
                NodeEffect::Proofs(e) => self.proofs.push(e),
                NodeEffect::RunProverJob(job) => {
                    let PeerId::Prover(id) = p else { panic!("{p:?} is no prover") };
                    if self.leaves.contains(&p) {
                        self.down(p, false);
                        return;
                    }
                    if let Some(jobs) = &mut self.paused {
                        jobs.push((p, job, self.now));
                        continue;
                    }
                    if !matches!(job, ProverJob::OffchainStepBatch { .. }) {
                        self.runs.push((p, job.id(), self.now));
                    }
                    let output = execute_prover_job(&job, self.c.manifest.bin_profile(), id, false).unwrap();
                    if self.held.contains(&p) {
                        self.kept.push((p, output));
                    } else {
                        let slow = if matches!(output, ProverOutput::OffchainStepBatch { .. }) { 0 } else { self.slow };
                        let when = self.now + slow + 100 + self.rng.below(200);
                        self.at(when, Event::Proved { by: p, output });
                    }
                }
                // The nodes here go by the seats' numbers, whoever has them.
                NodeEffect::Sitting(_) => {}
                NodeEffect::MakeKeys(job) => {
                    let when = self.now + 500 + self.rng.below(1_000);
                    self.at(when, Event::Keys(p, job.run().unwrap()));
                }
                NodeEffect::Check { id, jobs } => {
                    let when = self.now + 1 + self.rng.below(300);
                    self.at(when, Event::Checked(p, id, jobs));
                }
                NodeEffect::LookAtL1 => panic!("{p:?} is one sequencer, and nobody settles before it"),
                NodeEffect::ProveSlot(m) => panic!("{p:?} is one sequencer, and draws no slot: {m:?}"),
                NodeEffect::SubmitL1(a) if matches!(p, PeerId::Watchtower(_)) && name(p, &a).starts_with("slash") && !self.lost.is_empty() => {
                    self.acts.push((p, name(p, &a), Err("lost".into())));
                    if self.lost.pop_front() == Some(true) {
                        self.down(p, true);
                        return;
                    }
                }
                NodeEffect::SubmitL1(a) => self.submits(p, a),
            }
        }
        if let Some(c) = crash {
            self.down(p, c.torn);
            self.crashed.push((p, c.at, self.now));
            self.at(self.now + c.down, Event::Up(p));
            c.with.into_iter().for_each(|q| self.falls(q, c.torn, c.down));
        }
    }

    /// L1 carries out `a` of node `p`.
    fn lands(&mut self, p: PeerId, a: &L1Action, answered: bool) {
        let by = if p == SEQ || matches!(p, PeerId::Prover(_)) { &self.l1 } else { &self.finder };
        if matches!(a, L1Action::SimulatedCheck { .. }) {
            assert_eq!(by.execute_action(a).unwrap_err(), "a simulated check cannot be submitted to L1");
        }
        let r = if self.c.prove { by.execute_action(a) } else { by.simulate_action(a) };
        if std::env::var_os("CHAOS_LOG").is_some() {
            let source = if matches!(a, L1Action::SimulatedCheck { .. }) { " (simulated check)" } else { "" };
            println!("{:>7} {p:?} {}{source}: {r:?}", self.now, name(p, a));
        }
        self.acts.push((p, name(p, a), r));
        if answered {
            let seen = self.seen(p);
            self.feed(p, NodeIn::L1Observed(seen));
        }
    }

    /// A corrupt member that gets a proposal votes for it as its node does, and for a batch of its own, and gives away the seeds of every
    /// ticket of the round.
    fn cheat(&mut self, i: u32, msg: &WireMsg) {
        let WireMsg::ProposeBlind { lane_hex, batch_wire_hex, .. } = msg else { return };
        let b = decode_blind_batch(&hex::decode(batch_wire_hex).unwrap()).unwrap();
        // What the cheaters have of it is the first epoch's.
        if b.lane.epoch != self.com.roster.epoch {
            return;
        }
        let round = hex::decode(lane_hex).unwrap()[48];
        let lane = Lane { round, ..b.lane };
        let m = &self.corrupt[&i];
        let other = Ballot { lane: lane.into(), phase: Phase::Prevote, batch: [0xBB; 50] };
        let votes = m.sign(&[other, Ballot { phase: Phase::Precommit, ..other }]);
        let all: Vec<u32> = (0..1 << self.com.bits).collect();
        let leak = m.leak(&b.lane, &all).unwrap();
        for v in votes {
            self.send(PeerId::Committee(i), SEQ, WireMsg::CastVote { vote_wire_hex: hex::encode(encode_vote(&v)) });
        }
        let release_wire_hex = Some(hex::encode(solana_squared_node::wire::encode_ticket_release(&leak).unwrap()));
        self.send(PeerId::Committee(i), SEQ, WireMsg::TicketReleaseReply { member: i, seq: b.lane.seq, round: b.lane.round, release_wire_hex, slot_key_hex: None, signature_hex: None, flow_share_hex: None, flow_proof_hex: None, tickets_hex: None, seal_vote_hex: None });
    }

    /// Let `ms` pass.
    fn run(&mut self, ms: u64) {
        let end = self.now + ms;
        while self.now < end {
            let tick = (self.now / TICK + 1) * TICK;
            while let Some(e) = self.queue.first_entry().filter(|e| e.key().0 <= tick) {
                let ((when, _), e) = e.remove_entry();
                self.now = self.now.max(when);
                match e {
                    Event::Packet { from, to, msg } => {
                        if let PeerId::Committee(i) = to {
                            if self.corrupt.contains_key(&i) {
                                self.cheat(i, &msg);
                            }
                        }
                        self.hands.get_mut(&to).into_iter().for_each(|h| h.hears(&msg));
                        self.feed(to, NodeIn::Net { from, msg });
                    }
                    Event::Proved { by, output } => self.feed(by, NodeIn::ProverCompleted(output)),
                    Event::Up(p) if self.nodes[&p].is_none() && !self.leaves.contains(&p) => self.up(p),
                    Event::Up(_) => {}
                    Event::Down(p, torn, ms) => self.falls(p, torn, ms),
                    Event::Lands(p, a, answered) => self.lands(p, &a, answered),
                    Event::Keys(p, keys) => self.feed(p, NodeIn::KeysMade(keys)),
                    Event::Checked(p, id, jobs) => {
                        jobs.run();
                        self.feed(p, NodeIn::Checked { id });
                    }
                }
            }
            self.now = tick;
            if self.now % SLOT == 0 {
                self.l1.warp_slots(1).unwrap();
            }
            self.weather.look(self.l1.observe_vault().unwrap());
            for p in self.nodes.keys().copied().collect::<Vec<_>>() {
                let l1 = self.seen(p);
                let l1_slot = l1.slot;
                if self.now % SLOT == 0 {
                    self.feed(p, NodeIn::L1Observed(l1));
                }
                self.feed(p, NodeIn::Tick { now_ms: self.weather.clock(p, self.now), l1_slot });
            }
        }
    }

    fn until(&mut self, what: &str, most: u64, done: impl Fn(&Self) -> bool) {
        let end = self.now + most;
        while !done(self) {
            assert!(self.now < end, "{what}: not in {most} ms; L1 is at {}, the sequencer says {:?}", self.vault().seq, self.sequencer().map(|s| s.status()));
            self.run(TICK);
        }
    }

    fn vault(&self) -> L1VaultSnapshot {
        self.l1.observe_vault().unwrap()
    }

    fn sequencer(&self) -> Option<&NodeCore> {
        self.nodes[&SEQ].as_ref()
    }

    fn status(&self, key: &str) -> Option<u64> {
        self.sequencer()?.status()[key].as_u64()
    }

    /// The number of the batch that is open: nothing is with the committee, and the state before it is known.
    fn open(&self) -> Option<u64> {
        let s = self.sequencer()?;
        let head = s.head()?.seq;
        (self.status("next_seq") == Some(head) && s.status()["tickets"].is_array() || head == 0).then_some(head)
    }

    fn ask(&mut self, to: PeerId, req: RpcRequest) -> u64 {
        self.asked += 1;
        let id = self.asked;
        self.feed(to, NodeIn::ClientRpc { req_id: id, req });
        id
    }

    fn submit(&mut self, action: MempoolAction) -> u64 {
        self.ask(SEQ, RpcRequest::SubmitAction { action })
    }

    fn receipt(&self, id: u64) -> Option<PreconfReceipt> {
        self.replies.get(&id).map(|r| serde_json::from_value(r.clone().unwrap()).unwrap())
    }

    fn account(&self, u: &SigningKey) -> VkAccount {
        self.account_at(&key_of(&address(u)))
    }

    fn account_at(&self, at: &Root) -> VkAccount {
        self.sequencer().unwrap().head().unwrap().ledger.get(at).unwrap().as_vk().unwrap().clone()
    }

    fn slot(&self) -> u64 {
        self.sequencer().unwrap().head().unwrap().ledger.slot + 1
    }

    fn inst(&self) -> Root {
        self.sequencer().unwrap().env().inst
    }

    // --- Users ---

    /// `u` sends `lamports` to `to` on L1, signed for the open batch and its account `later` updates from now.
    fn pay(&self, u: &SigningKey, to: [u8; 32], lamports: u64, later: u64) -> MempoolAction {
        self.pay_in(self.slot(), u, to, lamports, later)
    }

    /// The same, signed for the ledger's slot `slot`.
    fn pay_in(&self, slot: u64, u: &SigningKey, to: [u8; 32], lamports: u64, later: u64) -> MempoolAction {
        self.pay_with(slot, u, to, lamports, later, 0)
    }

    /// The same, with a fee.
    fn pay_with(&self, slot: u64, u: &SigningKey, to: [u8; 32], lamports: u64, later: u64, fee: u64) -> MempoolAction {
        let (key, salt) = (key_of(&address(u)), [self.now, lamports, u64::from(address(u)[0]), 9]);
        let exits = vec![Crossing::value(key_of(&to), lamports)];
        let claim = Claim::Leg {
            tx: tx_of(&salt, &exits, std::iter::once(key)),
            key,
            commitment: PLAIN,
            moves: Moves::lamports(-((lamports + fee) as i64)),
            before: PLAIN,
            vk: vk_of(&VkDesc::Signer(address(u))),
            nonce: self.account(u).nonce + later,
            slot,
        };
        MempoolAction::TransferOrExit {
            salt,
            from: key,
            from_new_commitment: PLAIN,
            to: None,
            to_new_commitment: None,
            to_new_vk: None,
            exit_recipient_hex: Some(hex::encode(to)),
            lamports,
            asset: 0,
            token_amount: 0,
            fee,
            auth_hex: hex::encode(u.sign(&wide(&claim.digest(&self.inst()).unwrap())).to_bytes()),
            signer_pubkey_hex: Some(hex::encode(address(u))),
        }
    }

    /// An order of `u`'s one-time keys with the pool whose orders a batch's proof takes in. The account begins with tokens alone, so it sells, without a fee, until a sale has paid it.
    fn trade(&self, u: &SigningKey, sell: bool, amount: u64) -> MempoolAction {
        let p = self.sequencer().unwrap().env().pool.clone().unwrap().proved.unwrap();
        let ((keys, at), last) = (trader(u), self.slot() + 50);
        let v = self.account_at(&at);
        let paid = net(&v.port, 0) >= i128::from(amount) + 1_000;
        let (sell, fee) = (sell || !paid, if paid { 1_000 } else { 0 });
        let order = orders::Order { market: p.at, asset: p.key.asset, sell, amount, least: 1, fee, last };
        let signature = keys.sign(v.nonce, &order.said(&self.inst(), &at, v.nonce)).unwrap();
        MempoolAction::FissionOrder {
            owner_key: at,
            signer_pubkey_hex: String::new(),
            sell,
            amount,
            least: 1,
            fee,
            until: last,
            signature_hex: hex::encode(signature.to_bytes()),
        }
    }

    fn reserve(&mut self, u: &SigningKey) -> u64 {
        let seq = self.status("reservation_seq").unwrap();
        let m = Reservation::message(&self.c.manifest.vault_address().unwrap(), seq, &address(u));
        let a = MempoolAction::ReserveBlindTicket { payer_hex: hex::encode(address(u)), signature_hex: hex::encode(u.sign(&m).to_bytes()) };
        self.submit(a)
    }

    /// `plain`, sealed to the ticket with the keys the sequencer gathered, and paid for.
    fn seal(&self, u: &SigningKey, lane: Lane, ticket: u32, keys: &Value, plain: &[u8]) -> SealedOrder {
        let keys: Vec<PublishedTicketKey> =
            keys["keys"].as_array().unwrap().iter().map(|k| decode_ticket_key(&hex::decode(k.as_str().unwrap()).unwrap()).unwrap()).collect();
        let me = address(u);
        let ciphertext = seal(&self.com.access(&lane, ticket, &keys).unwrap(), &lane, &me, plain).unwrap();
        let (bits, tip) = (transfer_bits(1, 1), 10);
        let prices = &self.sequencer().unwrap().status()["prices"];
        let p = |k: &str| prices[k].as_u64().unwrap();
        let lamports = blind_fee(&Prices { byte: p("byte"), bit: p("bit"), margin: p("margin") }, ciphertext.len(), bits, tip).unwrap();
        let fee = blind_fee_message(&self.inst(), key_of(&me), &me, &PLAIN, self.account(u).nonce, self.slot(), &ciphertext, lamports);
        let mut o = SealedOrder { ticket, payer: me, ciphertext, bits, tip, fee_signature: u.sign(&fee).to_bytes(), fee, void: None, signature: [0; 64] };
        o.signature = u.sign(&o.digest(&lane)).to_bytes();
        o
    }

    fn order_action(lane: &Lane, o: &SealedOrder) -> MempoolAction {
        let mut w = solana_squared_node::wire::BinWriter::new();
        solana_squared_node::wire::write_sealed_order(&mut w, o);
        MempoolAction::SubmitBlindOrder { lane_hex: hex::encode(lane.bytes()), order_wire_hex: hex::encode(w.finish()) }
    }

    /// The members' keys of a ticket, asked for until there is an answer: a sequencer that goes down forgets who asked, and a key can be lost on its way. None when the batch was made meanwhile.
    fn keys(&mut self, seq: u64, ticket: u32) -> Option<Value> {
        loop {
            self.until("a sequencer with a draft", 60_000, |s| s.open().is_some());
            if self.open() > Some(seq) {
                return None;
            }
            let id = self.ask(SEQ, RpcRequest::GetTicketKeys { seq, round: 0, ticket });
            for _ in 0..60 {
                if let Some(Ok(keys)) = self.replies.get(&id) {
                    return Some(keys.clone());
                }
                self.run(TICK);
                if self.replies.get(&id).is_some_and(|r| r.is_err()) {
                    break;
                }
            }
        }
    }

    /// The light client's last batch passes the wallet's own verifier.
    fn wallet_check(&mut self) -> u64 {
        let id = self.ask(PeerId::LightClient(0), RpcRequest::GetDeskState);
        let v = self.replies[&id].clone().unwrap();
        let package = hex::decode(v["light"].as_str().unwrap()).unwrap();
        let checked = light::verify(&self.c.manifest.handoff().unwrap().to_bytes(), &package).unwrap();
        assert_eq!(hex::encode(checked.post_state.0), v["commitment"].as_str().unwrap());
        assert_eq!(v["batches"].as_str().unwrap(), (checked.seq.0 + 1).to_string());
        checked.seq.0
    }
}

/// A price of `$DREGG` at which the operator's bond is worth `lamports`.
fn worth(c: &Cluster, lamports: u64) -> RiskToml {
    let price = u64::try_from(u128::from(lamports) * 1_000_000_000 / u128::from(c.manifest.min_bond)).unwrap();
    RiskToml { audit_bps: 10_000, price, haircut_bps: 0 }
}

fn recipient(n: u8) -> [u8; 32] {
    [n; 32]
}

// --- A partition around a lock ---

/// A quorum locks batch A in round 0 and hands out its seeds, but no precommit reaches the sequencer. Its rounds go by, and each has
/// batch A again; nothing else is locked or opened. The order that was left out stays shut, and who cheated is known.
#[test]
fn lock_across_partition_carries_batch_a_general_t_n() {
    for (n, f) in [(4, 1), (7, 2)] {
        partition(n, f);
    }
}

fn partition(n: u32, f: u32) {
    let c = cluster((n, f), |_| ());
    let mut s = Sim::new(&c, 1, f, None);
    let (q, t) = (s.com.roster.quorum as usize, s.com.threshold);
    assert_eq!((q, t), if n == 4 { (3, 2) } else { (5, 3) });
    let (alice, bob) = (user(0), user(1));
    let tickets = [s.reserve(&alice), s.reserve(&bob)].map(|id| s.replies[&id].clone().unwrap());
    assert_eq!(tickets.each_ref().map(|t| (t["seq"].as_u64(), t["ticket"].as_u64())), [(Some(1), Some(0)), (Some(1), Some(1))]);
    s.until("batch 0", 30_000, |s| s.open() == Some(1));

    // Two orders are sealed to round 0 of batch 1, and one of them comes too late.
    let lane = s.com.lane(1, 0);
    let keys = [0, 1].map(|ticket| s.keys(1, ticket).expect("batch 1 is not made"));
    let inner = |s: &Sim, u: &SigningKey, to: u8| blind_payload(&s.pay(u, recipient(to), 3 * SOL, 1));
    let first = s.seal(&alice, lane, 0, &keys[0], &inner(&s, &alice, 0xA1));
    let second = s.seal(&bob, lane, 1, &keys[1], &inner(&s, &bob, 0xB1));
    // No precommit gets to the sequencer from here on, though all it sends gets out.
    s.cuts.push(Box::new(|from, to, m| {
        let WireMsg::CastVote { vote_wire_hex } = m else { return false };
        matches!(from, PeerId::Committee(_)) && to == SEQ && decode_vote(&hex::decode(vote_wire_hex).unwrap()).unwrap().ballot.phase == Phase::Precommit
    }));
    let paid = s.submit(Sim::order_action(&lane, &first));
    s.until("a proposal", 10_000, |s| s.audit.proposals.contains_key(&(1, 0)));
    let late = s.submit(Sim::order_action(&lane, &second));
    let a = s.audit.proposals[&(1, 0)].clone();
    let root = a.root();
    assert_eq!(a.tickets(), [0]);
    let precommits = |s: &Sim| -> Vec<Vote> {
        s.audit.votes.iter().filter(|v| v.ballot.phase == Phase::Precommit && v.ballot.batch == root && v.ballot.lane.round == 0).cloned().collect()
    };
    s.until("a quorum's precommits", 10_000, |s| precommits(s).iter().map(|v| v.signed.member).collect::<BTreeSet<_>>().len() >= q);

    // Somebody else has the votes. The lock is as good in its hands: a quorum gives it the seeds of batch A.
    let lock = Certificate::gather(&s.com, Ballot { lane: lane.into(), phase: Phase::Precommit, batch: root }, &precommits(&s)).unwrap();
    let ask = WireMsg::RequestTicketRelease { batch_wire_hex: hex::encode(encode_blind_batch(&a)), lock_cert_hex: hex::encode(encode_blind_cert(&lock).unwrap()), public_hex: None };
    let honest = n - f;
    for i in 0..q as u32 {
        s.feed(PeerId::Committee(i), NodeIn::Net { from: PeerId::Prover(1), msg: ask.clone() });
    }
    let given: BTreeMap<u32, TicketRelease> = s.audit.releases.iter().filter(|r| r.0 < honest && r.1 == 1).map(|r| (r.0, r.2.clone())).collect();
    assert_eq!(given.len(), q);
    assert!(given.values().all(|r| r.covers(0) && !r.covers(1)));

    // The rounds go by. A batch B with the certificate of nothing gets no vote of an honest member in any.
    s.until("round 2", 20_000, |s| s.audit.proposals.contains_key(&(1, 2)));
    let (b, open) = BlindBatch::new(s.com.lane(1, 2), a.prev, 0, vec![], vec![], [9; 50]).unwrap();
    let rival = WireMsg::ProposeBlind {
        lane_hex: hex::encode(b.lane.bytes()),
        batch_wire_hex: hex::encode(encode_blind_batch(&b)),
        availability_wire_hex: hex::encode(solana_squared_node::wire::encode_availability(&open)),
        valid_polka_hex: None,
        public_hex: None,
    };
    for i in 0..honest {
        s.feed(PeerId::Committee(i), NodeIn::Net { from: SEQ, msg: rival.clone() });
    }
    assert!(s.audit.votes.iter().all(|v| v.ballot.batch != b.root()));
    assert!(s.audit.locks.iter().all(|l| l.0.lane.seq != 1), "the sequencer has no lock");
    assert_eq!(s.vault().seq, 1);

    s.cuts.clear();
    s.until("batch 1 on L1", 60_000, |s| s.vault().seq >= 2);
    let rounds: Vec<u8> = s.audit.proposals.iter().filter(|(k, p)| k.0 == 1 && p.root() == root).map(|(k, _)| k.1).collect();
    assert!(rounds.len() >= 3 && s.audit.proposals.iter().all(|(k, p)| k.0 != 1 || p.root() == root), "{rounds:?}");
    let at_one: Vec<_> = s.audit.locks.iter().filter(|l| l.0.lane.seq == 1).collect();
    assert!(at_one.len() == 1 && at_one[0].0.root() == root);

    // Alice's order ran: its exit is in the ledger's vault, and her account moved twice, for the fee and for the transfer. Bob's did not.
    assert!(s.receipt(paid).unwrap().seq == 1);
    assert!(s.replies[&late].is_err());
    let (now_a, now_b) = (s.account(&alice), s.account(&bob));
    assert_eq!((now_a.nonce, now_b.nonce), (2, 0));
    assert!(net(&now_a.port, 0) < i128::from(97 * SOL) && net(&now_b.port, 0) == i128::from(100 * SOL));

    // Nobody can open Bob's: the corrupt members' seeds are too few, and what the honest gave does not reach it.
    let (alone, _) = BlindBatch::new(lane, a.prev, 0, vec![second], vec![], [0; 50]).unwrap();
    let leaks: Vec<TicketRelease> = s.corrupt.values().map(|m| m.leak(&lane, &[1]).unwrap()).collect();
    let mut all: Vec<TicketRelease> = s.audit.releases.iter().filter(|r| r.1 == 1).map(|r| r.2.clone()).collect();
    all.extend(leaks.iter().cloned());
    let bobs: Vec<PublishedTicketKey> =
        keys[1]["keys"].as_array().unwrap().iter().map(|k| decode_ticket_key(&hex::decode(k.as_str().unwrap()).unwrap()).unwrap()).collect();
    assert!(s.com.open(&alone, &|_| Ok(bobs.clone()), &all).is_err());
    assert!(s.audit.releases.iter().filter(|r| r.0 < honest).all(|r| !(r.1 == 1 && r.2.covers(1))));

    // Every cheater is convicted twice over, and nobody else.
    let cheats: BTreeSet<u32> = (honest..n).collect();
    assert_eq!(s.audit.double_voters(&s.com), cheats);
    assert_eq!(s.audit.leakers(&s.com, 4), cheats);
    for l in &leaks {
        assert!(s.com.convicts_opening(&at_one[0].1, &a, &l.opening(1).unwrap()));
    }
    s.audit.honest_are_clean(&s.com, f, c.manifest.ticket_bits);
    assert!(s.alerts.iter().any(|a| a.0 == SEQ && a.1 == "committee_double_vote"));
    s.until("the light client", 20_000, |s| s.nodes[&PeerId::LightClient(0)].as_ref().unwrap().view().is_some_and(|v| v.header.seq >= 1));
    assert!(s.wallet_check() >= 1);
    println!("n = {n}, f = {f}: batch A in rounds {rounds:?}, {} votes, {} releases, {} ms", s.audit.votes.len(), s.audit.releases.len(), s.now);
}

// --- Crashes ---

/// Every seed takes the sequencer and members down in the middle of what they sign, on a network that loses, doubles and reorders. They come
/// back from their logs, some with a torn write at the end, and never contradict what they sent. Every batch settles.
#[test]
fn crash_and_wal_restart_mid_round_55_seeds_zero_honest_equivocations() {
    let c = cluster((4, 1), |_| ());
    let next = std::sync::atomic::AtomicU64::new(0);
    let only = std::env::var("CHAOS_SEED").ok().map(|s| s.parse::<u64>().unwrap());
    let totals = std::sync::Mutex::new((0usize, 0usize, 0usize, BTreeMap::<String, usize>::new(), 0usize));
    std::thread::scope(|sc| {
        for _ in 0..if only.is_some() { 1 } else { 8 } {
            sc.spawn(|| {
                loop {
                    let seed = only.unwrap_or_else(|| next.fetch_add(1, std::sync::atomic::Ordering::Relaxed));
                    if seed >= 55 {
                        return;
                    }
                    let (crashes, torn, batches, blind) = crashes(&c, seed);
                    let mut t = totals.lock().unwrap();
                    (t.0, t.1, t.2, t.4) = (t.0 + crashes.len(), t.1 + torn, t.2 + batches, t.4 + blind);
                    for (p, at) in crashes {
                        let who = if p == SEQ { "sequencer" } else { "member" };
                        *t.3.entry(format!("{who} at {at:?}")).or_default() += 1;
                    }
                    if only.is_some() {
                        return;
                    }
                }
            });
        }
    });
    let (crashes, torn, batches, kinds, blind) = totals.into_inner().unwrap();
    println!("{crashes} crashes, {torn} with a torn frame, {batches} batches settled, {blind} blind orders opened: {kinds:?}");
    if only.is_none() {
        assert!(torn >= 15 && crashes >= 110 && blind >= 55, "the script does too little");
        for at in ["sequencer at Propose", "sequencer at Promise", "member at Prevote", "member at Precommit", "member at Release", "member at Header"] {
            assert!(kinds.contains_key(at), "nobody crashed: {at}");
        }
    }
}

fn crashes(c: &Arc<Cluster>, seed: u64) -> (Vec<(PeerId, Moment)>, usize, usize, usize) {
    let mut s = Sim::new(c, seed, 1, Some(worth(c, 1_000 * SOL)));
    s.faults = Faults { delay: 150, drop: 8, double: 15 };
    // The corrupt member's node is up: with it down too, an honest one that crashes would leave no quorum until it is back.
    let mut torn = 0;
    let moments = [Moment::Prevote, Moment::Precommit, Moment::Release, Moment::Header];
    for i in 0..4 {
        let sequencer = i < 2;
        let at = if sequencer { [Moment::Propose, Moment::Promise][i] } else { moments[(seed as usize + i) % 4] };
        let who = if sequencer { SEQ } else { PeerId::Committee(s.rng.below(3) as u32) };
        let (silent, tears, down) = (s.rng.percent(50), s.rng.percent(50), 100 + s.rng.below(900));
        torn += usize::from(tears);
        s.crashes.push(Crash { who, at, silent, torn: tears, down, with: vec![] });
    }
    let mut paid = Vec::new();
    for round in 0..3usize {
        // A batch with a payment in it, and with a blind order from its second on.
        s.until("a sequencer with a draft", 120_000, |s| s.open().is_some());
        let (u, v) = (user(3 * round), user(3 * round + 1));
        let ticket = s.reserve(&v);
        let to = recipient(0x20 + round as u8);
        let (before, want) = (s.account(&u).nonce, SOL + seed);
        // A client whose sequencer went down asks again; one whose payment is in the ledger does not.
        let mut id = None;
        let end = s.now + 240_000;
        while s.sequencer().is_none() || s.account(&u).nonce == before {
            assert!(s.now < end, "seed {seed}: a payment never ran: {:?}", s.sequencer().map(|s| s.status()));
            if s.open().is_some() && id.is_none_or(|i| s.replies.get(&i).is_some_and(|r| r.is_err()) || s.now % 2_000 == 0) {
                let a = s.pay(&u, to, want, 0);
                id = Some(s.submit(a));
            }
            s.run(TICK);
        }
        paid.push((u, before));
        // The ticket, if the reservation got into the batch that is before the open one.
        if let (Some(Ok(r)), Some(open)) = (s.replies.get(&ticket).cloned(), s.open()) {
            let mine = hex::encode(address(&v));
            let holds = s.sequencer().unwrap().status()["tickets"].as_array().is_some_and(|l| l.first().is_some_and(|x| x.as_str() == Some(&mine)));
            if r["seq"].as_u64() == Some(open) && holds {
                if let Some(keys) = s.keys(open, 0).filter(|_| s.open() == Some(open)) {
                    let lane = s.com.lane(open, 0);
                    let o = s.seal(&v, lane, 0, &keys, &blind_payload(&s.pay(&v, recipient(0x30), SOL, 1)));
                    s.submit(Sim::order_action(&lane, &o));
                }
            }
        }
    }
    s.until("all batches on L1", 240_000, |s| s.crashes.is_empty() && s.open().is_some_and(|o| s.vault().seq == o && o >= 3) || (s.now > 200_000 && s.vault().seq >= 3));
    for (u, before) in &paid {
        assert_eq!(s.account(u).nonce, before + 1, "seed {seed}: a payment ran twice, or not at all");
    }
    s.audit.honest_are_clean(&s.com, 1, c.manifest.ticket_bits);
    assert!(s.acts.iter().all(|a| !a.1.starts_with("slash")), "seed {seed}: {:?}", s.acts);
    let v = s.vault();
    assert!(!v.convicted && v.bonded == c.manifest.min_bond);
    assert_eq!(s.sequencer().unwrap().head().unwrap().ledger.commitment()[..], v.state[..], "seed {seed}");
    // Bob's evidence: had anybody honest contradicted itself, these would convict. The corrupt member they do.
    assert_eq!(s.audit.double_voters(&s.com), BTreeSet::from([3]));
    let done = s.crashed.iter().map(|x| (x.0, x.1)).collect::<Vec<_>>();
    let torn = torn.saturating_sub(s.crashes.iter().filter(|x| x.torn).count());
    println!("seed {seed}: {} batches in {} ms, crashes {done:?}", v.seq, s.now);
    let blind = s.audit.locks.iter().map(|l| l.0.orders.len()).sum();
    (done, torn, v.seq as usize, blind)
}

// --- What the operator settles for nothing ---

/// Somebody deposits a lamport twice a second for a minute. The operator settles what its purse has and no more, and everybody's lamports arrive all the same. With the purse empty, who pays for the
/// settling has a batch at once.
#[test]
fn a_lamport_at_a_time_spends_no_more_than_the_purse() {
    let c = cluster((4, 1), |_| ());
    let terms = PurseToml { burst: 2, every_ms: 6_000, settle_lamports: 1_000_000 };
    let mut s = Sim::with_purse(&c, 7, 0, None, Some(terms));
    let victim = user(3);
    s.until("the first deposits on L1", 60_000, |s| s.vault().seq >= 1 && s.vault().pending_deposits.is_empty());
    let first = s.vault().inbox;
    let held = net(&s.account(&victim).port, 0);
    let begun = s.now;
    for _ in 0..120 {
        s.l1.deposit(1, &solana_key(&address(&victim)), None).unwrap();
        s.run(500);
    }
    let made = s.vault().seq;
    assert!((8..=2 + s.now / terms.every_ms).contains(&made), "{made} batches in {} ms", s.now);
    s.until("the last lamport", 2 * terms.every_ms + 10_000, |s| s.vault().inbox == first + 120);
    assert_eq!(net(&s.account(&victim).port, 0), held + 120);
    println!("120 deposits of a lamport in {} ms: {made} batches", s.now - begun);

    // The purse is empty now, or has one batch. Requests that nobody pays for take that.
    let ready = |s: &Sim| s.sequencer().unwrap().status()["purse"]["batches"].as_u64().unwrap();
    while ready(&s) > 0 {
        let seq = s.vault().seq;
        s.l1.deposit(1, &solana_key(&address(&victim)), None).unwrap();
        s.until("a batch out of the purse", 20_000, |s| s.vault().seq > seq);
    }
    let (seq, at) = (s.vault().seq, s.now);
    s.until("the next draft", 10_000, |s| s.open() == Some(seq));
    let a = s.pay(&user(5), SETTLER, terms.settle_lamports, 0);
    let id = s.submit(a);
    s.until("a batch that is paid for", 4_000, |s| s.replies.contains_key(&id));
    assert_eq!(s.receipt(id).unwrap().seq, seq);
    assert!(s.now - at < terms.every_ms);
}

/// The purse is empty and stays so. Deposits of a lamport wait, and the vault would take no batch any more that leaves one behind for longer than its window; so they are taken when half of that is over, and
/// not before. A sequencer that is away until then takes them when it is back.
#[test]
fn an_empty_purse_does_not_stop_the_vault() {
    const WINDOW: u64 = 100;
    let c = cluster_with((4, 1), |o| o.lease_slots = WINDOW, |_| ());
    let mut s = Sim::with_purse(&c, 8, 0, None, Some(PurseToml { burst: 1, every_ms: 1_000_000_000, settle_lamports: 1_000_000 }));
    let victim = user(3);
    s.until("the first deposits on L1", 60_000, |s| s.vault().seq >= 1 && s.vault().pending_deposits.is_empty());
    for away in [false, true] {
        let first = s.vault();
        assert_eq!((first.window, s.sequencer().unwrap().status()["purse"]["batches"].as_u64()), (WINDOW, Some(0)));
        for _ in 0..6 {
            s.l1.deposit(1, &solana_key(&address(&victim)), None).unwrap();
        }
        // Each is counted from a gap after the one before, so these from later than now.
        let since = s.vault().pending_deposits[0].since;
        if away {
            s.down(SEQ, true);
        }
        s.run((since + WINDOW / 2 - 5 - s.vault().slot) * SLOT);
        assert_eq!(s.vault().seq, first.seq, "half of the window is not over");
        if away {
            s.run(20 * SLOT);
            s.up(SEQ);
        }
        s.until("a batch with nothing in the purse", 15 * SLOT + 10_000, |s| s.vault().inbox == first.inbox + 6);
        assert!(s.vault().last_settled_slot >= since + WINDOW / 2 && s.vault().last_settled_slot <= since + WINDOW);
    }
}

// --- A ledger that is longer than any message ---

// Start with one deposit so the first state predates the first snapshot. Each subsequent
// deposit advances the proof ledger by one batch, independently of any wallet signature.
fn deposit_batch(s: &mut Sim, n: usize) {
    let seq = s.vault().seq;
    s.l1.deposit(1_000, &solana_key(&address(&user(n))), None).unwrap();
    s.until("a deposit batch", 60_000, |s| s.vault().seq > seq && s.vault().pending_deposits.is_empty());
    assert_eq!(s.vault().seq, seq + 1);
}

/// The state is longer than the 64 MiB that a peer takes in one message, and no message is longer than two of its parts: batches settle, a member that was away goes on where it left off and signs, and a
/// light client that begins with nothing has the ledger. The member goes down while it takes the state, and is sent what it has not got and no more.
#[test]
fn a_state_longer_than_any_message_is_followed_and_joined() {
    const EVERY: u64 = 4;
    let c = cluster((4, 1), |m| m.whole_every = EVERY.try_into().unwrap());
    let scratch = tempfile::tempdir().unwrap();
    let env = Env::new(&c.manifest, None, scratch.path()).unwrap();
    let mut genesis = DeskState::genesis(&env, &c.manifest).unwrap();
    // It stays until the next clearing, and there is none here.
    let passed = (0..620_000u64).map(|i| *blake3::hash(&i.to_le_bytes()).as_bytes()).collect();
    genesis.cleared = Some(Cleared { seq: 0, sell: false, amount: 0, paid: 0, fee: 0, rate: [0; 4], filled: 0, passed, left_out: vec![], flow_curve: None });
    let bytes = genesis.to_bytes().len();
    assert!(bytes > 64 << 20, "{bytes} bytes");
    let parts = bytes.div_ceil(PART);

    let mut s = Sim::from_state(&c, 11, 0, None, None, Some(genesis), 1);
    s.limit = Some(2 * PART + (1 << 18));
    let (member, light) = (PeerId::Committee(3), PeerId::LightClient(0));
    s.down(member, false);
    s.down(light, false);
    std::fs::remove_dir_all(s.wal(light)).unwrap();
    s.until("the deposits", 60_000, |s| s.vault().seq >= 1 && s.vault().pending_deposits.is_empty());
    // So many that nobody has the scripts of the first ones any more.
    let mut n = 0;
    while s.vault().seq < 3 * EVERY + 1 {
        deposit_batch(&mut s, n);
        n += 1;
    }

    let at = |s: &Sim, p: PeerId| s.nodes[&p].as_ref().and_then(|n| n.view().map(|v| (v.state.seq, v.state.ledger.commitment())));
    let came = |s: &Sim, p: PeerId| s.parts.get(&p).map_or(0, Vec::len);
    s.up(light);
    s.up(member);
    s.until("some parts of the state", 60_000, |s| came(s, member) >= parts / 3);
    // Until it has the ledger it does not answer out of the one of the genesis, by which nobody has an account or a note.
    assert!(at(&s, light).is_none());
    let account_key = panzk_zkvm::solana_squared::step::claims::key_of(&recipient(0));
    for of in [RpcRequest::GetDeskState, RpcRequest::GetAccountLightProof { account_key }, RpcRequest::GetNoteHistory { had: [0; 3] }] {
        let id = s.ask(light, of);
        assert!(matches!(&s.replies[&id], Err(e) if e.starts_with("it does not have the state of this ledger yet")));
    }
    s.down(member, false);
    s.run(1_000);
    s.up(member);
    let there = |s: &Sim| s.sequencer().and_then(NodeCore::view).map(|v| (v.state.seq, v.state.ledger.commitment()));
    for p in [light, member] {
        s.until("the state", 120_000, |s| at(s, p).is_some() && at(s, p) == there(s));
        assert!(came(&s, p) >= parts, "{} parts of {parts} for {p:?}: it was not taken whole", came(&s, p));
        assert!(came(&s, p) <= parts + 24, "{} parts of {parts} for {p:?}", came(&s, p));
    }
    assert_eq!(s.wallet_check() + 1, there(&s).unwrap().0);

    // Without another one's signature there is no quorum but with the member that was away.
    s.down(PeerId::Committee(0), false);
    let before = s.vault().seq;
    deposit_batch(&mut s, n);
    assert!(s.vault().seq > before);
    s.until("the light client", 60_000, |s| at(s, light) == there(s));
    println!("a state of {bytes} bytes in {parts} parts; {} and {} parts sent", came(&s, light), came(&s, member));
}

/// A member comes back while batches go on, and nobody has the script of the next one it lacks any more. The batch whose state the others offer it was published while it was here, so it has that batch and
/// not the state, and takes the state all the same.
#[test]
fn a_member_takes_the_state_after_a_batch_that_it_has() {
    const EVERY: u64 = 4;
    let c = proof_cluster(|m| m.whole_every = EVERY.try_into().unwrap());
    let mut s = Sim::from_state(&c, 12, 0, None, None, None, 1);
    let member = PeerId::Committee(3);
    let at = |s: &Sim, p: PeerId| s.nodes[&p].as_ref().and_then(|n| n.view().map(|v| (v.state.seq, v.state.ledger.commitment())));
    s.until("the deposits", 60_000, |s| s.vault().seq >= 1 && s.vault().pending_deposits.is_empty() && at(s, member).is_some_and(|v| v.0 == s.vault().seq));
    let lacks = s.vault().seq;
    assert!(lacks < EVERY, "the member has a state that the others keep");
    s.down(member, false);
    let mut n = 0;
    while s.vault().seq < EVERY + 1 {
        deposit_batch(&mut s, n);
        n += 1;
    }
    // Published batches reach it, and nothing that it asks for.
    s.up(member);
    s.cuts.push(Box::new(move |from, _, m| from == member && matches!(m, WireMsg::SampleDa { .. } | WireMsg::FetchWhole { .. })));
    while s.vault().seq < 2 * EVERY + 1 {
        deposit_batch(&mut s, n);
        n += 1;
    }
    s.run(1_000);
    assert_eq!(at(&s, member).map_or(0, |v| v.0), lacks);
    assert!(s.vault().seq - lacks <= 2 * EVERY, "it asks for the next batch first");
    // The sequencer keeps its last 64 batches with their scripts, and the member lacks an older one.
    s.cuts.clear();
    s.cuts.push(Box::new(move |from, to, m| (from, to) == (SEQ, member) && matches!(m, WireMsg::PublishDaStrip { .. })));
    let there = |s: &Sim| s.sequencer().and_then(NodeCore::view).map(|v| (v.state.seq, v.state.ledger.commitment()));
    s.until("the state", 30_000, |s| at(s, member).is_some() && at(s, member) == there(s));
    assert!(s.parts.contains_key(&member), "it was not taken whole");
}

// --- One committee after another ---

/// Epochs of three batches, then of four, on a network that loses, doubles and reorders. A member is away for the first hand-over, and its late keys make the quorum of the second; the sequencer goes down
/// at the end of an epoch; and then everybody does. No batch is lost, each is of the epoch of its number, and an order sealed to a later epoch's keys opens.
#[test]
fn committees_hand_over_on_a_bad_network() {
    let c = cluster_with((4, 1), |o| (o.first_epoch, o.max_seqs) = (Some(3), 4), |_| ());
    let only = std::env::var("CHAOS_SEED").ok().map(|s| s.parse::<u64>().unwrap());
    for seed in (0..6).filter(|s| only.is_none_or(|o| o == *s)) {
        let mut s = Sim::new(&c, 100 + seed, 0, None);
        s.faults = Faults { delay: 100, drop: 6, double: 10 };
        let epoch = |s: &Sim| s.vault().roster.to_handoff().unwrap().epoch;
        let shares = c.manifest.shares();
        let mut sealed = None;
        for n in 0..12u64 {
            // It may have made this one by itself meanwhile, for the keys of the next tickets.
            s.until("the draft of a batch", 60_000, |s| s.open() >= Some(n));
            match n {
                1 => s.down(PeerId::Committee(3), true),
                4 => s.up(PeerId::Committee(3)),
                5 => {
                    // It has its keys, and the others know them. Then a member is gone that the quorum had until now.
                    s.until("the late member's keys", 60_000, |s| s.sequencer().is_some_and(|q| q.registered(3)));
                    s.down(PeerId::Committee(0), false);
                }
                6 => {
                    s.down(SEQ, true);
                    s.run(700);
                    s.up(SEQ);
                    s.until("the draft of a batch", 60_000, |s| s.open() >= Some(n));
                }
                8 => s.up(PeerId::Committee(0)),
                _ => {}
            }
            if let Some((lane, ticket, u)) = sealed.take() {
                // The keys of a ticket are those of whoever registered in time.
                let keys = s.keys(n, ticket).expect("the batch is not made");
                let held = s.vault().roster.to_handoff().unwrap();
                let mut com = Committee::without_keys(held, &c.manifest.member_pubkeys().unwrap(), c.manifest.ticket_bits).unwrap();
                s.sequencer().unwrap().head().unwrap().seats.of(held.epoch).for_each(|(i, r, in_time)| com.register(i, &r, in_time).unwrap());
                let lane: Lane = lane;
                let lane = Lane { epoch: held.epoch, ..lane };
                let first = std::mem::replace(&mut s.com, com);
                let o = s.seal(&u, lane, ticket, &keys, &blind_payload(&s.pay(&u, recipient(0x61), SOL, 1)));
                s.com = first;
                let id = s.submit(Sim::order_action(&lane, &o));
                s.until("the sealed order's receipt", 60_000, |s| s.replies.contains_key(&id));
                assert_eq!(s.account(&u).nonce, 2, "it paid its fee, and ran");
            } else {
                let u = user(n as usize);
                let id = if n == 8 { Some(s.reserve(&user(20))) } else { None };
                let end = s.now + 120_000;
                while s.sequencer().and_then(|q| q.head()).is_none_or(|h| h.seq <= n) {
                    assert!(s.now < end, "seed {seed}: batch {n} is not made: {:#?}", s.nodes.values().flatten().map(|n| n.status()).collect::<Vec<_>>());
                    if s.open() == Some(n) && s.now % 1_000 == 0 {
                        let a = s.pay(&u, recipient(0x60), SOL, 0);
                        s.submit(a);
                    }
                    s.run(TICK);
                }
                if let Some(id) = id {
                    s.until("the reservation", 60_000, |s| s.replies.contains_key(&id));
                    let r = s.replies[&id].clone().unwrap();
                    assert_eq!(r["seq"], 9);
                    sealed = Some((s.com.lane(9, 0), r["ticket"].as_u64().unwrap() as u32, user(20)));
                }
            }
            s.until("the batch on L1", 120_000, |s| s.vault().seq > n);
            assert!(epoch(&s) <= shares.epoch_of(s.vault().seq), "L1 has the entry of an epoch that has not begun");
            if n == 9 {
                for p in s.nodes.keys().copied().collect::<Vec<_>>() {
                    s.down(p, false);
                }
                for p in s.nodes.keys().copied().collect::<Vec<_>>() {
                    s.up(p);
                }
            }
        }
        s.until("the last hand-over", 60_000, |s| epoch(s) == 3);
        let v = s.vault();
        assert_eq!(s.sequencer().unwrap().head().unwrap().ledger.commitment()[..], v.state[..], "seed {seed}");
        // Every header that a member signed was of its number's epoch, and no number has two.
        for ((m, seq), h) in &s.audit.headers {
            assert_eq!(h.len(), 1, "member {m} signed two headers of {seq}");
            let h = Header::from_bytes(h.first().unwrap()[..].try_into().unwrap());
            assert_eq!((h.seq, h.epoch), (*seq, shares.epoch_of(*seq)));
        }
        let mut votes = BTreeMap::new();
        for v in &s.audit.votes {
            let was = votes.insert((v.ballot.lane, v.ballot.phase, v.signed.member), v.ballot.batch);
            assert!(was.is_none_or(|b| b == v.ballot.batch), "a member voted twice");
        }
        s.until("the light client", 60_000, |s| s.nodes[&PeerId::LightClient(0)].as_ref().unwrap().view().is_some_and(|v| v.header.seq == 11));
        assert_eq!(s.wallet_check(), 11);
        // Nobody has a secret of an epoch that is over, also not who was away when it ended.
        s.run(2_000);
        for i in 0..4 {
            let p = PeerId::Committee(i);
            assert!((1..3).all(|e| !secret_file(&s.wal(p), e).exists()) && secret_file(&s.wal(p), 3).exists(), "member {i}");
            assert!(!s.dir.path().join(format!("committee-{i}.master.key")).exists(), "member {i}");
        }
        let hands = s.acts.iter().filter(|a| a.1 == "hand over" && a.2.is_ok()).count();
        assert_eq!(hands, 3);
        println!("seed {seed}: 12 batches, 3 hand-overs, {} ms", s.now);
        assert!(s.acts.iter().all(|a| !a.1.starts_with("slash")));
    }
}

// --- The bond, a sequencer that is gone and a backup prover ---

/// With no proofs, nothing settles and the promises use the bond up: batches go on without promises, and are promised again when L1 has settled
/// the ones before. Then the sequencer and its prover are gone with a certified batch. When L1 has waited long enough for one, another prover settles it
/// with what the committee kept; and the bond stays.
#[test]
fn prover_backlog_var_backpressure_and_a_batch_whose_sequencer_is_gone() {
    let c = cluster((4, 1), |_| ());
    // The bond is worth this much; a payment is of one SOL.
    let mut s = Sim::new(&c, 3, 0, Some(worth(&c, 12 * SOL)));
    s.held.insert(PeerId::Prover(0));
    // The other prover hears nothing of the sequencer, whose batches it does not see.
    s.cuts.push(Box::new(|a, b, _| [a, b].contains(&PeerId::Prover(1)) && [a, b].contains(&SEQ)));

    let (mut asked, mut n) = (Vec::new(), 0usize);
    let ticket = {
        s.until("a first look at L1", 5_000, |s| s.open() == Some(0));
        s.reserve(&user(20))
    };
    for round in 0..5u64 {
        s.until("the next draft", 30_000, |s| s.open() == Some(round));
        if round == 1 {
            // A blind order among them.
            assert_eq!(s.replies[&ticket].clone().unwrap()["ticket"].as_u64(), Some(0));
            let (lane, keys, u) = (s.com.lane(1, 0), s.keys(1, 0).expect("batch 1 is not made"), user(20));
            let o = s.seal(&u, lane, 0, &keys, &blind_payload(&s.pay(&u, recipient(0x71), SOL, 1)));
            asked.push(s.submit(Sim::order_action(&lane, &o)));
        }
        for k in 0..4 {
            let u = user(n % 20);
            let a = if k == 3 { s.trade(&u, round % 2 == 0, SOL) } else { s.pay(&u, recipient(0x50 + k), 2 * SOL, 0) };
            asked.push(s.submit(a));
            n += 1;
        }
    }
    s.until("the last receipts", 30_000, |s| asked.iter().all(|i| s.replies.contains_key(i)));
    let got: Vec<PreconfReceipt> = asked.iter().map(|i| s.receipt(*i).unwrap()).collect();
    let promised: Vec<bool> = got.iter().map(|r| r.promised).collect();
    assert!(promised[0] && promised.iter().any(|p| !p), "{promised:?}");
    assert!(got.iter().all(|r| r.promised == r.operator_signature_hex.is_some()));
    // Batches kept coming, and L1 has none of them.
    assert!(s.open().is_some_and(|o| o >= 5) && s.vault().seq == 0);
    let standing = |s: &Sim| s.sequencer().unwrap().status()["standing"].clone();
    let at = standing(&s);
    assert_eq!((&at["seq"], &at["stuck"], &at["why"]), (&json!(0), &json!(false), &json!("no prover has proved it")));
    assert!(at["for_ms"].as_u64().unwrap() > 0);
    let last_round = &got[got.len() - 4..];
    assert!(last_round.iter().any(|r| !r.promised) && last_round.iter().all(|r| r.seq == 4));
    let (_, open) = s.sequencer().unwrap().covered().unwrap();
    assert_eq!(open, got.iter().filter(|r| r.promised).map(|r| u128::from(r.value_at_risk)).sum::<u128>());

    // The proofs come, L1 settles, and there is room for promises again.
    s.held.clear();
    for (by, output) in std::mem::take(&mut s.kept) {
        s.feed(by, NodeIn::ProverCompleted(output));
    }
    s.until("the backlog on L1", 120_000, |s| s.vault().seq >= 5);
    s.until("the bond free", 10_000, |s| s.sequencer().unwrap().covered().unwrap().1 == 0);
    s.until("nothing left to settle", 10_000, |s| standing(s).is_null());
    s.until("a draft", 10_000, |s| s.open().is_some());
    let u = user(21);
    let a = s.pay(&u, recipient(0x60), 2 * SOL, 0);
    let again = s.submit(a);
    // The sequencer is lost when it would settle this batch. Everybody has it but L1.
    s.dies_settling = true;
    s.until("the sequencer gone", 60_000, |s| s.sequencer().is_none());
    assert!(s.receipt(again).unwrap().promised);
    s.nodes.insert(PeerId::Prover(0), None);
    let v = s.vault();
    let (dregg, seq) = ((v.dregg_supply, v.bonded, v.finder_dregg), v.seq);
    assert_eq!(s.receipt(again).unwrap().seq, seq);
    let certified = s.nodes[&PeerId::LightClient(0)].as_ref().unwrap().view().map(|v| v.header);

    // For a while the batch is left to who made it. Then a prover settles it, and that the sequencer is gone costs its stake nothing.
    s.run(2_000);
    assert!(s.acts.iter().all(|a| a.1 != "rescue"));
    // It does so while the vault still takes every batch: half a lease later, where an entry of L1's queue may wait for a whole one.
    let left = s.vault().slot;
    s.l1.warp_slots(c.manifest.lease_slots / 2 + 2).unwrap();
    s.until("the batch on L1", 60_000, |s| s.vault().seq > seq);
    assert!(s.vault().last_settled_slot < left + c.manifest.lease_slots, "{} {left}", s.vault().last_settled_slot);
    s.run(30_000);
    let v = s.vault();
    assert_eq!((v.dregg_supply, v.bonded, v.finder_dregg), dregg);
    let of = |what: &str| s.acts.iter().filter(|a| a.1 == what).map(|a| (a.0, a.2.is_ok())).collect::<Vec<_>>();
    assert!(s.acts.iter().all(|a| !a.1.starts_with("slash")), "silence is no fault: {:?}", s.acts);
    assert!(of("rescue").contains(&(PeerId::Prover(1), true)), "{:?}", s.acts);
    let h: Header = s.nodes[&PeerId::LightClient(0)].as_ref().unwrap().view().map(|v| v.header).or(certified).unwrap();
    assert_eq!((h.seq, &h.post_state[..]), (seq, &v.state[..]), "L1 has the batch the committee certified");
    assert_eq!(s.wallet_check(), seq);
    s.audit.honest_are_clean(&s.com, 0, c.manifest.ticket_bits);
    println!("{} of {} requests promised; {} batches; settled without it in {} ms", promised.iter().filter(|p| **p).count(), promised.len(), v.seq, s.now);
}

// --- One promise, broken ---

/// The operator promises Alice a batch, once and to nobody else, and settles another at its number. She shows a watchtower what she has. Its
/// first slash is lost on the way to L1 and so is its second, with which it goes down. More batches settle. Back up, with nothing but its
/// log, it shows L1 the promise again, and the bond is gone. The promises that the operator kept cost it nothing.
#[test]
fn one_broken_promise_costs_the_bond_though_the_watchtower_forgets_and_l1_moves_on() {
    // What was lost is sent again a quarter of a lease later: 10 s here.
    let c = cluster_with((4, 1), |o| o.lease_slots = 100, |_| ());
    let mut s = Sim::new(&c, 7, 0, None);
    let tower = PeerId::Watchtower(0);
    let operator = load_ed25519_signing_key(c.key("operator.key")).unwrap();
    let vault = c.manifest.vault_address().unwrap();
    let promise = |seq, digest| {
        let p = Preconf { instance: vault, slot: seq + 1, seq, digest };
        (p, operator.sign(&p.to_bytes()).to_bytes())
    };
    let next = |s: &mut Sim, n: usize| {
        let (seq, u) = (s.vault().seq, user(n));
        s.until("a draft", 30_000, |s| s.open() == Some(seq));
        let a = s.pay(&u, recipient(0x40 + n as u8), SOL, 0);
        s.submit(a);
        s.until("a batch on L1", 60_000, |s| s.vault().seq > seq);
    };
    let promises = |s: &Sim| s.nodes[&tower].as_ref().map(|t| t.status()["promises"].as_u64().unwrap());
    let slashes = |s: &Sim| s.acts.iter().filter(|a| a.1.starts_with("slash")).map(|a| (a.0, a.1, a.2.is_ok())).collect::<Vec<_>>();

    // Batch 0 is as it was promised.
    s.until("a first look at L1", 5_000, |s| s.open() == Some(0));
    next(&mut s, 0);
    assert_eq!(s.audit.promises.iter().map(|p| (p.seq, p.digest)).collect::<Vec<_>>(), [(0, s.vault().settled[0])]);
    s.until("the watchtower told", 5_000, |s| promises(s) == Some(1));

    // Batch 1 is not. What the operator says of it reaches nobody but Alice.
    s.cuts.push(Box::new(|_, to, m| matches!(to, PeerId::Watchtower(_)) && matches!(m, WireMsg::PreconfGossip { .. })));
    let (p, signature) = promise(1, [0xA1; 32]);
    let told = s.ask(tower, RpcRequest::ReportPreconf {
        instance_hex: hex::encode(p.instance),
        slot: p.slot,
        seq: p.seq,
        digest_hex: hex::encode(p.digest),
        signature_hex: hex::encode(signature),
    });
    assert!(s.replies[&told].is_ok() && slashes(&s).is_empty(), "nothing is broken yet");
    let before = s.vault();
    s.lost = VecDeque::from([false, true]);
    next(&mut s, 1);
    s.until("the first slash", 5_000, |s| slashes(s).len() == 1);
    s.until("the second, a quarter of a lease later", 120_000, |s| slashes(s).len() == 2);
    assert!(s.nodes[&tower].is_none() && s.vault().bonded == before.bonded);
    next(&mut s, 2);
    next(&mut s, 3);
    let v = s.vault();
    assert!(v.seq >= 4 && v.settled[3] != v.settled[1], "the vault's last batch is another");

    // Of what was settled, no promise convicts, one ahead of L1 neither.
    let kept = (0..v.seq).map(|q| (q, v.settled[q as usize])).chain([(v.seq, [0xA1; 32])]);
    for (seq, digest) in kept {
        let e = s.finder.execute_action(&L1Action::Slash { staker: c.manifest.operator_pubkey().unwrap(), evidence: Evidence::Broken(promise(seq, digest)) }).unwrap_err();
        assert!(e.contains("InvalidAccountData"), "{e}");
    }
    assert_eq!(s.vault().bonded, before.bonded);

    s.up(tower);
    s.until("the bond taken", 5_000, |s| s.vault().bonded == 0);
    let (burnt, bounty) = (before.bonded - before.bonded / 10, before.bonded / 10);
    let v = s.vault();
    assert_eq!((v.dregg_supply, v.finder_dregg, v.convicted), (before.dregg_supply - burnt, before.finder_dregg + bounty, true));
    s.run(20_000);
    assert_eq!(slashes(&s), [false, false, true].map(|ok| (tower, "slash broken promise", ok)), "once, when it lands");
    assert!(s.alerts.iter().filter(|a| a.1 == "broken_preconf").count() == 2, "once, and once more after the restart: {:?}", s.alerts);
    s.audit.honest_are_clean(&s.com, 0, c.manifest.ticket_bits);
}

// --- Leases ---

/// Both jobs are real. Let the L1 prover advance for two leases or stop it
/// inside a proof after one. The worker still ticks and its peer still polls.
#[test]
fn a_prover_renews_only_while_its_proof_advances() {
    use solana_squared_node::{config::RoleKind, core::Task, net::run_prover_job};
    use std::cell::Cell;
    use std::rc::Rc;
    use std::time::{Duration, Instant};

    let c = proof_cluster(|_| ());
    let profile = c.manifest.bin_profile();
    // The fixture's round is 1.5s, hence a 30s initial lease. Measure real
    // work separately from the deliberate pauses on the simulation clock.
    const LEASE: u64 = 30_000;
    let prove = |by, job: &ProverJob| {
        let PeerId::Prover(id) = by else { unreachable!() };
        let start = Instant::now();
        let heard = Rc::new(Cell::new((start, Duration::ZERO, 0u64)));
        let record = heard.clone();
        let (tx, rx) = std::sync::mpsc::channel();
        let output = run_prover_job(RoleKind::Prover, job, profile, id, false, move || {
            let (last, gap, n) = record.get();
            let now = Instant::now();
            record.set((now, gap.max(now - last), n + 1));
            now - start
        }, move |event| tx.send((Instant::now(), event)).is_ok()).unwrap();
        let (last, gap, n) = heard.get();
        let gap = gap.max(last.elapsed());
        let (mut prev, mut longest, mut reports) = (start, Duration::ZERO, 0);
        for (at, event) in rx.try_iter() {
            assert!(matches!(event, NodeIn::ProverProgress { job_id } if job_id == job.id()));
            longest = longest.max(at - prev);
            prev = at;
            reports += 1;
        }
        longest = longest.max(prev.elapsed());
        println!("{by:?} job {} in {:?}, {n} pulses (max gap {gap:?}), {reports} reports (max gap {longest:?})", job.id(), start.elapsed());
        assert!(n > 0 && gap < Duration::from_millis(LEASE / 4), "silent for {gap:?} in a quarter lease");
        assert!(reports > 0 && longest < Duration::from_millis(LEASE / 4), "no report for {longest:?}");
        output
    };

    for stalled in [false, true] {
        let mut s = Sim::from_state(&c, 5, 0, None, None, None, 1);
        s.paused = Some(vec![]);
        s.until("both proofs assigned", LEASE, |s| s.paused.as_ref().unwrap().len() == 2);
        let mut jobs = std::mem::take(s.paused.as_mut().unwrap());
        let at = jobs.iter().position(|(_, j, _)| matches!(j, ProverJob::L1TransparentSpan { first_seq: 0, last_seq: 0, .. })).unwrap();
        let (original, job, _) = jobs.remove(at);
        let (spare, committee, _) = jobs.pop().unwrap();
        let PeerId::Prover(id) = original else { unreachable!() };
        assert_ne!(original, spare);
        assert!(matches!(committee, ProverJob::OffchainStepBatch { seq: 0, .. }));
        s.feed(spare, NodeIn::ProverCompleted(prove(spare, &committee)));

        let polls = Rc::new(Cell::new(0));
        let seen = polls.clone();
        let renewals = Rc::new(Cell::new(0));
        let renewed = renewals.clone();
        s.cuts.push(Box::new(move |from, to, m| {
            if from == spare && to == SEQ && matches!(m, WireMsg::PollProverJob { .. }) {
                seen.set(seen.get() + 1);
            }
            if from == original && to == SEQ && matches!(m, WireMsg::AtProverJob { .. }) {
                renewed.set(renewed.get() + 1);
            }
            false
        }));
        let start = s.now;
        let output = std::thread::scope(|scope| {
            // Rendezvous on actual reports from the daemon's job runner. Advance
            // five simulated seconds per completed step through two leases.
            let (tx, rx) = std::sync::mpsc::sync_channel(0);
            let work = &job;
            let worker = std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(scope, move || {
                let ms = Cell::new(0);
                run_prover_job(RoleKind::Prover, work, profile, id, false, move || {
                    Duration::from_millis(ms.replace((ms.get() + 5_000).min(2 * LEASE)))
                }, move |event| tx.send(event).is_ok()).unwrap()
            }).unwrap();
            for i in 0..12 {
                let report = if stalled && i >= 6 {
                    // Leave the prover blocked. A stale report cannot renew its job.
                    NodeIn::ProverProgress { job_id: committee.id() }
                } else {
                    rx.recv_timeout(Duration::from_millis(LEASE)).expect("the proof must report work within one lease")
                };
                s.feed(original, report);
                s.run(5_000);
                if i == 5 {
                    assert!(renewals.get() >= 3);
                    assert!(s.paused.as_ref().unwrap().is_empty());
                    polls.set(0);
                }
            }
            assert!(polls.get() > 0 && s.vault().seq == 0);
            assert!(if stalled { renewals.get() <= 4 } else { renewals.get() >= 7 });
            if stalled {
                s.until("the spare prover retries", LEASE / 4, |s| !s.paused.as_ref().unwrap().is_empty());
            }
            drop(rx);
            worker.join().unwrap()
        });
        let (winner, proof) = if stalled {
            let (other, retry, at) = s.paused.as_mut().unwrap().pop().unwrap();
            assert_eq!(other, spare);
            assert_eq!(serde_json::to_value(&retry).unwrap(), serde_json::to_value(&job).unwrap());
            let after = at - (start + LEASE);
            // Each worker dates a packet by its preceding tick.
            assert!((LEASE - 2 * TICK..=LEASE + LEASE / 4).contains(&after), "retry after {after} ms");
            println!("retry by {other:?} {after} simulated ms after progress stopped");
            (other, prove(other, &retry))
        } else {
            (original, output.clone())
        };
        assert!(s.paused.as_ref().unwrap().is_empty(), "unexpected second assignment");
        s.feed(winner, NodeIn::ProverCompleted(proof));
        s.until("the proof settles on L1", LEASE, |s| s.vault().seq == 1);
        let settled = s.now - start;
        if stalled {
            s.feed(original, NodeIn::ProverCompleted(output));
            s.run(1_000);
        }
        assert!(s.paused.as_ref().unwrap().is_empty());
        let accepted: Vec<_> = s.proofs.iter().filter_map(|e| match e {
            ProofEvent::Proved { by, task: Task::Alone(0) } => Some(PeerId::Prover(*by)),
            _ => None,
        }).collect();
        assert_eq!(accepted, [winner]);
        println!("stalled={stalled}, {original:?} to {winner:?}, {} renewals, {} spare polls, settled in {settled} simulated ms", renewals.get(), polls.get());
    }
}

/// Proofs that take longer than any lease, on a machine that is busy, are each made once and by one prover, who asks for no other meanwhile.
#[test]
fn a_proof_that_takes_long_is_made_once() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 5, 0, None);
    s.held.extend([PeerId::Prover(0), PeerId::Prover(1)]);
    s.until("a first look at L1", 5_000, |s| s.open() == Some(0));
    for k in 0..2 {
        s.until("a draft", 30_000, |s| s.open() == Some(k));
        let a = s.pay(&user(k as usize), recipient(0x50), SOL, 0);
        s.submit(a);
    }
    s.until("both provers at work", 30_000, |s| s.kept.len() == 2);
    s.run(200_000);
    let made: Vec<(PeerId, u64)> = s.kept.iter().map(|(p, o)| if let ProverOutput::OffchainStepBatch { seq, .. } = o { (*p, *seq) } else { panic!("a batch's proof") }).collect();
    assert_eq!(made.iter().map(|m| m.1).collect::<BTreeSet<_>>(), BTreeSet::from([0, 1]));
    assert!(made.len() == 2 && made[0].0 != made[1].0, "{made:?}");
    s.held.clear();
    for (by, output) in std::mem::take(&mut s.kept) {
        s.feed(by, NodeIn::ProverCompleted(output));
    }
    s.until("both on L1", 60_000, |s| s.vault().seq >= 2);
}

/// A prover that is gone loses its job when its lease is over, however often it asks for it before; one that sends something else than a proof
/// loses it at once. Both are passed over while others ask, and the batch goes on by the first honest one.
#[test]
fn a_prover_holds_a_job_no_longer_than_its_lease() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 5, 0, None);
    for p in [0, 1] {
        s.nodes.insert(PeerId::Prover(p), None);
    }
    let tell = |s: &mut Sim, from: PeerId, msg: WireMsg| s.nodes.get_mut(&SEQ).unwrap().as_mut().unwrap().handle(NodeIn::Net { from, msg });
    let poll = |s: &mut Sim, id: u32| match &tell(s, PeerId::Prover(id), WireMsg::PollProverJob { prover_id: id, within: None }).unwrap()[..] {
        [NodeEffect::Send { to, msg: WireMsg::ProverJobAssigned { job } }] if *to == PeerId::Prover(id) => job.clone(),
        other => panic!("{other:?}"),
    };
    let mut job = None;
    for _ in 0..600 {
        s.run(TICK);
        job = poll(&mut s, 9);
        if job.is_some() {
            break;
        }
    }
    let same = |a: &ProverJob, b: &ProverJob| serde_json::to_value(a).unwrap() == serde_json::to_value(b).unwrap();
    let (job, begun) = (job.expect("a job"), s.now);
    // As long as it says that it is at it, nobody else is given it.
    while s.now < begun + 90_000 {
        s.run(5_000);
        tell(&mut s, PeerId::Prover(9), WireMsg::AtProverJob { prover_id: 9 }).unwrap();
        assert!(!poll(&mut s, 8).is_some_and(|j| same(&j, &job)));
    }
    tell(&mut s, PeerId::Prover(6), WireMsg::AtProverJob { prover_id: 9 }).unwrap_err();
    let leased = s.now;
    // The one that has it asks again and again; the lease goes on as it was.
    while s.now < leased + 28_000 {
        s.run(1_000);
        assert!(same(&poll(&mut s, 9).unwrap(), &job));
        assert!(!poll(&mut s, 8).is_some_and(|j| same(&j, &job)));
    }
    s.run(3_000);
    assert!(!poll(&mut s, 9).is_some_and(|j| same(&j, &job)), "it had its lease");
    let output = execute_prover_job(&job, c.manifest.bin_profile(), 7, false).unwrap();
    let ProverOutput::OffchainStepBatch { job_id, seq, settled_wire_hex, .. } = &output else { panic!("a batch's proof") };
    let bent = ProverOutput::OffchainStepBatch { job_id: *job_id, prover_id: 8, seq: *seq, settled_wire_hex: settled_wire_hex[..settled_wire_hex.len() - 2].into() };
    let first = |s: &mut Sim, id: u32| poll(s, id).is_some_and(|j| same(&j, &job));
    // One that has not asked for it yet takes it, and one without a lease does not end that by sending rubbish.
    assert!(first(&mut s, 5));
    tell(&mut s, PeerId::Prover(6), WireMsg::SubmitProverOutput { output: bent.clone() }).unwrap_err();
    assert!(!first(&mut s, 7));
    // The one that has it does.
    tell(&mut s, PeerId::Prover(5), WireMsg::SubmitProverOutput { output: bent }).unwrap_err();
    assert!([5, 6, 9].iter().all(|p| !first(&mut s, *p)));
    assert!(first(&mut s, 7));
    // Nobody else speaks for a prover.
    tell(&mut s, PeerId::Prover(6), WireMsg::PollProverJob { prover_id: 7, within: None }).unwrap_err();
    tell(&mut s, PeerId::Committee(1), WireMsg::SubmitProverOutput { output: output.clone() }).unwrap_err();

    let asks = tell(&mut s, PeerId::Prover(7), WireMsg::SubmitProverOutput { output }).unwrap();
    assert!(asks.iter().any(|e| matches!(e, NodeEffect::Send { msg: WireMsg::CertifySettledBatch { .. }, .. })), "the committee is asked to sign");
}

/// One of the network's own provers takes whatever job there is, says without end that it is at it, and proves nothing. The other makes the proofs: the first batch waits until the liar has had its time, and none after it.
#[test]
fn a_prover_that_says_it_is_at_it_and_proves_nothing_holds_back_one_batch() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 5, 0, None);
    s.nodes.insert(PeerId::Prover(0), None);
    s.until("a first look at L1", 5_000, |s| s.open() == Some(0));
    let liar = |s: &mut Sim, msg| {
        let n = s.nodes.get_mut(&SEQ).unwrap().as_mut().unwrap();
        n.handle(NodeIn::Net { from: PeerId::Prover(0), msg }).unwrap()
    };
    let (mut paid, mut took, mut held) = (0, vec![], BTreeSet::new());
    let (mut at, mut waits) = (s.vault().seq, 0);
    while held.len() < 6 {
        // It asks before the honest one can.
        for e in liar(&mut s, WireMsg::PollProverJob { prover_id: 0, within: None }) {
            if let NodeEffect::Send { msg: WireMsg::ProverJobAssigned { job: Some(ProverJob::OffchainStepBatch { seq, .. }) }, .. } = e {
                held.insert(seq);
            }
        }
        liar(&mut s, WireMsg::AtProverJob { prover_id: 0 });
        if s.open().is_some_and(|k| k == paid) {
            let a = s.pay(&user(paid as usize % USERS), recipient(0x50), SOL, 0);
            s.submit(a);
            paid += 1;
        }
        s.run(TICK);
        waits += TICK;
        if s.vault().seq > at {
            took.push(waits);
            (at, waits) = (s.vault().seq, 0);
        }
        assert!(waits < 200_000 && took.len() < 100, "batch {at} is not settled in {waits} ms, and before it they took {took:?}");
    }
    println!("ms from one settlement to the next: {took:?}; the liar had {held:?}");
    let long: Vec<_> = took.iter().filter(|ms| **ms > 20_000).collect();
    assert!(long.len() <= 1, "more than one batch waited for the liar: {took:?}");
}

/// The network's only prover is at a proof of minutes, as a name's is. Whoever pays meanwhile has an answer in seconds: members sign nothing before a batch's own proof, and the prover makes that one beside the long one.
#[test]
fn a_prover_asks_for_a_batch_s_own_proof_beside_a_long_one() {
    let c = proof_cluster(|_| ());
    let mut s = Sim::from_state(&c, 5, 0, None, None, None, 1);
    s.nodes.insert(PeerId::Prover(1), None);
    s.slow = 400_000;
    s.until("deposit certified", 30_000, |s| s.status("certified_seq") == Some(0));
    let (u, mut took) = (user(0), vec![]);
    for seq in 1..=3 {
        s.run(2_000);
        assert!(s.queue.values().any(|e| matches!(e, Event::Proved { output: ProverOutput::L1TransparentSpan { .. }, .. })), "it is at the long one");
        let begun = s.now;
        let id = s.submit(s.pay(&u, recipient(0x51), SOL, 0));
        s.until("payment certified", 5_000, |s| s.replies.contains_key(&id) && s.status("certified_seq") == Some(seq));
        assert_eq!(s.receipt(id).unwrap().seq, seq);
        took.push(s.now - begun);
    }
    println!("simulated ms from a payment to its answer: {took:?}");
    assert_eq!(s.vault().seq, 0, "nothing is settled before the long proof");
}

/// Both provers of a network are at proofs of minutes, for longer than anybody has a job to itself. Neither is idle because its lease is over, so neither leaves a batch's own proof to the other.
#[test]
fn two_provers_at_long_proofs_do_not_wait_for_each_other() {
    let c = proof_cluster(|_| ());
    let mut s = Sim::from_state(&c, 5, 0, None, None, None, 1);
    s.slow = 400_000;
    s.until("deposit certified", 30_000, |s| s.status("certified_seq") == Some(0));
    let long = |s: &Sim| s.queue.values().filter(|e| matches!(e, Event::Proved { output: ProverOutput::L1TransparentSpan { .. }, .. })).count();
    s.until("both at a long one", 120_000, |s| long(s) == 2);
    // Past every lease.
    s.run(100_000);
    assert_eq!(long(&s), 2, "both are still at it");
    let (u, mut took) = (user(0), vec![]);
    for seq in 1..=3 {
        let begun = s.now;
        let id = s.submit(s.pay(&u, recipient(0x51), SOL, 0));
        s.until("payment certified", 5_000, |s| s.replies.contains_key(&id) && s.status("certified_seq") == Some(seq));
        took.push(s.now - begun);
        s.run(2_000);
    }
    println!("simulated ms from a payment to its answer beside two long proofs: {took:?}");
    assert_eq!(s.vault().seq, 0, "nothing is settled before the long proofs");
}

/// On machines where a proof for L1 takes longer than anybody has a job to itself at first, the first one is begun twice. It says how long such a proof takes there, and from then on each is made by one prover and nobody begins the
/// same. One that goes silent is replaced sooner than a proof takes, and one that only says that it is at it holds back one batch, for twice what a proof takes.
#[test]
fn a_slow_prover_is_left_to_its_proof_once_one_was_slow() {
    // At the second the other prover, which began 120 s later, is past its own time as well when the first one is done.
    [187_000, 267_000].into_iter().for_each(slow_provers);
}

fn slow_provers(takes_ms: u64) {
    // Two rounds of everything that is said, a batch's own proof and L1.
    const REST: u64 = 25_000;
    let c = proof_cluster(|_| ());
    let mut s = Sim::from_state(&c, 5, 0, None, None, None, 1);
    s.slow = takes_ms;
    // The next batch, which takes in a deposit: how long until it is settled, and who began a proof of it.
    let next = |s: &mut Sim, deposit: bool, on_the_way: &mut dyn FnMut(&mut Sim)| {
        let (from, begun, had) = (s.now, s.vault().seq, s.runs.len());
        if deposit {
            s.l1.deposit(SOL, &solana_key(&address(&user(0))), None).unwrap();
        }
        while s.vault().seq == begun {
            on_the_way(s);
            s.run(TICK);
            // Each says after every step of its proof that it goes on.
            if s.now % 1_000 == 0 {
                for (p, job_id, at) in s.runs.clone() {
                    if s.now < at + takes_ms && s.nodes[&p].is_some() {
                        s.feed(p, NodeIn::ProverProgress { job_id });
                    }
                }
            }
            assert!(s.now < from + 1_000_000, "batch {begun} is not settled; provers began {:?}", &s.runs[had..]);
        }
        let by: Vec<PeerId> = s.runs[had..].iter().map(|r| r.0).collect();
        println!("batch {begun} settled in {} ms; its proof was begun by {by:?}", s.now - from);
        (s.now - from, by)
    };
    let (_, by) = next(&mut s, false, &mut |_| ());
    assert_eq!(by.len(), 2, "nobody knows yet that it takes so long");
    for _ in 0..3 {
        let (ms, by) = next(&mut s, true, &mut |_| ());
        assert_eq!(by.len(), 1, "a proof that takes as long as the last was begun by {by:?}");
        assert!(ms < takes_ms + REST, "{ms} ms");
    }

    // From here on one honest prover, and one that asks for the proof for L1 before it does: until that one has it, the honest one's questions are lost from when it has sent a batch's own proof.
    use solana_squared_node::core::Task;
    let first = std::rc::Rc::new(std::cell::Cell::new(true));
    let (waits, sent) = (first.clone(), std::cell::Cell::new(false));
    s.cuts.push(Box::new(move |from, _, msg| {
        if from != PeerId::Prover(1) {
            return false;
        }
        sent.set(waits.get() && (sent.get() || matches!(msg, WireMsg::SubmitProverOutput { output: ProverOutput::OffchainStepBatch { .. } })));
        sent.get() && matches!(msg, WireMsg::PollProverJob { .. })
    }));
    let certifies = |s: &Sim| {
        let seq = s.vault().seq;
        s.proofs.iter().any(|e| matches!(e, ProofEvent::Proved { task: Task::Committee(n), .. } if *n == seq))
    };
    s.nodes.insert(PeerId::Prover(0), None);
    let tell = |s: &mut Sim, id: u32, msg| s.nodes.get_mut(&SEQ).unwrap().as_mut().unwrap().handle(NodeIn::Net { from: PeerId::Prover(id), msg }).unwrap();
    let takes = |s: &mut Sim, id: u32| tell(s, id, WireMsg::PollProverJob { prover_id: id, within: None }).iter()
        .any(|e| matches!(e, NodeEffect::Send { msg: WireMsg::ProverJobAssigned { job: Some(ProverJob::L1TransparentSpan { .. }) }, .. }));
    let mut gone = false;
    let (ms, by) = next(&mut s, true, &mut |s| {
        gone = gone || certifies(s) && takes(s, 2);
        first.set(!gone);
    });
    assert!(gone && by == [PeerId::Prover(1)], "gone: {gone}, begun by {by:?}");
    assert!((takes_ms + 30_000..takes_ms + takes_ms / 2 + REST).contains(&ms), "one that went silent held it for {ms} ms");
    first.set(true);
    let mut has = false;
    let mut liar = |s: &mut Sim| {
        if certifies(s) {
            has |= takes(s, 3);
        }
        first.set(!has);
        tell(s, 3, WireMsg::AtProverJob { prover_id: 3 });
    };
    let (ms, _) = next(&mut s, true, &mut liar);
    assert!((2 * takes_ms..3 * takes_ms + REST).contains(&ms), "one that says that it is at it held it for {ms} ms");
    let (ms, _) = next(&mut s, true, &mut liar);
    assert!(ms < takes_ms + REST, "and the next one for {ms} ms");
}

/// A producer that is behind has one question of a prover waiting and not hundreds, and is sent a proof once however often it gives the job: each answer is megabytes, and what the members say would wait behind them.
#[test]
fn a_prover_asks_whoever_is_behind_once() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 5, 0, None);
    s.held.extend([PeerId::Prover(0), PeerId::Prover(1)]);
    s.until("a first look at L1", 5_000, |s| s.open() == Some(0));
    let a = s.pay(&user(0), recipient(0x50), SOL, 0);
    s.submit(a);
    s.until("a prover at work", 30_000, |s| !s.kept.is_empty());
    let (by, output) = s.kept.remove(0);
    let PeerId::Prover(id) = by else { unreachable!() };
    let of = |fx: &[NodeEffect]| fx.iter().filter(|e| matches!(e, NodeEffect::Send { msg: WireMsg::PollProverJob { .. } | WireMsg::SubmitProverOutput { .. }, .. })).count();
    let job = match &s.nodes.get_mut(&SEQ).unwrap().as_mut().unwrap().handle(NodeIn::Net { from: by, msg: WireMsg::PollProverJob { prover_id: id, within: None } }).unwrap()[..] {
        [NodeEffect::Send { msg: WireMsg::ProverJobAssigned { job: Some(j) }, .. }] => j.clone(),
        other => panic!("{other:?}"),
    };
    let (mut now, l1_slot) = (s.now, s.vault().slot);
    let node = s.nodes.get_mut(&by).unwrap().as_mut().unwrap();
    assert_eq!(of(&node.handle(NodeIn::ProverCompleted(output)).unwrap()), 1, "its proof");
    let mut asked = 0;
    for _ in 0..200 {
        now += TICK;
        asked += of(&node.handle(NodeIn::Tick { now_ms: now, l1_slot }).unwrap());
    }
    // Half a second passes here before a message without an answer is sent again.
    assert!((2..=22).contains(&asked), "asked {asked} times in {} ms, and nobody answered", 200 * TICK);
    let again: usize = (0..20).map(|_| of(&node.handle(NodeIn::Net { from: SEQ, msg: WireMsg::ProverJobAssigned { job: Some(job.clone()) } }).unwrap())).sum();
    assert_eq!(again, 1, "who gives the job again may not have the proof, and once is enough");
}

/// One of the network's own provers has a batch, says that it is at it, and never proves it. A crowd has it too and proves nothing. A stranger is given it all the same, at once, and its proof is taken: no lease has to be
/// over for that. Whoever says which batches it wants gets those or nothing.
#[test]
fn no_claim_keeps_out_a_proof() {
    use solana_squared_node::{core::Task, prove::STRANGE, prover_market::Event};
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 5, 0, None);
    for p in [0, 1] {
        s.nodes.insert(PeerId::Prover(p), None);
    }
    let tell = |s: &mut Sim, id: u32, msg: WireMsg| s.nodes.get_mut(&SEQ).unwrap().as_mut().unwrap().handle(NodeIn::Net { from: PeerId::Prover(id), msg });
    let asks = |s: &mut Sim, id: u32, within| match &tell(s, id, WireMsg::PollProverJob { prover_id: id, within }).unwrap()[..] {
        [NodeEffect::Send { msg: WireMsg::ProverJobAssigned { job }, .. }] => job.as_ref().map(|j| if let ProverJob::OffchainStepBatch { seq, .. } = j { (*seq, j.clone()) } else { panic!("{j:?}") }),
        other => panic!("{other:?}"),
    };
    let (seq, _) = (0..600).find_map(|_| {
        s.run(TICK);
        asks(&mut s, 9, None)
    }).expect("a job");
    let begun = s.now;
    for k in 1..200 {
        assert_eq!(asks(&mut s, STRANGE + k, None).map(|j| j.0), Some(seq));
    }
    tell(&mut s, 9, WireMsg::AtProverJob { prover_id: 9 }).unwrap();
    assert!(asks(&mut s, 8, None).is_none(), "the network's own do not make a proof twice");
    let honest = STRANGE;
    assert!(asks(&mut s, honest, Some((seq + 1, seq + 9))).is_none());
    let (_, job) = asks(&mut s, honest, Some((seq, seq))).expect("the batch that it asks for");
    let output = execute_prover_job(&job, c.manifest.bin_profile(), honest, false).unwrap();
    // One who never asked brings what is no proof, and that changes nothing.
    let ProverOutput::OffchainStepBatch { job_id, settled_wire_hex, .. } = &output else { panic!("a batch's proof") };
    let bent = ProverOutput::OffchainStepBatch { job_id: *job_id, prover_id: 7, seq, settled_wire_hex: settled_wire_hex[..settled_wire_hex.len() - 2].into() };
    tell(&mut s, STRANGE + 500, WireMsg::SubmitProverOutput { output: bent }).unwrap_err();
    let fx = tell(&mut s, honest, WireMsg::SubmitProverOutput { output: output.clone() }).unwrap();
    let proved = Event::Proved { by: honest, task: Task::Committee(seq) };
    assert!(fx.iter().any(|e| matches!(e, NodeEffect::Proofs(p) if *p == proved)) && s.now == begun, "it is the stranger's, at once");
    // The same again is nobody's.
    assert!(tell(&mut s, STRANGE + 1, WireMsg::SubmitProverOutput { output }).unwrap().is_empty());
}

/// A batch's fees are told once it is made, before anybody has proved it: what is for its proving and no more. A sequencer that lost its memory says the same of the batch when it makes it again; and of one whose fee
/// does not cover its data, or that has none, there is nothing to say.
#[test]
fn the_provers_part_of_a_batch_s_fees_is_told_before_it_is_proved() {
    use panzk_zkvm::solana_squared::economics::trace_bits;
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 5, 0, None);
    s.down(SEQ, true);
    // A lamport a bit.
    s.shares_fees = Some(1_000_000);
    s.up(SEQ);
    s.until("the first deposits on L1", 60_000, |s| s.vault().seq >= 1 && s.vault().pending_deposits.is_empty());
    assert_eq!(told(&s), [], "deposits pay no fee");
    let small = s.pay_with(s.slot(), &user(5), SETTLER, 1_000, 0, 1);
    let id = s.submit(small);
    s.until("a batch of a lamport of fees", 60_000, |s| s.replies.contains_key(&id));
    let seq = s.receipt(id).unwrap().seq;
    s.until("it is settled", 60_000, |s| s.vault().seq > seq);
    assert_eq!(told(&s), [], "a lamport does not pay for the data");

    s.held.extend([PeerId::Prover(0), PeerId::Prover(1)]);
    const FEE: u64 = SOL;
    let large = s.pay_with(s.slot(), &user(5), SETTLER, 1_000, 0, FEE);
    let id = s.submit(large);
    s.until("a batch that pays for its proof", 60_000, |s| s.replies.contains_key(&id));
    let seq = s.receipt(id).unwrap().seq;
    s.until("its fees", 10_000, |s| !told(s).is_empty());
    let [(of, lamports)] = told(&s)[..] else { panic!("{:?}", told(&s)) };
    assert_eq!(of, seq);
    assert!(lamports >= trace_bits(1, 0) && lamports % trace_bits(1, 0) == 0 && lamports < FEE, "{lamports}");
    assert!(!s.proofs.iter().any(|e| matches!(e, ProofEvent::Proved { task, .. } if task.first() == seq)));
    s.down(SEQ, true);
    s.up(SEQ);
    s.until("the batch made again", 60_000, |s| told(s).len() > 1);
    assert_eq!(told(&s)[1], (seq, lamports));
}

/// Fees stay in the ledger until they come to what a settlement costs. Then the next batch draws all of them for whoever settles it, and L1 takes that batch: the ledger's part of the vault is less by as much and by nothing else.
#[test]
fn fees_leave_with_the_next_batch_for_whoever_settles_it() {
    use solana_squared_node::book::DRAW_FROM;
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 6, 0, None);
    s.until("the first deposits on L1", 60_000, |s| s.vault().seq >= 1 && s.vault().pending_deposits.is_empty());
    // The fees, and the lamports that the vault holds for the ledger, with those that were drawn.
    let has = |s: &Sim| s.sequencer().unwrap().head().map(|h| (h.ledger.fees, h.ledger.vault)).unwrap();
    let settled = |s: &mut Sim, seq: u64| s.until("it is settled", 60_000, |s| s.vault().seq > seq);
    let mut drawn = 0;
    for (fee, kept) in [(DRAW_FROM - 1, DRAW_FROM - 1), (1, DRAW_FROM), (7, 7)] {
        let before = has(&s);
        let a = s.pay_with(s.slot(), &user(5), [0x7b; 32], 1_000, 0, fee);
        let id = s.submit(a);
        s.until("a batch that pays a fee", 60_000, |s| s.replies.contains_key(&id));
        let seq = s.receipt(id).unwrap().seq;
        settled(&mut s, seq);
        let due = if before.0 >= DRAW_FROM { before.0 } else { 0 };
        assert_eq!(has(&s), (kept, before.1 - 1_000 - due), "after a fee of {fee}");
        assert_eq!(before.0 + fee, kept + due);
        drawn += due;
    }
    assert_eq!(drawn, DRAW_FROM);
}

fn told(s: &Sim) -> Vec<(u64, u64)> {
    s.proofs.iter().filter_map(|e| if let ProofEvent::Collected { seq, lamports } = *e { Some((seq, lamports)) } else { None }).collect()
}

/// Strangers send proofs that are none, each of which this node has to check to know it. Few of them wait at once, one of each stranger, and the proof of the network's own prover is taken meanwhile.
#[test]
fn strangers_have_few_proofs_checked_at_once() {
    use solana_squared_node::{prove::{BUSY, STRANGE}, prover_market::Event, wire::decode_settled_step_batch};
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 5, 0, None);
    for p in [0, 1] {
        s.nodes.insert(PeerId::Prover(p), None);
    }
    let tell = |s: &mut Sim, id: u32, msg: WireMsg| s.nodes.get_mut(&SEQ).unwrap().as_mut().unwrap().handle(NodeIn::Net { from: PeerId::Prover(id), msg });
    let job = (0..600).find_map(|_| {
        s.run(TICK);
        match &tell(&mut s, 9, WireMsg::PollProverJob { prover_id: 9, within: None }).unwrap()[..] {
            [NodeEffect::Send { msg: WireMsg::ProverJobAssigned { job }, .. }] => job.clone(),
            other => panic!("{other:?}"),
        }
    }).expect("a job");
    let output = execute_prover_job(&job, c.manifest.bin_profile(), 9, false).unwrap();
    let ProverOutput::OffchainStepBatch { job_id, seq, settled_wire_hex, .. } = &output else { panic!("a batch's proof") };
    let good = hex::decode(settled_wire_hex).unwrap();
    // One bit of the proof is another: it reads, and only its check says that it is none.
    let bent: Vec<ProverOutput> = (0..).map(|i| good.len() / 3 + 97 * i).take_while(|at| *at < good.len()).filter_map(|at| {
        let mut b = good.clone();
        b[at] ^= 1;
        decode_settled_step_batch(&b)?;
        Some(ProverOutput::OffchainStepBatch { job_id: *job_id, prover_id: 0, seq: *seq, settled_wire_hex: hex::encode(b) })
    }).take(120).collect();
    assert_eq!(bent.len(), 120);
    let waits = |r: &Result<Vec<NodeEffect>, String>| r.as_ref().is_ok_and(|fx| fx.iter().any(|e| matches!(e, NodeEffect::Check { .. })));
    // One stranger with many proofs, and then many strangers with one each.
    let (one, many) = bent.split_at(60);
    let said: Vec<_> = one.iter().map(|o| tell(&mut s, STRANGE, WireMsg::SubmitProverOutput { output: o.clone() })).collect();
    assert_eq!(said.iter().filter(|r| waits(r)).count(), 1, "of one stranger one proof waits");
    let said: Vec<_> = many.iter().zip(1..).map(|(o, k)| tell(&mut s, STRANGE + k, WireMsg::SubmitProverOutput { output: o.clone() })).collect();
    let n = said.iter().filter(|r| waits(r)).count();
    assert!((1..8).contains(&n), "{n} more wait");
    assert!(said.last().unwrap().as_ref().is_err_and(|e| e == BUSY));
    let fx = tell(&mut s, 9, WireMsg::SubmitProverOutput { output: output.clone() }).unwrap();
    assert!(fx.iter().any(|e| matches!(e, NodeEffect::Proofs(Event::Proved { by: 9, .. }))), "the network's own is taken");
}

/// Let both workers poll normally. Hold just the first L1 result and
/// watch what the other worker actually proves as new payments arrive.
#[test]
fn a_spare_prover_certifies_payments_behind_a_held_settlement() {
    use solana_squared_node::core::Task;
    let c = proof_cluster(|_| ());
    let mut s = Sim::from_state(&c, 5, 0, None, None, None, 1);
    s.held.extend([PeerId::Prover(0), PeerId::Prover(1)]);
    s.until("deposit and settlement proofs", 30_000, |s| s.kept.len() == 2);
    let at = s.kept.iter().position(|(_, o)| matches!(o, ProverOutput::L1TransparentSpan { first_seq: 0, last_seq: 0, .. })).unwrap();
    let (original, held) = s.kept.remove(at);
    let (spare, committee) = s.kept.pop().unwrap();
    assert_ne!(original, spare);
    assert!(matches!(committee, ProverOutput::OffchainStepBatch { seq: 0, .. }));
    // Only the settlement worker stays busy. The other may pick up
    // intervening work as well as these committee jobs.
    s.run(5 * TICK);
    assert_eq!(s.status("certified_seq"), None);
    assert!(s.held.remove(&spare));
    s.feed(spare, NodeIn::ProverCompleted(committee));
    s.until("deposit certified", 10_000, |s| s.status("certified_seq") == Some(0));
    let start = s.now;
    let u = user(0);
    for seq in 1..=3 {
        // Include idle polls before the next request, without steering
        // the worker toward any particular task or batch number.
        s.run(5 * TICK);
        let id = s.submit(s.pay(&u, recipient(0x51), SOL, 0));
        s.until("payment certified", 10_000, |s| {
            s.replies.contains_key(&id) && s.status("certified_seq") == Some(seq)
        });
        let receipt = s.receipt(id).unwrap();
        assert_eq!(receipt.seq, seq);
        assert!(s.kept.is_empty(), "the busy prover was lent another job");
        assert!(s.proofs.iter().any(|e| matches!(e,
            ProofEvent::Proved { by, task: Task::Committee(n) } if PeerId::Prover(*by) == spare && *n == seq)));
        let v = s.sequencer().unwrap().view().unwrap();
        assert_eq!(v.header.seq, seq);
        assert_eq!(receipt.preconf_digest_hex, hex::encode(v.header.digest(&dsig_solana_wire::keccak::HostKeccak256)));
        assert_eq!(v.state.ledger.get(&key_of(&address(&u))).unwrap().as_vk().unwrap().nonce, seq);
        assert_eq!(s.vault().seq, 0);
        assert_eq!(s.sequencer().unwrap().status()["standing"]["why"], "a prover holds the settlement job for batch 0");
        println!("{} ms: {spare:?} certified payment {seq}, L1 still before deposit", s.now - start);
    }
    for event in &s.proofs {
        if let ProofEvent::Proved { by, task } = event {
            println!("accepted while the deposit waited: prover {by} {task:?}");
        }
    }
    assert!(!s.proofs.iter().any(|e| matches!(e,
        ProofEvent::Proved { task: Task::Alone(0), .. })));
    s.feed(original, NodeIn::ProverCompleted(held));
    s.until("the held deposit proof settles", 30_000, |s| s.vault().seq >= 1);
    assert!(s.proofs.iter().any(|e| matches!(e,
        ProofEvent::Proved { by, task: Task::Alone(0) } if PeerId::Prover(*by) == original)));
    assert_eq!(s.status("certified_seq"), Some(3));
}

/// Where the vault takes proofs, a batch has two to be made, and two provers have them at once: the one for L1 waits for no certificate, and not for the committee's proof.
#[test]
fn a_batch_s_two_proofs_are_lent_at_once() {
    let c = proof_cluster(|_| ());
    let L1ExecutionKind::L1ZkProof { room, .. } = &c.manifest.execution;
    let mut s = Sim::new(&c, 5, 0, None);
    for p in [0, 1] {
        s.nodes.insert(PeerId::Prover(p), None);
    }
    let poll = |s: &mut Sim, id: u32| match &s.nodes.get_mut(&SEQ).unwrap().as_mut().unwrap().handle(NodeIn::Net { from: PeerId::Prover(id), msg: WireMsg::PollProverJob { prover_id: id, within: None } }).unwrap()[..] {
        [NodeEffect::Send { msg: WireMsg::ProverJobAssigned { job }, .. }] => job.clone(),
        other => panic!("{other:?}"),
    };
    let first = (0..600).find_map(|_| {
        s.run(TICK);
        poll(&mut s, 8)
    });
    let Some(ProverJob::OffchainStepBatch { seq, tape_wire_hex, .. }) = first else { panic!("{first:?} is not the committee's proof") };
    let other = poll(&mut s, 9);
    let Some(ProverJob::L1TransparentSpan { first_seq, tape_wire_hex: same, room_name, .. }) = &other else { panic!("{other:?} is not L1's proof") };
    assert!((*first_seq, same, room_name) == (seq, &tape_wire_hex, room));
    // Each has the one it was given, however often it asks, and nobody else has either.
    assert!(matches!(poll(&mut s, 8), Some(ProverJob::OffchainStepBatch { seq: n, .. }) if n == seq));
    assert!(matches!(poll(&mut s, 9), Some(ProverJob::L1TransparentSpan { first_seq: n, .. }) if n == seq));
    assert!(poll(&mut s, 7).is_none());
}

/// A sequencer whose disk takes no state for a while opens the batch that is locked when it can. Until then it makes no other in its round (`Audit::see`), whatever else is sent to it.
#[test]
fn a_sequencer_whose_disk_is_full_keeps_the_batch_that_is_locked() {
    let c = cluster((4, 1), |m| m.whole_every = 1.try_into().unwrap());
    let mut s = Sim::new(&c, 6, 0, None);
    s.until("a batch, and nothing after it", 60_000, |s| s.vault().seq >= 1 && s.vault().inbox == s.vault().deposits_total_count);
    s.run(3_000);
    let (states, away, from) = (s.wal(SEQ).join("states"), s.wal(SEQ).join("states-away"), s.vault().seq);
    std::fs::rename(&states, &away).unwrap();
    std::fs::write(&states, b"no directory").unwrap();
    let a = s.pay(&user(0), [0xA0; 32], SOL, 0);
    s.submit(a);
    s.run(6_000);
    s.l1.deposit(SOL, &solana_key(&address(&user(1))), None).unwrap();
    s.run(6_000);
    assert_eq!(s.vault().seq, from, "a batch on L1 whose state is nowhere");
    std::fs::remove_file(&states).unwrap();
    std::fs::rename(&away, &states).unwrap();
    s.until("the payment and the deposit on L1", 60_000, |s| s.vault().seq >= from + 2);
}

/// A member whose disk is full votes for nothing and signs nothing, and says why it is not ready. The others go on, and it does too when there is room again.
#[test]
fn a_member_whose_disk_is_full_signs_nothing_and_says_so() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 7, 0, None);
    s.until("a batch, and nothing after it", 60_000, |s| s.vault().seq >= 1 && s.vault().inbox == s.vault().deposits_total_count);
    s.run(3_000);
    let (m, from) = (PeerId::Committee(3), s.vault().seq);
    let votes = |s: &Sim, from: u64| s.audit.votes.iter().filter(|v| v.signed.member == 3 && v.ballot.lane.seq >= from).count();
    let signed = |s: &Sim, from: u64| s.audit.headers.keys().any(|(i, seq)| *i == 3 && *seq >= from);
    let disk = |s: &Sim| s.nodes[&m].as_ref().unwrap().status()["disk_error"].as_str().map(String::from);
    assert!(disk(&s).is_none());
    s.nodes.get_mut(&m).unwrap().as_mut().unwrap().wal.refuse(true);
    let a = s.pay(&user(0), [0xA0; 32], SOL, 0);
    s.submit(a);
    s.until("a batch without the fourth", 60_000, |s| s.vault().seq > from);
    assert!(votes(&s, from) == 0 && !signed(&s, from), "a signature that its log does not have");
    assert!(disk(&s).is_some(), "it does not say why it is silent");
    s.nodes.get_mut(&m).unwrap().as_mut().unwrap().wal.refuse(false);
    let next = s.vault().seq;
    let a = s.pay(&user(1), [0xA1; 32], SOL, 0);
    s.submit(a);
    s.until("a batch, and a vote of the fourth", 60_000, |s| s.vault().seq > next && votes(s, next) > 0);
    assert!(disk(&s).is_none());
}

// --- What a member that was away does not know ---

/// Admit and fund a treasury while `member` is away, then bring it back with a payment ready to propose.
fn payment_after_missed_admission(s: &mut Sim, member: u32, total: u64) -> (Treasury, MempoolAction) {
    let artifacts = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts");
    let kept = std::env::var_os("SSQ_ADMISSIONS").map_or_else(|| artifacts.join("../../../../target/solana-squared-certs"), PathBuf::from);
    let v1 = Candidates::load(&artifacts, Some(&kept)).unwrap().v1;
    let floor = interface(&artifacts).unwrap().floor_digest(&v1.floor);
    let t = Treasury { address: Treasury::home(&floor, &v1.circuit, &user(22)), floor, owner: user(22), circuit: v1.circuit.clone(), released: 0 };
    let (key, away) = (key_of(&t.address), PeerId::Committee(member));

    let start = s.open().unwrap();
    s.down(away, false);
    let made = s.submit(MempoolAction::TreasuryCreate {
        owner_pubkey_hex: hex::encode(address(&t.owner)),
        floor_hex: hex::encode(floor),
        circuit_code_hex: hex::encode(v1.circuit.code()),
        statement_words: v1.statement.clone(),
        zolean_cert_hex: hex::encode(&v1.cert),
    });
    s.until("the treasury on L1", 60_000, |s| s.vault().seq > start);
    assert_eq!(s.receipt(made).unwrap().seq, start);
    s.l1.deposit(1_000_000, &solana_key(&t.address), None).unwrap();
    s.until("its lamports", 60_000, |s| s.vault().seq >= start + 2 && s.open() == Some(start + 2));
    assert!(s.audit.headers.keys().all(|(m, seq)| *m != member || *seq < start));

    s.up(away);
    let slot = s.slot();
    let exits = vec![Crossing::value(key_of(&recipient(0x7a)), total)];
    let commit = |n: u64| panzk_zkvm::solana_squared::step::short(&vault::commitment(n));
    let claim = Claim::Leg {
        tx: tx_of(&[0; 4], &exits, std::iter::once(key)),
        key,
        commitment: commit(total),
        moves: Moves::lamports(-(total as i64)),
        before: commit(0),
        vk: vk_of(&t.desc()),
        nonce: 0,
        slot,
    };
    let usage = wide(&claim.digest(&s.inst()).unwrap());
    let proof = VaultProof::prove(&floor, &t.circuit, &t.owner, 0, total, &t.witness(&[total]).unwrap(), &usage, [8; 32]).unwrap();
    let mut w = solana_squared_node::wire::BinWriter::new();
    solana_squared_node::wire::write_claim_proof(&mut w, &proof).unwrap();
    let pay = MempoolAction::TreasuryPay {
        address_hex: hex::encode(t.address),
        payouts: vec![(hex::encode(recipient(0x7a)), total)],
        vault_proof_wire_hex: hex::encode(w.finish()),
        wires: vec![],
    };
    (t, pay)
}

/// A treasury's circuit is admitted while a member is down. When it is back, another is down, and the quorum for the treasury's payment is
/// exactly the ones left: the member gets the state and the circuit's certificate from the others, checks them, and signs.
#[test]
fn a_member_that_missed_an_admission_asks_for_it_and_signs() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 5, 0, None);
    s.until("batch 0", 30_000, |s| s.vault().seq == 1 && s.open() == Some(1));
    let total = 3_000;
    let (t, pay) = payment_after_missed_admission(&mut s, 2, total);
    let key = key_of(&t.address);
    s.down(PeerId::Committee(0), true);
    let pay = s.submit(pay);
    s.until("the payment on L1", 90_000, |s| s.vault().seq >= 4);
    assert_eq!(s.receipt(pay).unwrap().seq, 3);
    let signed: BTreeSet<u32> = s.audit.headers.keys().filter(|h| h.1 == 3).map(|h| h.0).collect();
    assert_eq!(signed, BTreeSet::from([1, 2, 3]));
    let left = s.sequencer().unwrap().head().unwrap().ledger.get(&key).unwrap().as_vk().unwrap().clone();
    assert_eq!((left.nonce, net(&left.port, 0)), (1, i128::from(1_000_000 - total)));
    s.audit.honest_are_clean(&s.com, 0, c.manifest.ticket_bits);
}

/// One member is away, and round zero loses the precommits it needs. The precommits of round one lock the batch and open its order: no member's answer to the lock ever comes.
#[test]
fn round_one_precommits_open_without_an_answer_to_the_lock() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 1, 0, None);
    let alice = user(0);
    let paid = one_sealed_order(&mut s, &alice, |s| {
        s.down(PeerId::Committee(3), false);
        s.cuts.push(Box::new(|from, to, m| to == SEQ && match m {
            WireMsg::TicketReleaseReply { seq: 1, .. } => true,
            WireMsg::CastVote { vote_wire_hex } => {
                let b = decode_vote(&hex::decode(vote_wire_hex).unwrap()).unwrap().ballot;
                (b.lane.seq, b.lane.round, b.phase) == (1, 0, Phase::Precommit) && from != PeerId::Committee(0)
            }
            _ => false,
        }));
    });
    s.until("round one opens the order", 60_000, |s| s.vault().seq >= 2);
    assert!(s.audit.proposals.contains_key(&(1, 1)));
    assert!(s.audit.votes.iter().any(|v| v.ballot.phase == Phase::Precommit && v.ballot.lane == s.com.round(1, 1)));
    assert_eq!(s.receipt(paid).unwrap().seq, 1);
    assert_eq!(s.account(&alice).nonce, 2);
}

/// The same with a member that starts again between its two votes. It has no batch to seal the keys of, so its precommit is bare and the lock's own precommits open nothing. The answers to the lock do.
#[test]
fn a_bare_precommit_is_made_up_for_by_the_answers_to_the_lock() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 1, 0, None);
    let alice = user(0);
    let paid = one_sealed_order(&mut s, &alice, |s| {
        s.down(PeerId::Committee(3), false);
        s.cuts.push(Box::new(|_, to, m| match m {
            WireMsg::PolkaReached { .. } => to == PeerId::Committee(1),
            WireMsg::TicketReleaseReply { seq: 1, .. } => to == SEQ,
            _ => false,
        }));
    });
    let voted = |s: &Sim, phase| s.audit.votes.iter().any(|v| v.signed.member == 1 && v.ballot.phase == phase && v.ballot.lane.seq == 1);
    s.until("member 1 prevotes", 30_000, |s| voted(s, Phase::Prevote));
    s.down(PeerId::Committee(1), false);
    s.up(PeerId::Committee(1));
    s.cuts.pop();
    s.cuts.push(Box::new(|_, to, m| to == SEQ && matches!(m, WireMsg::TicketReleaseReply { seq: 1, .. })));
    s.until("member 1 precommits", 60_000, |s| voted(s, Phase::Precommit));
    s.run(3_000);
    assert!(!s.replies.contains_key(&paid) && s.open() != Some(2), "a bare precommit opened a batch");
    s.cuts.pop();
    s.until("the answers open the order", 60_000, |s| s.vault().seq >= 2);
    assert_eq!(s.receipt(paid).unwrap().seq, 1);
    assert_eq!(s.account(&alice).nonce, 2);
}

/// A member that starts again after its precommit, which nobody had heard, says the same again with what it carried: the lock opens its order by that, and no answer to it ever comes.
#[test]
fn a_precommit_said_again_after_a_restart_still_opens() {
    let c = cluster((4, 1), |_| ());
    let mut s = Sim::new(&c, 1, 0, None);
    let alice = user(0);
    let ours = |m: &WireMsg| matches!(m, WireMsg::CastVote { vote_wire_hex } if {
        let b = decode_vote(&hex::decode(vote_wire_hex).unwrap()).unwrap().ballot;
        (b.lane.seq, b.phase) == (1, Phase::Precommit)
    });
    let paid = one_sealed_order(&mut s, &alice, |s| {
        s.down(PeerId::Committee(3), false);
        s.cuts.push(Box::new(|_, to, m| to == SEQ && matches!(m, WireMsg::TicketReleaseReply { seq: 1, .. })));
        s.cuts.push(Box::new(move |from, _, m| from == PeerId::Committee(1) && ours(m)));
    });
    s.until("member 1 precommits", 30_000, |s| s.audit.votes.iter().any(|v| v.signed.member == 1 && v.ballot.phase == Phase::Precommit && v.ballot.lane.seq == 1));
    s.down(PeerId::Committee(1), false);
    s.up(PeerId::Committee(1));
    s.cuts.pop();
    s.until("the precommit said again opens the order", 60_000, |s| s.vault().seq >= 2);
    assert_eq!(s.receipt(paid).unwrap().seq, 1);
}

/// Seal one order of `user` to a ticket of batch 1, let `before` spoil the network, and send it. What asks for its receipt.
fn one_sealed_order(s: &mut Sim, user: &SigningKey, before: impl FnOnce(&mut Sim)) -> u64 {
    let reservation = s.reserve(user);
    assert_eq!(s.replies[&reservation].as_ref().unwrap()["seq"], 1);
    s.until("batch zero", 30_000, |s| s.open() == Some(1));
    let lane = s.com.lane(1, 0);
    let keys = s.keys(1, 0).unwrap();
    let plain = blind_payload(&s.pay(user, recipient(0xA1), 3 * SOL, 1));
    let order = s.seal(user, lane, 0, &keys, &plain);
    before(s);
    s.submit(Sim::order_action(&lane, &order))
}
